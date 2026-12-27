import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227961) (lf 8560235087493820203028) (lf 57349)) (node (lf 1826967) (lf 8855301932278463594524) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 114362028195848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 122609103372362) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740205143287027277828) (lf 3539297) (lf 1098969576329019430) (lf 9740205143287027277828)) (node (lf 8633913991695749628042) (lf 113262180548666) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080978823360118928) (lf 1004403881905946644) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9298276040563618513076) (lf 8559955857719852957704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 83572547584016) (lf 909828287046959160) (lf 1543675923)) (node (lf 64324987297813) (lf 9150449850652492824628) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567305453124927516) (lf 1004403883113906214) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615725) (lf 1044909887589253128) (lf 8389615725) (lf 8389615725))) (node (node (lf 10330428896601853558792) (lf 8855256894083166552088) (lf 1098993765584699474) (lf 10330428896601853558792)) (node (lf 1116998273120764056) (lf 981902372551442504) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7449944167) (lf 1004411580903374904) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 1098993765584617484) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3260741) (lf 9002812838871671652388) (lf 1597575)) (node (lf 12953329821) (lf 9298086840443081441308) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 81370235961356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145169) (lf 134155385569396) (lf 16175145169) (lf 16175145169))) (node (node (lf 2885902347) (lf 3260781) (lf 8560199070791429079082) (lf 2885902347)) (node (lf 1974447) (lf 14362001480) (lf 1974447) (lf 1974447)) (node (lf 1728661) (lf 105013293318164) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 9664266256) (lf 1098979471933669432) (lf 14161436819)) (node (lf 1098979476296204436) (lf 7896071254737473241142) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1585320401457348640) (lf 105014501408806) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 909817289648668684) (lf 1056879) (lf 1056879))) (node (node (lf 1946378251) (lf 1135019266484961304) (lf 1946378251) (lf 1946378251)) (node (lf 8389091357) (lf 1135030265090900064) (lf 8389091357) (lf 8389091357)) (node (lf 66528037642343) (lf 1004411581708681284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162383) (lf 738671709997269012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 8560181053094384680996) (lf 13221568645)) (node (lf 1466531) (lf 11677532206) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 108864469516300) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662515) (lf 12818677852) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 3375481) (lf 882803389674061874) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 138552290541646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 1004396186398179364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 7453313342881852227592) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516339658901) (lf 85772107743256) (lf 1044942872938086468) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 1135019268766662714) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876611) (lf 1004418177033715754) (lf 876611) (lf 876611)) (node (lf 2023615) (lf 1044932977064558604) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 122605479125012) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 107764958199876) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 801722103706828820) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 90167201988644) (lf 11208302727)) (node (lf 127005875298439) (lf 131953475846196) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 12818677772) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 801715503818178568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 981870486713819164) (lf 1098976173398786098) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 9297978763947629002798) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 105014367060004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 891787499184635912) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 117657945423896) (lf 111057922916426) (lf 10268893331)) (node (lf 11511308769138242387992) (lf 8265069192104676802624) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 7047258181) (lf 909832140035276850) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 114362497417228) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 8043591149838238384156) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 1004392885984198664) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868458) (lf 108864469827654) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244331) (lf 8560172037099036901396) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3309885) (lf 81371108966420) (lf 90119)) (node (lf 2214830105) (lf 981870486714122268) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177349128326) (lf 1004418174752014344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946281) (lf 115462680338514) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 684626317392527492) (lf 3260771) (lf 936849888971784234) (lf 684626317392527492)) (node (lf 25841409253391) (lf 138550948364346) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 891817739512496148) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 6789140484234552836104) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 9297843639466133225488) (lf 1044949475108126776) (lf 3422740499)) (node (lf 99517816152213) (lf 963882482523619380) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1004411579695415334) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 765693303332175884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 864774696171208728) (lf 1099005860212703324) (lf 10268893321)) (node (lf 138001260109995) (lf 1117015860944044104) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 122609506648120) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 127550597431308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3211591) (lf 936849888569131044) (lf 872488965)) (node (lf 15100813465) (lf 8855419025868775440412) (lf 15100813465) (lf 15100813465)) (node (lf 120410416455883) (lf 122606552645644) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986913395) (lf 1044950575089516626) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 3375473) (lf 93465736871978) (lf 13624270987)) (node (lf 131954281660560) (lf 16643981384) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007237) (lf 1044916484390510612) (lf 2007237) (lf 2007237)) (node (lf 66528440393785) (lf 765686710691774472) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 29139004497941) (lf 131951059927056) (lf 9002902928456405270596) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 1117004869988712502) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17248821457) (lf 1099000915765919782) (lf 17248821457) (lf 17248821457)) (node (lf 115457138689183988937637950) (lf 1044925280483049484) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 9298122867041077215256) (lf 6107389979) (lf 6107389979)) (node (lf 8389042205) (lf 8265105228598277226574) (lf 8389042205) (lf 8389042205)) (node (lf 13282196226605860044900) (lf 114362364190788) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882795696851320965) (lf 3539279) (lf 909817290856939556) (lf 882795696851320965)) (node (lf 1315106069256880132) (lf 131953073193006) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13960323274) (lf 122609103093772) (lf 13960323274) (lf 13960323274)) (node (lf 16846315699) (lf 134148203995228) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 3539321) (lf 8560181060790966075442) (lf 5301723147)) (node (lf 102816485367955) (lf 136353804124246) (lf 102816485367955) (lf 102816485367955)) (node (lf 16711950551) (lf 1004403882979688484) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 8560117987306438590472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516339626117) (lf 8264843990133075312664) (lf 114362497728582) (lf 99516339626117)) (node (lf 1515577) (lf 9298239979323086733370) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 1044957720505810986) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 114361557778444) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521685) (lf 113260167282716) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806492703664705568800) (lf 107764958093380) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 1098986069003329604) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 7231952420594004721684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 1098968476817391652) (lf 11208417415)) (node (lf 1035927981061849222) (lf 105565330604086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125265038) (lf 134148203995148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 114358336192520) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224988445433233416) (lf 12885450816) (lf 882806688208945208) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 1008901980485648430) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1044957720103157796) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 7748542312855034740744) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 136349643374616) (lf 115462680313938) (lf 12282159239)) (node (lf 106115288719513) (lf 9298167925027583557696) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315693605) (lf 1004418177570586674) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 114362765885452) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 7084369465202851627036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 1004396184519131144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211051) (lf 1098987168514957382) (lf 7584211051) (lf 7584211051)) (node (lf 3359023) (lf 8560181044298291658772) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 1098959680724369428) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 927853683893977116) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 1044940126038065160) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 13959422044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83572548509828) (lf 3211625) (lf 936856486041649194) (lf 83572548509828)) (node (lf 11142328850567594819598) (lf 117660629778496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 909808494965243924) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 738665111853760520) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 8043483056850111528976) (lf 8560235107285029503032) (lf 5570453523)) (node (lf 134702591025317) (lf 1135019268364009524) (lf 134702591025317) (lf 134702591025317)) (node (lf 778319) (lf 945847187588923430) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 909808493555515404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876937) (lf 8265006119719660945432) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078634) (lf 981902380201885782) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257831) (lf 122607895281720) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 6789140490831622602772) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 828752498637864996) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 9150593952646429409308) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410282221707) (lf 122606955347980) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896979) (lf 115455969452114) (lf 7986896979) (lf 7986896979))) (node (node (lf 909820593553129611) (lf 3506545) (lf 7231952437086679138354) (lf 909820593553129611)) (node (lf 63225878454323) (lf 14631403610) (lf 63225878454323) (lf 63225878454323)) (node (lf 134154513055892) (lf 122605479493652) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077753) (lf 7305712368694143107080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331474) (lf 8265006115321614434320) (lf 114362363379780) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 864793387868880954) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1004403883382341674) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 114360349671436) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 8855446045267516456984) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277077) (lf 8560054943508725055508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 1044949473765949476) (lf 2617319431)) (node (lf 15369412773) (lf 102266661453876) (lf 15369412773) (lf 15369412773)) (node (lf 61028197556295) (lf 115455096930316) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 1099005865245966440) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 3416479) (lf 114361155551282) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 138553095848026) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2039961) (lf 891817740586237988) (lf 2039961) (lf 2039961)) (node (lf 16712016057) (lf 7453367386077380771848) (lf 16712016057) (lf 16712016057))) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 1044943972449714246) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 1135012667535720512) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 1098971775352168490) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 101162317971468) (lf 8658067553) (lf 8658067553))) (node (node (lf 6241361941) (lf 131951865233436) (lf 6241361941) (lf 6241361941)) (node (lf 565315) (lf 122609640030271) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 122609506762822) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 7748461254658811691028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3342685) (lf 828753597075750950) (lf 1122313)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858316945) (lf 860278798225293332) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104933028021) (lf 1098953083653816328) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 1671235) (lf 936857586492817464) (lf 9731956873)) (node (lf 3825639445) (lf 9150404814656219037748) (lf 3825639445) (lf 3825639445)) (node (lf 1126021967331868826) (lf 1098983323445657636) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 114358336847880) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 127557308317788) (lf 1253401)) (node (lf 136902151184565) (lf 117661435084872) (lf 136902151184565) (lf 136902151184565)) (node (lf 16443580645) (lf 1044957721042681906) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 115462680231948) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 837755297430192156) (lf 1564833) (lf 1564833)) (node (lf 1026932878448541828) (lf 1004403881100640264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119)) (node (lf 3162419) (lf 909808495837659156) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7231925407792333471780) (lf 1335429)) (node (lf 6509830161) (lf 1135019266753396764) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857281671176) (lf 1098983321566609416) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194345) (lf 13960208492) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 3342697) (lf 9002893906963499352106) (lf 2885787659)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 122609506353172) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 936839991085285384) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 98965710602256) (lf 101162318266424) (lf 14161191059)) (node (lf 1098979476296319140) (lf 7084387493895012302902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827023) (lf 122606687322150) (lf 1827023) (lf 1827023)) (node (lf 17181942010) (lf 81371108376588) (lf 17181942010) (lf 17181942010))) (node (node (lf 12416393353) (lf 1134990677303164952) (lf 12416393353) (lf 12416393353)) (node (lf 4362559517) (lf 1008926176989413466) (lf 4362559517) (lf 4362559517)) (node (lf 16577781927) (lf 1098983324787834936) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 936838892378947604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8560172045895129923620) (lf 4630683653)) (node (lf 417827) (lf 98967723868206) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 122607894986764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 3277173) (lf 9002839868166017318962) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 16913105020) (lf 63225878437907) (lf 63225878437907)) (node (lf 12617996332616565440534) (lf 1099000914557960212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872496543863466164280) (lf 801715507710803976) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190675) (lf 963882480107700240) (lf 8560235113882099269700) (lf 99516071190675)) (node (lf 135802102669479) (lf 1008908577555415098) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 882803388063301644) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 9298275989428408090648) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 9298240000213807661152) (lf 516143) (lf 516143)) (node (lf 136355080093924) (lf 122608700588100) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424537) (lf 7231925398996240449556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 8560235096289913225252) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 113261777895476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858300615) (lf 6376095756) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681396) (lf 134148204101727) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706443) (lf 3506559) (lf 97863783383090) (lf 13892706443)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 114362028425252) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 882780301003620360) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 105563317338136) (lf 114362766164042) (lf 5838675991)) (node (lf 66524816023605) (lf 1008918479602712640) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 882810542271004722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 107758314094604) (lf 8658034753) (lf 8658034753))) (node (node (lf 87971467575444) (lf 6862999529118679597084) (lf 87971467575444) (lf 87971467575444)) (node (lf 1614019) (lf 860268901815189512) (lf 1614019) (lf 1614019)) (node (lf 1126030764498567338) (lf 108858027245638) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 114360350113830) (lf 40133852274697)) (node (lf 11745452171) (lf 138550679928886) (lf 11745452171) (lf 11745452171)) (node (lf 123709085556881) (lf 1004396185324437524) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549861) (lf 7231790284410349322248) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940553) (lf 16643981379) (lf 9002902921859335503928) (lf 14026940553)) (node (lf 64325255864341) (lf 9297996781644673400884) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 945830695786921992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 9150395792063801491480) (lf 1099005866386817128) (lf 31337759285257)) (node (lf 1116998273120780468) (lf 138552156323912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443547813) (lf 1099000916571226162) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 134154378182668) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 9297996768450533867548) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 891817738707189768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194287) (lf 1044946177043005514) (lf 16175194287) (lf 16175194287)) (node (lf 3309875) (lf 1044949472692207636) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 945837292856688660) (lf 90117)) (node (lf 1564815) (lf 9298023790048298139676) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 122609506254856) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 1098989372571549770) (lf 16040714415) (lf 16040714415))) (node (node (lf 84122371432583) (lf 3162467) (lf 9002812842170206535722) (lf 84122371432583)) (node (lf 1400997) (lf 123157785346106) (lf 1400997) (lf 1400997)) (node (lf 8855446076609906966672) (lf 882810540257738772) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023543) (lf 666607518889443336) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 7084234350616960499728) (lf 9002920936257845018680) (lf 1812111379)) (node (lf 101716973740197) (lf 112162266218548) (lf 101716973740197) (lf 101716973740197)) (node (lf 12839492374438441861148) (lf 882810541465698342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558125) (lf 9003056017858387312648) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598984) (lf 9150404799263056248856) (lf 9003056058540317540434) (lf 10330428900450345598984)) (node (lf 1531963) (lf 1008926169741606984) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 909832140437930040) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 127550328897548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3293509) (lf 7231952429390097743908) (lf 1204363)) (node (lf 15100813469) (lf 8043744272225569259548) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 122605478772748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952529) (lf 115461539463250) (lf 17248952529) (lf 17248952529))) (node (node (lf 5033385995) (lf 3309933) (lf 1044949474168602666) (lf 5033385995)) (node (lf 1581201) (lf 14630469704) (lf 1581201) (lf 1581201)) (node (lf 16443400389) (lf 81370236551188) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 7305676339897124077576) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 13691387920) (lf 936857587298123844) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 122606687453222) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 114360215437324) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 8043708241229526974488) (lf 3959660571) (lf 3959660571)) (node (lf 4362510365) (lf 1117024662674407536) (lf 4362510365) (lf 4362510365)) (node (lf 66527500755017) (lf 909834889686761540) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 9002749779680795328532) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 9002902910864219226148) (lf 11074183301)) (node (lf 1351717) (lf 13691633710) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 122608834625548) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577880275) (lf 7248535644) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3424633) (lf 8560172053591711318066) (lf 3154255887)) (node (lf 102816619602099) (lf 119861129461846) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843415) (lf 860285396368900132) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 936849886690082824) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537345173) (lf 6641530511643681980440) (lf 9003056050843736145988) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 8265069188806141919290) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876579) (lf 105014769713194) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 1098976173398310924) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 105014367084580) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 107759388057668) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 8560090972305744085012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 1098968476817260580) (lf 13355786375)) (node (lf 819750800901554310) (lf 136351522422836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297862) (lf 7248535564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 828737101985054728) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 12080021539) (lf 7305793459875714990136) (lf 1187857)) (node (lf 3557187621) (lf 918839888777314350) (lf 3557187621) (lf 3557187621)) (node (lf 104576584825608357357895706) (lf 90166329573412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 891787500258377736) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 119856968712216) (lf 1098989367538188362) (lf 10268893319)) (node (lf 106115288719541) (lf 9298086860234290741312) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047258149) (lf 1004413779524010034) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 1044943972181000204) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 8264952078723155656732) (lf 270351) (lf 270351)) (node (lf 1459221259681833026) (lf 860278797419986952) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1639378441399517284) (lf 108858899685446) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260715) (lf 882786898073387028) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 1098959680724238356) (lf 155655)) (node (lf 2214830097) (lf 1008892084880998428) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 105012488011784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084186217) (lf 122609641062482) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79174032212100) (lf 3309923) (lf 8560118005998136262698) (lf 79174032212100)) (node (lf 61026049810471) (lf 12885491776) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 891794096455729172) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 7231862342004387381256) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 85771570872336) (lf 114361558204472) (lf 5570224147)) (node (lf 134702322573477) (lf 981896881033134132) (lf 134702322573477) (lf 134702322573477)) (node (lf 794719) (lf 1004413778718703654) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 801722100888010764) (lf 8389566573) (lf 8389566573))) (node (node (lf 12416393367) (lf 918839887300919320) (lf 134148204101724) (lf 12416393367)) (node (lf 138001260109979) (lf 1135030259721961544) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 945860937456959544) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1099005860212703244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 7748461263454904713252) (lf 1409359877)) (node (lf 12953329809) (lf 9150566931048665137180) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 105014500835340) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255348851) (lf 1044950569250971730) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476885643) (lf 3441009) (lf 1098971775352143914) (lf 11476885643)) (node (lf 1466419) (lf 16912449608) (lf 1466419) (lf 1466419)) (node (lf 1613973) (lf 1044957719029415956) (lf 1613973) (lf 1613973)) (node (lf 66528440295481) (lf 9002776794681489833992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29138736029701) (lf 136349106503696) (lf 936859786321412164) (lf 29138736029701)) (node (lf 93696104730989123407855654) (lf 9298122883533751631926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206689) (lf 860285396771553322) (lf 15101206689) (lf 15101206689)) (node (lf 2105595) (lf 90167201529868) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957988797898440714) (lf 8265123213309972791320) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1423205656265441308) (lf 9298122896727891165262) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 13282160193960349040712) (lf 114362363404356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 6789167512429386874900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3162451) (lf 909817291930681380) (lf 1105927)) (node (lf 10773348927598900822020) (lf 136351119769646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758972100) (lf 13960208396) (lf 13758972100) (lf 13758972100)) (node (lf 16309182643) (lf 134155384815708) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 3187075) (lf 9002902918560800620594) (lf 5301723143)) (node (lf 133603213615283) (lf 123159932829786) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711868569) (lf 882810541331480612) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 828737105475076104) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312389) (lf 8855139800492854706200) (lf 1098992671576195142) (lf 10537312389)) (node (lf 35737953558581) (lf 112163071524928) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 105014769844266) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 945857082320945164) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 117658213859356) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526433) (lf 122608834625599) (lf 12953526433) (lf 12953526433)) (node (lf 8255266859) (lf 1099000917779185732) (lf 8255266859) (lf 8255266859)) (node (lf 3195173) (lf 7305739396888977145876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 936842192121839654) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 12214403126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 134155384815628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 74772964802568) (lf 16443662517) (lf 16443662517))) (node (node (lf 1224996691971784716) (lf 589859) (lf 8560172056890246201400) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 6863008549512073887796) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 105014367191076) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 909801897694150664) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 138548666662936) (lf 1044950576230367314) (lf 14429642887)) (node (lf 136902151184567) (lf 9298239982621621616704) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 105015306584114) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 111056849027084) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 8855256896282189807644) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 860285394489851912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023)) (node (lf 3440943) (lf 9002902902068126203924) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 747687704271306788) (lf 1106053)) (node (lf 4362346521) (lf 963882480913006620) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 1044957718224109576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 14966980700) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1138699) (lf 3228009) (lf 882798991627550762) (lf 1138699)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 1004413777510744084) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 8560027915313891016712) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 8264843985735028801552) (lf 945857084065988664) (lf 10134659219)) (node (lf 134702591025301) (lf 8265069185507607035956) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843423) (lf 1004418176765280294) (lf 1843423) (lf 1843423)) (node (lf 140754468946164) (lf 114359141564428) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12416393365) (lf 8855301930079440338968) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 1008923977966157910) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 1044940129259290680) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 9002839860469435924516) (lf 2483134469)) (node (lf 303139) (lf 9298167905236374257692) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 105015306240012) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 122609640243282) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 7305739413381651562546) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 15034056800) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1098959680724000788) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 936846588155150344) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836929063844724740) (lf 112159850299408) (lf 1044949475913433156) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 918839889582620730) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 882810541734133802) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 882798990016725004) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 9150593950447406153752) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 9298140915524447191126) (lf 532543) (lf 532543)) (node (lf 1117024664621465828) (lf 1004418178778546244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293461) (lf 765693307761541140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 114360216027172) (lf 4764803079)) (node (lf 1026919682161262724) (lf 105565196386356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435743043599) (lf 122609640030220) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 1099005860212703327) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 3359103) (lf 1098992670234017842) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 131956428636256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950489) (lf 1004411579561197604) (lf 16711950489) (lf 16711950489)) (node (lf 9445854497302812360888) (lf 936856483759947784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910035) (lf 98966247473176) (lf 9003056051943247773766) (lf 1677910035)) (node (lf 66524816023607) (lf 927853686309896256) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 1099000916034355242) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 1098979471933243404) (lf 8658067521) (lf 8658067521))) (node (node (lf 6241361933) (lf 136349911810076) (lf 6241361933) (lf 6241361933)) (node (lf 581699) (lf 14966161471) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 945864779774967878) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 828743701471100948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 936856485773213734) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 123157516910646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353743) (lf 747678908379611156) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114405) (lf 6051198663690790535176) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697059465) (lf 1671363) (lf 891813887463702584) (lf 114908697059465)) (node (lf 7852204085) (lf 9297978767246163886132) (lf 7852204085) (lf 7852204085)) (node (lf 1126021967331803290) (lf 1098968476817285156) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 1044949471886901256) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 7084360455804573614104) (lf 13959528540) (lf 13745439023113)) (node (lf 136901614280857) (lf 119860458373192) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638241477) (lf 105015306715186) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 13959397388) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826977) (lf 918836589034422300) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 882810539452432392) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 111063492952138) (lf 16175194347) (lf 16175194347)) (node (lf 3195187) (lf 9002920916466635718676) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 7305712384087305895972) (lf 1138823)) (node (lf 6510092321) (lf 7896134290838605381660) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1098953083654496264) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 13959528543) (lf 16175194321) (lf 16175194321))) (node (node (lf 5033271307) (lf 3178861) (lf 936857585553293354) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 138551351017536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 945860935041040404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 100065222246416) (lf 1098979471933538360) (lf 12013723795)) (node (lf 1098979476296319124) (lf 918836590779252790) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 1044940128051331110) (lf 1843297) (lf 1843297)) (node (lf 16980590836) (lf 1098959680723648524) (lf 16980590836) (lf 16980590836))) (node (node (lf 6789122479188201341064) (lf 981896879154085912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389140539) (lf 1080983771027472474) (lf 8389140539) (lf 8389140539)) (node (lf 15503777959) (lf 1099000916973879352) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 7748371182666264117268) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 882795694166409252) (lf 4630814725)) (node (lf 1351843) (lf 100067235512366) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 107764957872140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 127556167467100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930116) (lf 3309941) (lf 7305793456577180106802) (lf 1206980094371930116)) (node (lf 92484965266054652776169490) (lf 119860592590926) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248672278) (lf 860278799299035172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 9002812823478508863496) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876947) (lf 8265123208911926280208) (lf 1044942872669552708) (lf 10268876947)) (node (lf 100617327796375) (lf 1135009369000837178) (lf 100617327796375) (lf 100617327796375)) (node (lf 843843) (lf 1004411579963850794) (lf 843843) (lf 843843)) (node (lf 2056383) (lf 114361155076108) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 95667980976156) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 9298276037806919712880) (lf 1581247) (lf 1581247)) (node (lf 136355549880550) (lf 1044942878508122180) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490073) (lf 7305712375291212873748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 945846088949710884) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 117659824472116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405666967755) (lf 14966030348) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724918087124272316468) (lf 134155384815724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 3539327) (lf 1098976173398655026) (lf 11745222791)) (node (lf 3825639475) (lf 138554572243056) (lf 3825639475) (lf 3825639475)) (node (lf 51133398278171) (lf 122609506484260) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 9002893888271801679880) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 10201137176) (lf 945866978596896842) (lf 3691175955)) (node (lf 66524279119897) (lf 1080976073640771648) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1044942872669356044) (lf 8657969249) (lf 8657969249))) (node (node (lf 10738704538) (lf 7084360458003596869660) (lf 10738704538) (lf 10738704538)) (node (lf 1630403) (lf 666607518017028104) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 122608834805830) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 7305793440084505690132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 1044949473900167206) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 105565599039546) (lf 15772016811) (lf 15772016811)) (node (lf 132505178579089) (lf 860285395295158292) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104664461493) (lf 7305577260705321746440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14027071633) (lf 13690798115) (lf 7748542339243313807416) (lf 14027071633)) (node (lf 3557072917) (lf 864790089333997620) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605853) (lf 860285396503117862) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 1044909887320719368) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31338296188937) (lf 9297969744653746339864) (lf 134154378182764) (lf 31338296188937)) (node (lf 9150449853405433594008) (lf 981897974504865864) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369543845) (lf 882810542673657912) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 115454895603724) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 864776895194464284) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 1004411577682149384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 1044957722653294666) (lf 16040943823) (lf 16040943823)) (node (lf 3424567) (lf 114359142285332) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 9002956945263654748180) (lf 155653)) (node (lf 8191210140627507527822) (lf 112160655605788) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 945860934235734024) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 1098989367538212938) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122371432581) (lf 3195235) (lf 7231952432688632627242) (lf 84122371432581)) (node (lf 1392804) (lf 131953878499386) (lf 1392804) (lf 1392804)) (node (lf 1080987069898670224) (lf 882786897200971796) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147507) (lf 9002677715489687502856) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 684626313029550096) (lf 945870283305795640) (lf 3422724115)) (node (lf 101716973740181) (lf 1135006070465953844) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567320846287716380) (lf 882796792805621798) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889558109) (lf 1098953083654602760) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330428900450345582600) (lf 9297978751853001097240) (lf 1098993765584830546) (lf 10330428900450345582600)) (node (lf 3959840811) (lf 1117012562409111624) (lf 3959840811) (lf 3959840811)) (node (lf 7047274567) (lf 1004413779926663224) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 7248510988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7305739405685070168100) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 8265105201110486532124) (lf 10805780625) (lf 10805780625)) (node (lf 12175328513094792527882) (lf 105014366601228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731804368) (lf 115455097012306) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033517067) (lf 3342701) (lf 114360618680362) (lf 5033517067)) (node (lf 1974465) (lf 15033172040) (lf 1974465) (lf 1974465)) (node (lf 14161584277) (lf 122605479362580) (lf 14161584277) (lf 14161584277)) (node (lf 2039929) (lf 936842190108573704) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 117657408552976) (lf 891820484533469252) (lf 1220629)) (node (lf 31339772796967) (lf 9150449851752004452406) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1098983323579875366) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 945846087204503564) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 9298086838244058185752) (lf 6107144219) (lf 6107144219)) (node (lf 8389140533) (lf 1135039061183922288) (lf 8389140533) (lf 8389140533)) (node (lf 66528037642313) (lf 909834883244310596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 6789149498030877360148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 936859784173928484) (lf 13221666949)) (node (lf 1315079680977813508) (lf 113261375242286) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114362968260804) (lf 111063492804620) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577880243) (lf 14966161500) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3449251) (lf 882803390747803698) (lf 5301739535)) (node (lf 100617462112403) (lf 123159664394326) (lf 100617462112403) (lf 100617462112403)) (node (lf 2040023) (lf 1004400584444756004) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 7748461248061741924360) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268876933) (lf 7084252369413516525592) (lf 1098986069003436100) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 9298140900131284402234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 122606955757610) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 882806686598234124) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069845) (lf 10469572636) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543137) (lf 122606687084582) (lf 4362543137) (lf 4362543137)) (node (lf 7449960523) (lf 122608700719172) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 801722104780570644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 1044925280752042020) (lf 11208351879)) (node (lf 1035927981531652258) (lf 138550545711156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8191291231262545068174) (lf 14966161420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 882780298318807048) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9346855575561) (lf 12080144436) (lf 7453367412465659838520) (lf 9346855575561)) (node (lf 3557187605) (lf 8265006131814288850990) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825607806998102042) (lf 122606553104420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 9002902895471056437256) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 123155503644696) (lf 1044946171472969802) (lf 12282175639)) (node (lf 101717107974297) (lf 8265105220901695832128) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852630117) (lf 114362028539954) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 108858899480588) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 9297969746852769595420) (lf 221199) (lf 221199)) (node (lf 1459205866317692932) (lf 1004393985495842824) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1639378441600868452) (lf 122608834936902) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 9002893894868871446548) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1044916484659019796) (lf 155659)) (node (lf 4362346525) (lf 1116978477548503068) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 74773166784520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 13959397439) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83572078723204) (lf 3342691) (lf 9002839863767970807850) (lf 83572078723204)) (node (lf 61026049777679) (lf 13691781184) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512453668972421186) (lf 1004411578487455764) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896983) (lf 7305649318299359805448) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422773267) (lf 7084252365015470014480) (lf 1098992670636671032) (lf 3422773267)) (node (lf 134702322573461) (lf 1008918478797406260) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 122609506500646) (lf 778331) (lf 778331)) (node (lf 8389566557) (lf 828743699054886924) (lf 8389566557) (lf 8389566557))) (node (node (lf 10805780629) (lf 7600923333064909127704) (lf 1099005860212736104) (lf 10805780629)) (node (lf 138001260044443) (lf 1117024657037197384) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 1004418177973239864) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 134148204101644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 828752497564123172) (lf 2483101701)) (node (lf 15100813457) (lf 9298140883638609985564) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 122606686879756) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 1044957723190165586) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3457393) (lf 1044928579286925354) (lf 13624369291)) (node (lf 32439284441139) (lf 13826097230) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007189) (lf 105013293449236) (lf 2007189) (lf 2007189)) (node (lf 70926621122665) (lf 6789203534629336137736) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83417800140907063963435012) (lf 138548129792016) (lf 8560199085085080240196) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 9298140897932261146678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564843680) (lf 1004400584847409194) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105591) (lf 1098968476816801804) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 9150566928849641881624) (lf 10537361555) (lf 10537361555)) (node (lf 1423205655862738972) (lf 8265123242996786741326) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 13282196222757368004680) (lf 122609506746436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178773) (lf 7453250299084138692628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3195219) (lf 945870281963618340) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 138550143057966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13960323268) (lf 13959421964) (lf 13960323268) (lf 13960323268)) (node (lf 9224480056519836713138) (lf 127556167499880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3219847) (lf 9002920932959310135346) (lf 5301985295)) (node (lf 102816619585683) (lf 131956025983066) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040033) (lf 882795693293994020) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 9002839845076273135624) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147990677) (lf 9150287705672744402968) (lf 1044943972181180486) (lf 12147990677)) (node (lf 31339772813337) (lf 1008911876090298432) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 122606955888682) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 101161244229644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946329101) (lf 119857237147676) (lf 1946329101) (lf 1946329101)) (node (lf 17248559289) (lf 122609103093823) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 909835989198389318) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 7453313349478921994260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 9002812839971183280166) (lf 13356032135)) (node (lf 1400875) (lf 13691699254) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 860277698713649172) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104933028069) (lf 1044909887320064008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 589891) (lf 882806689282687032) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 7084369478396991160372) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021967331868874) (lf 90167202013220) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 8560199052099731406856) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 7084333434206809341976) (lf 115462680445010) (lf 14429905047)) (node (lf 136901614297241) (lf 9298276011418640646208) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564517) (lf 122607492628530) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 1044946171204288524) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 9297978754052024352796) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 1004400582565707784) (lf 15369609413) (lf 15369609413)) (node (lf 7584210991) (lf 114362766843978) (lf 7584210991) (lf 7584210991)) (node (lf 3506479) (lf 7748542319452104507412) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 747687705345048612) (lf 1138821)) (node (lf 6509830169) (lf 981896879422521372) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 105012488142856) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200706664) (lf 127558315802728) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1006739467) (lf 3260777) (lf 8560172049193664806954) (lf 1006739467)) (node (lf 11745452175) (lf 123158187999296) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 114362028294164) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 738665112927502344) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 9297861653864642740240) (lf 9002956965054864048184) (lf 10403094675)) (node (lf 134702322458773) (lf 8265123228703135580212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827035) (lf 105014501277734) (lf 1827035) (lf 1827035)) (node (lf 140754468946164) (lf 81370034634764) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10805780617) (lf 9150449835259330035736) (lf 10805780617) (lf 10805780617)) (node (lf 1126004372998013082) (lf 1117010369023246422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 105015709368376) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 319523) (lf 9298239962830412316700) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 122607492284428) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332435) (lf 1098993770618060882) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206973497100812292) (lf 3178869) (lf 936849889508655154) (lf 1206973497100812292)) (node (lf 63225878470707) (lf 16107798640) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834326425623) (lf 1098983322371915796) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 7748434226463977652232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 963849490866438160) (lf 114362363510852) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 8265006138411358617658) (lf 135802102669491) (lf 135802102669491)) (node (lf 827459) (lf 882798991828877354) (lf 827459) (lf 827459)) (node (lf 2056439) (lf 114360618139660) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 9298167903037351002136) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 8855446081551400173658) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 107764958068804) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 9002776801278559600660) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 1098992669294493732) (lf 2617368583)) (node (lf 1368103) (lf 12080185396) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 6174531596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 1099005867393450088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 3383707) (lf 8560235103986494619698) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 136354475212896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136354475983000) (lf 909832139095752740) (lf 136354475983000) (lf 136354475983000)) (node (lf 2056315) (lf 882780299929878536) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 100065759117336) (lf 1098987168515063878) (lf 1677910023)) (node (lf 66524279136281) (lf 963882483328925760) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 860288695843356722) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 891820483057057804) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971467575444) (lf 138548935098396) (lf 87971467575444) (lf 87971467575444)) (node (lf 614467) (lf 105012487356424) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 882796793678037030) (lf 40133852209159)) (node (lf 10994736881380117200906) (lf 131953610063926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573265) (lf 1004393986301149204) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641205941) (lf 6567707497755597504520) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026940559) (lf 14362001475) (lf 8560181064089500958776) (lf 14026940559)) (node (lf 31339638464533) (lf 837768491569725492) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1099000915631702052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 114358336978952) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 918833290231054360) (lf 134154378182748) (lf 31337759301641)) (node (lf 136902151184537) (lf 123158993305672) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638241445) (lf 122607492759602) (lf 15638241445) (lf 15638241445)) (node (lf 9482761497348356702400) (lf 127557308317708) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1269911) (lf 8264979100320919928860) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 882780300131205128) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194343) (lf 111057050501194) (lf 16175194343) (lf 16175194343)) (node (lf 3227955) (lf 945870280889876500) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 936846590034198564) (lf 1204359)) (node (lf 10805813401) (lf 8043708243428550230044) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 1099000913752653832) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419314385) (lf 134154378797172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885804043) (lf 3195245) (lf 8560181056392919564330) (lf 2885804043)) (node (lf 1581231) (lf 1671240) (lf 1581231) (lf 1581231)) (node (lf 1728709) (lf 945837291984273428) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 747672312182259720) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 102264245534736) (lf 1044936275868319800) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9297996782744185028662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010313249) (lf 1044957720237375526) (lf 70925010313249) (lf 70925010313249)) (node (lf 17181942004) (lf 828752495148040204) (lf 17181942004) (lf 17181942004))) (node (node (lf 1269787) (lf 1008918476918358040) (lf 1269787) (lf 1269787)) (node (lf 3959857181) (lf 1135026966556016730) (lf 3959857181) (lf 3959857181)) (node (lf 9076870068535266164902) (lf 891820491177246788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 738671708923527188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 9002893903664964468772) (lf 10000343173)) (node (lf 1368227) (lf 102266258800686) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 107758515421196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 127550328922204) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 3342709) (lf 7453367409167124955186) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 123159127523406) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 1004393987374891044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 7231952413996934955016) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339626131) (lf 9298140877041540218896) (lf 107759388033092) (lf 99516339626131)) (node (lf 135801968418983) (lf 1008918479200059450) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 909832139498405930) (lf 843811) (lf 843811)) (node (lf 2023663) (lf 945853783786012684) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 98966515908636) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 122604673818632) (lf 1564859) (lf 1564859)) (node (lf 136355549880548) (lf 1044942872669577284) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522841) (lf 936846588960456724) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9002956954059747770404) (lf 9597689991)) (node (lf 100617059360903) (lf 119858847760436) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 127556167467020) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936101522781798452) (lf 666607512983797768) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 10200834072) (lf 1044932977333436466) (lf 13892706439)) (node (lf 31339638579237) (lf 138555109113976) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 945860936114782244) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 7453376393276635529224) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 13691453464) (lf 945866979670638666) (lf 5838659603)) (node (lf 66524816023577) (lf 1117004870659801152) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 891817741525762098) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 107759387836428) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537353364) (lf 810733699665920028) (lf 10537353364) (lf 10537353364)) (node (lf 1663171) (lf 1004384089891045384) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 1044943978019749958) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326247) (lf 936856484565254164) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 114360350244902) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 12482838586) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898670284) (lf 1004400583371014164) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980549813) (lf 936830095480487944) (lf 16980549813) (lf 16980549813))) (node (node (lf 936836693155233928) (lf 138552156323875) (lf 909828285973217336) (lf 936836693155233928)) (node (lf 7852171301) (lf 918839889179967540) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057693) (lf 1004400584578973734) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615733) (lf 74774039199752) (lf 8389615733) (lf 8389615733))) (node (node (lf 10330320810210796666888) (lf 7084369463003828371480) (lf 1044950569250947154) (lf 10330320810210796666888)) (node (lf 1116994424628740248) (lf 1008919572671742024) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1099005867796758692) (lf 1004410481391730744) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227907) (lf 1044950569250865164) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 918839887569354780) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 909832137216704520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 111063493083210) (lf 16040943791) (lf 16040943791)) (node (lf 3506487) (lf 1098992668220751892) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 1044916484390486036) (lf 286725)) (node (lf 1318945) (lf 963856087936204828) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 945830694914506760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 3228003) (lf 7453313361573549899818) (lf 684626317392527492)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 1004410478975811604) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 6567779555349635563528) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 8264825971336519286800) (lf 114361558073400) (lf 5570207763)) (node (lf 134702591025331) (lf 927853685504589876) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846489067548) (lf 1004410480183771174) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889492573) (lf 738671705165299724) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893333) (lf 9150422813661565763608) (lf 127550597431388) (lf 10268893333)) (node (lf 102816351084699) (lf 1135026961187029064) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 114362028589112) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 134148203970572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7453313358275015016484) (lf 1089541)) (node (lf 12953329817) (lf 9298122869240100470812) (lf 12953329817) (lf 12953329817)) (node (lf 12175328519691862294538) (lf 90166329114636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 122609640112210) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3285391) (lf 1098992669697146922) (lf 11476787339)) (node (lf 1974417) (lf 16107044936) (lf 1974417) (lf 1974417)) (node (lf 16443400341) (lf 1044940126843371540) (lf 16443400341) (lf 16443400341)) (node (lf 66528440393833) (lf 8560054936911655288840) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29138736029715) (lf 123154966773776) (lf 891820485607211076) (lf 29138736029715)) (node (lf 31339772698647) (lf 9298023804341949300790) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922144) (lf 1098969576328912934) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974943) (lf 90166127788044) (lf 974943) (lf 974943))) (node (node (lf 3959644179) (lf 8855401009271242670104) (lf 3959644179) (lf 3959644179)) (node (lf 8389140509) (lf 1135043459230433400) (lf 8389140509) (lf 8389140509)) (node (lf 108807751488355205487820872) (lf 1004413780731969604) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 7748542328248197529636) (lf 13221798021)) (node (lf 1315106070263537698) (lf 123156980039726) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 114362968260804) (lf 111057050353676) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846315731) (lf 134153237332060) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 3506553) (lf 9002893911361545863218) (lf 3154239499)) (node (lf 133602945179827) (lf 131955757547606) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761433) (lf 860288694903832612) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 828737104401334280) (lf 16712114409) (lf 16712114409))) (node (node (lf 12147957909) (lf 8043483061248158040088) (lf 1044949476047650886) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 9298167921729048674362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1044940128319766570) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 891813885987192844) (lf 1827007) (lf 1827007))) (node (node (lf 18143888187405) (lf 13691486236) (lf 18143888187405) (lf 18143888187405)) (node (lf 8657575993) (lf 122608700391487) (lf 8657575993) (lf 8657575993)) (node (lf 7449960491) (lf 1098986074036666436) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 9002812830075578630164) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9003056033251550101540) (lf 13355835527)) (node (lf 1035923583015338118) (lf 102266795671606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297806) (lf 134153237331980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 891787497707765768) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143082815497) (lf 12885426211) (lf 936856486981173304) (lf 18143082815497)) (node (lf 7852171315) (lf 9298023799943902789678) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 1044940127917113380) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 936859782294880264) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 131951596797976) (lf 1098989367538319434) (lf 12282159251)) (node (lf 136901614297269) (lf 9298122889031309770816) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693637) (lf 945860937054306354) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 1098987168514752524) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 6863008536317934354460) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 860280996443275272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 1098987173548294214) (lf 1957999) (lf 1957999)) (node (lf 3326251) (lf 936857584076898324) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 9003056024455457079316) (lf 286739)) (node (lf 6509830173) (lf 1134992876326420508) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 122604674056200) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662171752) (lf 13960208476) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83572548509830) (lf 3178857) (lf 7305793452179133595690) (lf 83572548509830)) (node (lf 11142328850567594852366) (lf 113262583201856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 909832138022010900) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 936838891573641224) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570256915) (lf 702640711539064848) (lf 945857082992246840) (lf 5570256915)) (node (lf 101716973625493) (lf 1080976072835465268) (lf 101716973625493) (lf 101716973625493)) (node (lf 778327) (lf 945860936248999974) (lf 778327) (lf 778327)) (node (lf 8389501021) (lf 882786895388639244) (lf 8389501021) (lf 8389501021))) (node (node (lf 101715094446217) (lf 7896071238244798824472) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 1135043453861691464) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257863) (lf 101161244287032) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 6567779561946705330196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8560118002699601379364) (lf 4630585349)) (node (lf 15101075617) (lf 8855446047466539712540) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 105014769303564) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679219) (lf 115461539594322) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3482023) (lf 1098971775352274986) (lf 13624500363)) (node (lf 63225610018867) (lf 14362968150) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443285653) (lf 81371108990996) (lf 16443285653) (lf 16443285653)) (node (lf 70926621122617) (lf 7231925392399170682888) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182728842672787832836) (lf 9297978747454954586128) (lf 909834884116725828) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 9298239977124063477814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 860288695306485802) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 828753594659684364) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 9298140881439586730008) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265392156) (lf 9298140911126400680014) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 136905372803303) (lf 945863686705791044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 936842190913880084) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1543577607) (lf 3227987) (lf 114360215896100) (lf 1543577607)) (node (lf 12148056197) (lf 100067638165556) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 115461539381260) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 127558314983528) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 945870282903142450) (lf 81605370723237347941498886)) (node (lf 6863008549520194945170) (lf 136354072559706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843353) (lf 1004410480049553444) (lf 1843353) (lf 1843353)) (node (lf 17249018041) (lf 7305793433487435923464) (lf 17249018041) (lf 17249018041))) (node (node (lf 12147925125) (lf 9297861658262689251352) (lf 1098987168514932806) (lf 12147925125)) (node (lf 66524279136309) (lf 1116998268757803072) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 1098983323848310826) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 1044936275599491084) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 13960208479) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 936849887495389204) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 936849888703348774) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 113261912113206) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178595533) (lf 1004392886789505044) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980582645) (lf 74774038544392) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224996691971768328) (lf 1671203) (lf 9002893914660080746552) (lf 1224996691971768328)) (node (lf 3825639461) (lf 918834391621746740) (lf 3825639461) (lf 3825639461)) (node (lf 999919527894007962) (lf 122606553235492) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 945870280084570120) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 9297942723055982067736) (lf 1098993771758911570) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 113263388508232) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778560549) (lf 1044940128856637490) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 1098989367538040844) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 860288693024784392) (lf 13758931077) (lf 13758931077)) (node (lf 7449960527) (lf 945866978798223434) (lf 7449960527) (lf 7449960527)) (node (lf 3522863) (lf 909808494763917332) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 6789203550022498926628) (lf 1204357)) (node (lf 4362346513) (lf 1008918477186793500) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281687560) (lf 122604674187272) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 132507192074449) (lf 13959528511) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812045835) (lf 3309929) (lf 882798992701292586) (lf 1812045835)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 114359142178836) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 9002749773083725561864) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 95667175669776) (lf 1044936275599786040) (lf 12013707411)) (node (lf 828761849185206420) (lf 9298167918430513791028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827031) (lf 91265841201190) (lf 1827031) (lf 1827031)) (node (lf 140754468946164) (lf 1044916484389896204) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12416458905) (lf 1116976278525247512) (lf 12416458905) (lf 12416458905)) (node (lf 4362559541) (lf 1135024767532761174) (lf 4362559541) (lf 4362559541)) (node (lf 16577781959) (lf 122607895412792) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 7453223277486374420500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 936856485638996004) (lf 2483200005)) (node (lf 352291) (lf 9298275991627431346204) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 105015708942348) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332403) (lf 1098993765584724050) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094371930122) (lf 3228021) (lf 8560118010396182773810) (lf 1206980094371930122)) (node (lf 63225610002451) (lf 16644669560) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248672326) (lf 1098959680724262932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515448) (lf 8560090965708674318344) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182836931263069331460) (lf 1008885487811231760) (lf 1098992671441977412) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 8855301948771138011194) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 1044928579017981964) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 9298239960631389061144) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 9298239996915272777818) (lf 516151) (lf 516151)) (node (lf 131957033582820) (lf 107758515617860) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375385) (lf 6789203541226405904404) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 945846087875969060) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 13691682868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 12818546700) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676557187077582389300) (lf 134153237332076) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 3441023) (lf 9002956961756329164850) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 138553498501216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1004413778584485924) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 8560172030501967134728) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 102264782405656) (lf 1044949476316086346) (lf 3691192343)) (node (lf 35737953542169) (lf 981896881838440512) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 1004403883919212594) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 114362363183116) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575444) (lf 7600842270470639566876) (lf 87971467575444) (lf 87971467575444)) (node (lf 680003) (lf 122604673400840) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 108864469696582) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 828743702544842772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 936857585284857894) (lf 13745036271621)) (node (lf 12550791339) (lf 136351656640566) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353741) (lf 860280997248581652) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114357) (lf 6789068426640514777096) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715081) (lf 16643981347) (lf 891813888537444408) (lf 10805715081)) (node (lf 64325255864357) (lf 918836590645035060) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 860280998456541222) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1098992667415445512) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 8264952076524132401176) (lf 127557308350568) (lf 18143619751945)) (node (lf 864792845495992472) (lf 136353133035592) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16443547845) (lf 1098983324385181746) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 13959528460) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 1004410478170505224) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 122609103241290) (lf 16175194319) (lf 16175194319)) (node (lf 3277107) (lf 114359142154260) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 8560090981101837107236) (lf 1335431)) (node (lf 10805813393) (lf 8265069172313467502620) (lf 10805813393) (lf 10805813393)) (node (lf 58829174300683) (lf 105013292728332) (lf 58829174300683) (lf 58829174300683)) (node (lf 17248952553) (lf 134154378182751) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033287691) (lf 3244397) (lf 891806191956049962) (lf 5033287691)) (node (lf 1433745) (lf 13825065032) (lf 1433745) (lf 1433745)) (node (lf 2007251) (lf 1004418175557320724) (lf 2007251) (lf 2007251)) (node (lf 16577781975) (lf 6789167505832317108232) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 105562780467216) (lf 9003056044246666379320) (lf 14161240211)) (node (lf 1098977826827436180) (lf 918839889314185270) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585337444088922204) (lf 91266713378854) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 882795691481792524) (lf 1056887) (lf 1056887))) (node (node (lf 1946378259) (lf 1117004867975446552) (lf 1946378259) (lf 1946378259)) (node (lf 8389091381) (lf 1080987069562355808) (lf 8389091381) (lf 8389091381)) (node (lf 1908841) (lf 891820484734795844) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8560027921910960783380) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 936857585150640164) (lf 11074084997)) (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 122608700391436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 127558314950748) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 3252619) (lf 936856486578520114) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 131955220676686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 860280998322323492) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 7305739390291907379208) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312403) (lf 9298167898639304491024) (lf 1098986069003305028) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1080976073238118458) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 114362028474410) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 97862709297164) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 12818571276) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1044957722250641476) (lf 1925227) (lf 1925227)) (node (lf 3244315) (lf 7748434233061047418900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 1044925280483508260) (lf 10134560903)) (node (lf 127005338427527) (lf 123157382692916) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967751) (lf 127558314950668) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566708) (lf 738665108095467528) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892968591) (lf 10201096216) (lf 9003056040948131495986) (lf 13892968591)) (node (lf 31339638579221) (lf 918833291707449390) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 1004418176631062564) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 936857583271591944) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 113259898847256) (lf 9002956974950468698186) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 1135019269169315904) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852597349) (lf 1004411580500721714) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 1098986069003108364) (lf 8657838145) (lf 8657838145))) (node (node (lf 10738704532) (lf 918833290499489820) (lf 10738704532) (lf 10738704532)) (node (lf 1728707) (lf 860277697908342792) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 1044957722384859206) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162411) (lf 882786896999645204) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 91266713616422) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 13691732026) (lf 15772115115) (lf 15772115115)) (node (lf 1008921229322190992) (lf 860288693830090772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443547829) (lf 666607517815701512) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 5756068777307456864272) (lf 8560199078488010473528) (lf 1204243)) (node (lf 7852171285) (lf 8265006135112823734324) (lf 7852171285) (lf 7852171285)) (node (lf 1567320846489067610) (lf 860288695038050342) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 1098953083654471688) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330428900450345598996) (lf 918834389742698520) (lf 115455969427538) (lf 10330428900450345598996)) (node (lf 1116998273120780440) (lf 1135020364117164104) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 891817741928415288) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 115455969345548) (lf 3252619) (lf 3252619))) (node (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 1004413776705437704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 111057922941002) (lf 16040911055) (lf 16040911055)) (node (lf 3522871) (lf 945837291782946836) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ea955c06501ae099a954c5990b221b4a953c06d0b36103206bc0db01ae00921f4c3d107d14a961df869902ca0d0a951c50b0ebe148a8c9c1b923254a86545895b06a229aa94fc6e70e2d4a760dd80d104094a6e112819aa5331ba41c845278a16149a94bc5910b714a562fa85f30ab14a4e1df8165067d4a4643c88c3918a230a947d28f12b20d4c4aa528f86ba0d54534528d9cda07347404e7f9cfe07440e98e5c9cff39fc0e68e6a8b6b16442da528b8e5a1cd4389528987a200e4099925707d129de53b89688aa306bc0ea40218aa200841344393877a0e4a943c1eb03ea066a3f3c80d0fcd29de54c835114ed4a160f9820103354a0e0308268a50316642ca8748a4ff09dc1c842bf84720afa93ec21d033549ee3748392a44f1d8c91343cf8ece0f3a93cc58500a616b403f88970f2721cc3c95277807a06440465275868a05940b4808ca4e708f42c88264a38b0eec11383ce8fd3184c8e287e8a4e3030c1484395877a0e52937c3bd0dd20e52936c1b103b525ce4b98af0a4d715842d645258a4a2592580c6010bfa1562578c237013209d24c1c4150ac20fa24bcc43d087e116c2264973a3821e5a4b8c98312e225cc576835d15e125ce1a88355160125c64c1897912e20d4c4b95269808605425cdcb9b174a13dc5cf51b787aa17348db9264a4cf00d41f55265846e029413a43eb8ace0faa3bcc5670b860f4411b8099006a1de2411c8731045498e2bd804704a549862bc8680a4bf041c01b830123be49768eb81328f6721cc3d9525b8c3e18643a4525987a2073c8f2922324af20943dac80d0f692c962a6854f0de91f862cd8b2484bf1cec39b825f05351e9e1dd8773045e0f3a292c29d12a20a8c48082a512ce0eec46f88dd0a161d6c10c868f0a4a1e9c0d881bd128213e44b147a78a160a8c4808219054a259c3ad88dd11be0eec14e89510d1e14943d387d912d613f44a0822103b51f663b387188f4f1ba4379896b09ee258a347c2190eb6142c2f683b901860e0c43a887b11aa22bc3e087e911a61e9c4569255052203ac07686110c2609b42c38051013200a42e1855d04ea1f943f08873117e1e1444387d90022151412c815b0d1e07a4394819d0daa0e5292ac5ed0772030c14752538a161d6c292524784760c54923520b8aca482a928c5690b8608dc04c920304e647043e4524f8fe21eb2926c6e30ec21d22925c3db0a32145c20647f191961fc2924c23b061e491e0218252a48b0894921c0d501f94906920856d0ad24512920d03b0aca40f291fd23f226a15ac8bd523f8aca159c89b523d8242126a196c3b7065948ee3c7881ca47300bc0148f56a4570ecc91543e7805e0f9a91bc8d50fd148d60f8820301f91b8e37286e30ab1099e11e8266964b08f4592523387760f3a918c6e70e3148be2f68612a45b205443ec87f10f948ae10d83c8a4530ef437892278be61d22912c04507e1077e325812105a507760ee81eb03bd481e2a292070bc5488e1769221820a04d2125c5630495487e2c4805b07fd48768ca921b80fa23363e5878f919a1e3a90cc17100fd485e40d83e8a42b1ba43a452138ec61c4a908c89f0f99483e38485e2a41b209c40d43e387a20f8a905c70b0bc548262a292079136232c44152058e121972123c233048d480e1198033049948062e085dea3ff08cc8fec2fd049947ee1e883eaa3f3170c2ef51f78e1614c28fac171026547ce1f385e323e3207c44fc8bf113d47be17e91e98e1619723efd1e90fbd1e0e3c188b90cb91de613a87df0ef2206c1f551ed8d4605b41a151eb81f2022a41bc83723d3232c40d51e7906e232c3e44249806a08dc2b78248a3cb15ac01c83eaa3c7192437982d4a3c3041c09a51df8ada0c0412651dd841e07a429187c111aa21d28edc3d70c5a041c24951d9826a475e3e787b1914e1ec28eac83711961e5a8e9c1cf017547460ac868903061aec8e6c7bb10fe231a048c6e709e1023e0488013011d179636086cd0e9117861ee91cc8a63179429885e0a39f17042f151cd8bae02bc21d51cb8de20e4208ac115022608128d0c7f1119622d238ec5190c0611aa38dc71b0e561c723eec241061a4682233c51908cd1e2e3c587dca3931f6c417c873105d46c68d887dea38f1ca430988d3238b235445451c3919620da413c779104d46ee003800505ce46ea8e0c8cb0fbd46fe38785e290a31e0c42851bd8b0a0ff2448c5ad0ef71dec44851bb870a18bc16047f78f061fda414c77b105146e641c88bf109d46de21287870fc946d62f191b3906e46c6465889a8faf23343eb483d8c4216da3c3c787107946ae8d58f1f0ae63ca23eac8cb0fa91dfe44f877f116e19723fac7f5235f22fc3f051ad8b0e16b28d5c5750af63d6a8d4c87b234f22bc3d351a582d2059c012416182c6058401251a3818603b2592c06d04d126564ca8359069629da4caca99069e29a24c1c983132a0d6c1a7897c932b260c592834d1329260e1ac834b06ae260a8d0c1170c820b4a8cfc1ed03ea076a8cec55f0d6219528cdd19b216a0b9c886519b85e60b6c869519983de07dc0ed5197a2360bf48165195846609228c9c7330e5609f41ca5191a3220bcc16d82ef204146468c882e705fa405a8c8d03305c642e21f2c3d107c9463e8c79191005200b47835191a31e39cc0198e5ca31f00ac01880371cbd) (ReplayFast.packedGroup 6 0x4cf6111933ca6eb044492c5373818a03aa9b8c60705514dbe99383e8a6db010c129536b8aea16e29b4c27724dd06b60d681af00494d9e0d981da915322a43085365835a04fc0ec53638a4e4b140c252fda5fa0f229b0c72d0e6a1c629afc5e326bb1e7c452535b83ba49b40ed87190e3606bc372924726b30a0414253578eca4d563748718a6a7133c047469b8d361d229a8c5f108a94d3e3228748a69b17c4147534b844249b29a4c5ad268f1dec3e553458c5e1f129a1c03501714d062ea8280a67f1ddc3e4824ca67b1dbc296533b908e222299cc887266f216c25e533580f203b2999d2e70c214cc610c8079265f149c9628182a65b1dec44e532b8eca4bfa994c24d264f1f4c41252eb80f24baa992c1fd03354c8e8d28344a643033422b531f87ea4c76348815f09794c6e0b28342a63305941a2531780c2099a98ac5f90c494c4e2c88266a6230664047530f82b2060a986c2230a594c2e2cd840aa61307dc07e5307834a13ec36d84e2a60b15a4981d2a7260348442f152ff845a11e429652fd902a21f429352fb843a050c0eb52f9885a02c230ac1bd0de613ca307c6150e42183a97bc7a910294bd601f8252a5d34ba407652f3a34e03b2978c5710b714bbe4538612a5db00fc93852eb81de4ba68d3887b0a4d4b9e4588526a5cb1eec40a441787ea105a971d25f01154b8629188b190fa22c296fd22f25bb1eac07652db90821e8a96cc2a3011d4b5e07c808ea5ab17c414852d38b224a0a968c85110414b3e36d84e0a57304d400680b8a557499494ed1a901d949fe41187c0a4f31f9c3e15275808649c62ba8252a4bf017402f8204a4b31e143e048b383d222223d5c7ab1165489e00d8086a44715ac959521d9116151290bc5f70c49483e06280eca40b1d448ffc4fd0a4547ce090864b05a91a3e1de868ea3df15ac90b497987ba25e28eec50b23b9477e1e891f2a3a70efc93a51bd882649e28dbc02d2439468e11e92aa94ef00c48e949838aca481246dc56d23dd23662b2920e91af0ef495c48d58a2a4a72469c02f130523463729226919f02948db48cb877249c2462c3c124fd22fe9478a76917308cc92f43eb87a20faa1f3c3d107cd22be01c9258915b0f4c8de487f806e477a439c56d23fd092e119824a90cf00e491142bb84720aea122c23304890f261d983c8851f0ee41474275846e09d2139c23704e5206610b91a287f30f4c1fc43ff87a60ffa197c3b7065d096611a825884af08d412b425b846a096a148c3b9052110961ea842486570edc1954329876e0ca2126c23304990b0611c82c0857b08e415e449187ae12421fdc3d307f50ff61e983fc88030f4c200448d87ae1232247c3d7091d138e28684e288ab144422a47bf90321efa40bc819102d1ffe40c87fe8fdf20643f747bd90321ef23d5c8190f5507a643f81e8908f21fc423480d90fe219a3d4c87f0f511eee43f87ba80232034008480b901a202a3e9c80d0fa51e7e406879e8f2b20343ca478590e61e12437c87310dd1e76439879c90a721cc42948a7915e22b2422c8af1089216e462885a906b231441a488d91a2233a432c8d110c9221646a88848f1323543c4486391aa218a42bc8d510ad210646a88409117229c45c486d914e21b2403c8a7100d200e4538802835722fc0d5486b917e21aa41cc8bf10711e6645f87988f8b232c3e240cf9196033a3bbc8cb0eed212e465884a8e53236c394488991b21ca2443c8d70e51221646987288a8b22242a24883910e15123e3c8850a891f1644185448f8722342a247c1911615120f4c7c503d11efe3e381e88f431f0c0f447898f8207a20d5c7bf0355033e3d080ce80231e2400847858f0a00423c0c78100211df63be80108eef1ddc00852cd887e10f422c844ca3fb08cc2b291fc89cb143427244e18a1a138225bc50f096d12ee28784ba8973143c25c44bd8a1e12f222bc51108ad108e1ea8422884f0f54213442187aa1082249c3d70925148e28585228a3f142c28f45218a161482951c21b25454a661de92988123145404843cf87760f3a941c23d250549ee1de927aa5970dbc8e252658432494a915c75f2455097e2e6926481b7036c12f523d8c9648f28f2c3d123c94a9e2b49202a3c709048f1521f87a6487a912c3d92449472e1de91ca85370f0414d42538476094a235c51908d50fc61ec83f089db1454276443f87ba10fa21cc3dd087110de1ee843688cb146423244638a32118a234c51908d10d061df8340868b0efc1a24347877e0d1a1c8c3bd07210e3e1de838e84d308f41344265847a0992135c23d04d50b3e12082ce85a70904169449b87be126a131c23d04c5102e1ed840a8983145c260433f877e0cfa1a1c3bf06850b5e12082d685a3090416842d584820b52140c23f050110361ed840c88130f6c204440587b61012203c3db080d10ee1ee843a887b0f7421e44f58a2a13d2278c51509e113be28a84ee89e71454279452d8a2614b2952c3db254d155e1b692a48043155c01052478af2491a931c23b24c5077e12081dea3db0efc8f652c9820a0afc9278134a58f05fc962c8790f7323143dc52c380720fa2960c135257f495c1f452bd8a9e1a0295dc7fd10bf21fc42f47fb918a1fea95cc277071d4ade0d881d4a56b098c13280130a8e094a959c65b07d24ac641188baa55f041494452ad8f66)) (q (ReplayFast.packedGroup 6 0x16aaa3dc5c30f8951e69e18aeaa8ef004c1f854758b9a1092a39c99f28db51b459454718a9a10eaa37ce0f039e3252a36c35106aa2d72a35cc411912073c6eb546595d651941f85469820e18b424853498ac64d2412554678ada0bac126478f80fe1e3c3e59194a85f0414174942ea8cb0efc1e0801304c5518e2b68e50a8c3214c3e8545f8e7607e424e84f0a8bb0efc1e0859b00da09aa9e1c3bf078249ca681c03705ea05e4a174cfb8dee197265dc569049a48448e74c7181364f0c05c4c2b8ae64892575ccfb18e22bac2558d0295d730ac65d803b0ade2bac16c9329a65247eaa2dc09b0fa251663ce80b8a8af11642f0545581f202229b7d36f04990fe62c283f89a4b018c2054d15813602e267dcd15185632ec11994551a4a21fc6158cbb19f600dc57582d928ae1f42a2acc2b197600dc57582d90952340c2b79454a8af1ecca295455849a1f443d98cfb28a7074409a5451839a04d2a27c7cf1116195a687c19306fd33ee08381051a1e512c67d544d82e20dfaa25c3bd077e5126090864b05ad511e02083f0a88b227c2ee5437a86e02d2690c003000a09d43fa82c08fdf1fbc3944cf782664ab432d4c2ba88a31c461581f103f20a0c0ea8cf7039a511c6908aeb0e760ef439983bb13de0e1467d830b1a4a1c543858a02a88f2bac39d83bd0e6627041c2839b19f627541858714a88b2bac39d83bd0e660c541848d2519f60a0c690871519ee510e38583851511510632082d095f30e6457c543f813202e2a1ec3852877170c5785439870a0b02a1bc7990f9950d61df83bb03261b2c1bd52bba5764f724edc9db13b20e6c4f2542f8266475c12554238d4a0deaa0ac4130b0a014c1ff5413806e50b2a06c4a90da55016207858524d533fe2c7840a97c7222c32d4aed8cb6222c3e74aeb99fe32eca098be3077e0eec57683bd15d61cec399839b0e322bca67fcbe3077a0efca198cfb19fe50345758283070a33da67fd43319f6498c681942f17c60efc1dd8d25282a31c4a118039280a2bb431782bf0ff21fc43d988b50266196c0b8835d06ee33faa19c3bd077e0b44167854b2863005c1295405a80a0bb467d54159a4a0ef41df83bb273e010ca0a8cfb04a60b842ba8cff281f503c1bc542fa86234942b6856b285d50c6a1892631a06159c6905431997615bc2548d02a85f32ec9318d02a85b04cc3d887cf049950ae317865aa8470ef41df80ff020a0b3c67d541b8cb6506645e94118fa6093268dc0e326e12f8e1df83bb28460ddc0b88349283632eca0c86a52822064c3688199099631c468d8be3006e158c8de8a5b0d22057c9ee9429a57612f2a13c3c1077603e4a12c6210551508ea0883bb19fe50742689418a84346a49ef541d92a60d44529541ba83250440ff81f1283a491c2bc8c7104a600fc5f186cb283633faa0ed419077e0eeca0e941f89a20ddaa0ed411282a31c4a0c81ff0e6607c43a08cff0da615d4129803f17c6506e0cd817912a55066a0883bf0776298c1bc8cff282f0d4c52954159a4a0efc1dd804304a615d468d940f14c60de43588cfea81f1ccc1df87410776503c3695413a80a33ec1df83bb05ba0bac67f940b1a495046a028cfb28220b8c65d5411a80a33ec1df83bb281a349417682e118e233fca07c19306ed5036a028cfb077e0eec9238c7105be33fca05c6cb06f1502601f94078af2094aa02c3bd077e0b44167939f0a96190400b8c7104a634941808cbaa8070efc1e0940180c2098a9ffc3b50dba22129fed3fd15f60e6c57a53fd873e0e9459853fb93ba2c141d08af4a7f300ec9fbc3e327eb4c9c8ca534f8c924d3a9f9cfcf221a0c0481453f1806e09129f7c6890d654e96066935090bb086406293a50a4d211610f81da8e43031442e8857108a21d422b872127bd2336466824ca7db0144017807f24760f929f5c1bd0de613c29b1c21500f24d8a9f4c0850106009297bd2f707914f9e3b28718a7cb1a841a353e38ea213dc29153e18ebe4f7a9b9c21926e54f7e10c8526a7bb1a440af832ea7b7056434484baa7b31f4c3e153d78556193c18f47ff8ffe22029ead1a5004a0b141a153d386aa055c345832ea7a3169456953cf8b4a2b729e6c16d0981253e27b894ea7971a2435b53c9808202329e3c14d03a94f163ab932f842a4cba9e1c4fb084d4f061b7819aa77f0ef40d88204a77b06c41ca53bb8c06037c23453b9a56219529dbc1af25f3036497c539b82be4e6a9c5c2d9273e4642454d38b07d118a62b583e31042207c445889f0caa14fc314862b0bc616f644288a88b7716ec2a385bca76b10fc22553b3a35203aa9d8c27707294ebe0af869103d21ff4196413b8276051401253ad90a2124a974c21925d14eae0288258a75301e40c15205841e48129d3c73523c60d0a9d2c4552747211443d53a1867e1a7416a42ad82be0ab29cfc117059d0ab628783b50d220ab419687ff0e514e7624d84b0a7371a441965397803a054299bc429272d210e99b884290931efc4245399836e081296dd2db01d94e5e395872f09e607dc233539580a2161c92c53938f661f929c8c0b5271f1e7c412538d84ea01443c287e4a71716b49c4c77b10394e1e0319276a70b1bc413f8394a70700f492f8024a7030334136934ca6ff1ee440883c8a6fb08bc3b9852ca6f71d94296537990b621e29bbc86510ed) (q (ReplayFast.packedGroup 6 0x491c6cc862f070a1f7c6c1843b089e22b441487c70b86365244cc17128ba500c5fc823d07820efc95a82d904ca151c131801b00964924a5d8899255e322244cc23907a20ef42a683c1050215fca468c77196a0e1431787df191e10ec2278ca1115a1c343c1882c8fbf173493c825e89e700bca2e9403056e2fe41e883bd07820efc132854d04c6006c140857f0a9e007402594ab29721cec0fc8d5d1a5608dc1f4881b104e0ff41ff844f096610ec6b085cd014a1f143bb848b1ace0ace279849a84df0adca5c940328ba08f439983bf0e820f041dd8349297a098c13292b52956012c00d854d0afe09bc6ae8beb005e0acc8de817102f222fc6dd8c7a85670d240ff81f1077e0eec358928f297e35da137c3bd07820a045fc834903fe07c41df83bb04721f7c01794c304de01fc3c68795113249ac358928f06a6066c53d9247056a379ca3f8d4e84df00bc11c83d106920ef439983bf0e820f041dd817102f20d541a888bf24d628fc53d86d3111e0acc18a877704de31daa61c349077a1ccc1df87410776299c53494c3117e1b4c338839b14f1530e0ff81f1028e066aa60c02f104a20743ca877b00fe0d5493547df97ce2f5401a8c15287a1f7c1f454bd856e500c5f9945d1b3a104c0298585297208f41de83bf0782098c13292b52956006c2a68d59050208e469994bd298216b48de888f0056320c9238dc70c5e51faa60c34903fe07c41df83bb0d624a3c6e394bf862a066aa5ec3490e660efc3a083bb02e205e445f8c831b77491c3694bf9881e10545fc42b79c9a52e46dd82831a8e51746ee940318221044029802f077e0f0413182652956006c2a6857f1ade0adc6fc843b089e0ff4a4bc827292d52e6a5c8dbb0ace3932a5dc23d077e0f0418892b4a97315742b08dc0855f519415794b90ac6158466554b99b7615bc67342af95d6519415754b7882a49aaa5ac321063252ce1de83bf022e0b5aa58c03d03220222a56c159279652968e6817ea9431c3432e5493a95652846618171028e524aa50c3bf077622fc1bf8cc6a93b1ccc3a0949b8cee1b4aa0ed41d149d524e9578c6ca91b05c4957548580a601faa1ac6a512e20dec6bd53f78aaa1a026d4c2d9294636a466582e31ab136a616c94a31b52330c16d8cc727ee33c41768b1b18d9508e0b89422a7ef36a416c94a319860b6c663943505ca31b26d4c2d91b520b8ca51945d29424fdc6b7540fa8062faa9fbc03b27ed36a616c94a30c9e0bac18082f71aaa31ec58dc3bf0776503a157c2af16360b64a518da9290a339c1758d6ea90b0b64a51864f077e0eeca428cc305c20bb4663940f18d9521616c94a328ba0efc1e082eb294a35726d4cccb05d6356258dd45d07820eec58d8d9d1b76332c2c2940317e6014c209802d049a346e3e887cb0f261dec03e8d1b0b552f0e9a385a896370abca2e94ad0c5e52145e18cd11b5251746f08b1b2926526c2e194891a712f0ea428bc319d65234a4e54af8ef650125e1d485081e1614317823907a20ef41df83c11786500c5ef8053005e098c132801b0a9a0a0465f85c3056e1f0466a9495905e525421d5485a8ba37746738e4d280630442088c5d290a4a9aa56d4ad295635baa56d4a729570ef41df83c1295a098a5e1c03b081e4dba157c3bd077e0f041578bc3294e52aca56c01d05ae153c13254ab877e0f0413154a980a605e403f54a7a8ba0efc1e08d591aba330ca52c26300760184a458beaa9470ef41df83c105a20b3c2a7801d04d551061de83bf1b8e51046ac54a1877a0efc6ae94411bcd0ac6207841505612f0e1de83bf1b76339c7288e4d1ade0f4401d864105a20b6412687d11046499c62e42afa8ba0ef41df83c104722f0c6dd8ddd19ce39341e894031822104462e83e7103620943e992a7055e098c132801b0a9a15fc14087c50b86351aa4ac44f07f9520e04c80b497872f0ca419495293f500c5f95495a92a5276a018c14a92b2c6ca4a549ba8062ff2a4cc77b0b55525601d945d280652545fc8827081e525e40d83e8a7ef103c9fb549396360f44a4982390f8e20a4a4ad45d077e0f0413182652806012c00d854d17f22ff421d840f089e22b258dc03b07a2524c11c85c116360abc3e187d32329524ea2e83bf078215fc2c2826b00c22fe258dc03b28ba09343e8882307d2103c158d40317f10abe1de83bf05620abc58d54839786500c5ef42b78b860f4411c83bd077e02941f4881b0f8a1ddc15c82b716352f0ea2e8bc31b3a33446d4c41527f12f0e1d88da919962f0c675948329263352a41c02f0b0a104c02983d3047217041f4881b104a207441387c50f2a520aa49c02f17861614209805307a608e41d89489197e170ca4988970f8216ac2d686390c6e18cc3aa86091112217c1f4881b104a209c3ca83ff27b601faa49c02f0826524641183e8a91f104ca42c7d110460f9a6d4c5850826014c1e9945d0e8a080c1d8802d291a2f246e09195290a1f443e58d330f261deca44807d0b5611ac0718607090236a2a46c02d29170f4c9fa88d2a9130ef41e094878bae02bc14054858b0a014c11c85c3232a1f243e887cb104e1f143c994838ef622b41ff86390c6e18cc03f85ab0b5a17ac9ed87552903217c444547f8b0a0f4ca3f546595d651941e083bf0a8e0992a3fc8270f8a22b42e685c3089e10ec6fe547da68e) (ReplayFast.packedGroup 6 0x473a03ecaeb2806346c65f8011094e158c8ca807d1b522f5203ec011197e129c2b191950f961dec3e887930b0a104c02985ab0c0e350c03e4da98f9a227c3e8879d0f92470c0ff82b1088232fc00884a70ac6302c5fe8c71a39e17046384d4381c634861e083bb0551346e65f8011094e158c575945d07820eec6f085852806305420980531a364652158ccbf0022129c2b1823315d651741d882b100e246543e487d10f96209c3c988230ef61fa45e48d9d18760ae4a4a83d30b0a521415b83ff00fa16b410881590eee039408681110f7e21849ed42b1997e348465f8011094e158c575945d0fa2208c158949f15d50ac615883e89a4300442538563048651e45758da9049932fe5759403002200b40198bd4894f2baca019479094e39323f4c011005a32fa253d47918ba0044608802d0ad22fcc3f48df90136129c3e487d10f9a470c3ce889f084e02e42f184fb1c7532fe71a83e8894f51e45f980110ad22baca2e8ddd00a600b41e98233077e0f049538265295615fc6b782eb05d2394465384a71c5218e49ba47e9a8f23174a448d4728f20044608802d0ad22fcc8ca80990f921f443e691c10f3a227c13980b50bbe178c2f6874f0fd2232a5f9c5c30b82351ca448df8802351e4575801117e63174a01802918212fce575940300222fcc5ef802918492fce0088bf30af634840158029183e492461b8cbf28f21cec3998741248e1c5463386d30e161ac456e4d2180222fcc2bd83e1197e009c5758bd500622f64a5582531a86491c5f582d90b86306431783851a4132fe0088aeb280632fa5f9cbf3005e00a461d4bf397e600d45ea4cbf98c200a460a4bf9985e522462246298b0a16aa15ccbf300a63672008c3bd07822bac1df82650a9a098c00d8281002218a465f804b28f2339ca2e8cd128062f7c2098c25013252ac661823907a615fc675855d0b860ae430385df27862fe215cc23924f21e5c15c8bf88c5318a46a1c3bd07822bac1df82650a9a098c00d82811a660ef41e08aeb077e09942a6826300360a0461794ab1a5608e4a2e8d3907a651e46a3857f280607fc39d873303e207e46a5855d237a11046a1871903b634f40e9870f0b8227e44f682b5240d46f63a2873307820eec91a8625055118a657594ab280651748de8629292a51fc6ae841317d552565f984131b3951fe5759403070a08f41e083bf256a51740f881f9278e51fc6f084ab28d63104a49d43d291b1f943ce943ea8ff1cec1de8733082630542558c0b0e3239fc38789f8a7870ae444d51bd95d652ac39d873303e207e45fc8385186635cc38c81db1ad6074c3878a0e85731ddc15c87c497f30ef453e4629a8f2317457594ab28f235bc726943d0fca1e74a1f81d31c750046a3c8aeb28ba0f84a0180111bba339c608841129720f9c14194ab1036351c6b78e4d18ba4704a1e401195d6500ca2e83bd077e0f041dd856117f20fa4412879f04c60994025801b0a8e15342bf8281278651fc30382a901c65234a418c610c12182c5ea91bd07820fa4412879f0776181c15480e32906318400886a5186e2efc57583b12976319c3858628a91b15841f488250f3e30bc5f380bb237a0734697924918ed51fe1e08aeb077e09942bf945d28062fe4a32c56105670fa4a4c881c80232bac1e083bf04ca151ca5583e91036470400882b328ca49246aa943d1b295196656943d18f50ace60f9249186d004611b8aeb07820efc131804b29560fa4412879f07a251940828011013230dc11e83c1077e4ad416c83bb05660dfaa32cc3328730734a1f53c3877a0f0457583bf04ca1534131801b050215fc025856128ba500c5fc83e9103a1dec412879f07762f7c65f91bd198e49e430385a70d4a0de416c9492a4f30f041dd82a901c6520c61251bd903a1dec4128795077e0eeca60807f24d60d745344e35a8f22baca2e8415082237726ddc107026532ee3878cba9b330e1469941ff95d64f0c0ff4d8b807600bc5ef4d838aaa0a026bfc6c70b65226608383bd077e512c16b86411c691f7e91d83e889e7135431686a50cb50ade04c809b1a6652246d142af85ee0932137c02f07d248ec03e41ffa8ca2bac157826f056e52e4a01945d047a0efc1e0826304ca4ad4a55804b0036151c2a6857f05b207fc5f98bef17d62fe492494bb17b2306401c81051b320ace0b8928883ff0ef41e083bf04ca1534131801b050208f495a82d90afe151c02594ab04de0adca5c945d03fe36746bd8d591a660f4c2099249297608e46418dc7020a18bc1c287df0582368ca4a87f883ff0f041df82650a9a098c00d857f0a9e007402594ab047a4ad413782b72972500ca2e8bf9005e13cc0ff88991b32360c31c8dbb1afe0acc6c54dbb87820efc132854d04c6006c2bf854f003a012ca2e94bb1bce38d4159d4970e7607e41fe83ff089e12cc21d82b29b0708e41e883bd07820efc132854d04c6006c140823d256a0b642bf804b28ba0fa440d88270fe21f146c194bb196a353c08294389b070ef41e082811afe34bc1fe85cd089e10ec6c14d9991320b641df83bb0c5e36641bf86a525653666327831a913308e41e883bd07820a0418792471afe34bc6cc862f070a1f7c6c1843b089e525c45641ff84725174a018bf907a20ef41e083bf04ca1534131801b050215fc02581ff03e222646bf8d2f0336)))) (q (q (ReplayFast.packedGroup 6 0x4bfaa64c05b04ad531e36885b8a98b196c35285b8a4f3026c93c47f585821fd4a1d54c3a9860bac1768e72a98739d41808e86a97f14fc24954bd826a1ec43cd54bb90961eb29e2c62d020e073c46c889b1146228442587b310de222c248812f02b215943168107039e1c244c1812f0a0e195417c93c4a9731cf431254b385f607348ecd1d90499529e2eb843ca947026c05a409787ae043c04b8776a93f026c2e08424a9331614209805307f9525e17f826b039a22ec3d991e0a92b0cc4134548f8dd21c52a45c587275551fe2c284130b5951e623a8408a8d70cc4169545d8f6a04ca92ed25d254d503e39a872d280719ec38a53c3815a02bc1ca53758d464f328dac5490a8e1164204801b0875375e04d85c1236a10926bbc033005a399213ec27d03720e3a6b5c11105c60b046eb824c9acf309403e8c3b1aee359c1718d609acf15bc01d8c7b05f609343e887b31ad6359a6bbcd771ac135ae0e88d6aa653222c947c2c110ce0e8432e4d67826a041c24f8d66a3d315bc6dac03b049935de6da8c7b060235da8e8c56d0c5e093415f8dd78fe21f226dac2eb05d232d26d4c1110c72124a6cec32506bd364e00682c09ac315bc69ec03b2651232640b88c8968b2d145a384f913f11dfe3bf920a9a37222c4504c718eb21adc464881707912c763ac83c893cf0ef41df83bb16322c741d389e698af13642494c45820a00e4099924f057d1e2e0c8808e85731e2c412407d80fa0ae46124bbf8eee1eb232bc8b50cad0ae6a198bbf18c2203415c944b1876307c16c8c4f007209ac45d87b323c2074462b4bbf95d6319a3f4c1790fd12bae1de83bf0c820c2c16848998faa095a406c3bd077e0c249cf47e9882a4a2215cc2b90ad630ea15cc07d0572319c2b383bd077e1904168830b19d50ae61558ccb28820c2c6e3407d855601f42b7856d2882371c16c830d190600dc40693f10fa21ecc15c8134891747ec8f885de83ff152c2a785b8813f1f4441191fa80fb07fc60f809f091601f43f4480d81fe22623f4c03b05ea09343e887cf11161ecca2583bf077631746278107026605c43f48c670c5a4a3c32d47e982e20efc1dd86c7117d027e245803b03fe01f4a258bbf189e307c61b809f094e319a04fc301013d138e1df83bb03321b441bf44a7877a0efc320830705a1122e0ff82ab1906129c245409f849a18b408383d7002208d41d887c90fa21f3c42587b31116124424991e10266196c32e868902b21b6c27d81a504121d3435d91d1118e014440681e90eee027c27144a785b20c04a20448b806e512c6d7824d0fa21ecc8f082b983a236d2135c62d23d107fe03e83bd077e1f74a59939f0c4e0b640ff82470f9e222c6e388db1b81092615385b683ff0efc1de939f05b200eca0c83bf077a4e7c16c94b30a96189c2a787dd03fe196c728883d1c3907fe1df83bd273e0c14a59854b0a9e1a942dc8d93077e0eec0a3928e80fb0ef41df8c3b007601f43ee94b3273e189c16c830504961f3c4458c67186e0226358865a80fb307c61d803b00fa092c3e8882323ca00ec12587d110461ecc1e8944b077a0efc6278c67020e1904469813305ae2f540b88017003a022407c8c4a80fb30ec01d80110b0e0ef41df83c105b20c0416782d10046189c2aa86410502353c8ca83d1002208d43e487c50b86395a008caeb0022129c2b18d1b005a07fc124807d29460b6412587d110461fa461d407d83fe01f400884a70ac6090ca538aea849307fc68d807d0022129c2b18aeb28ba122c622948904d635746ac8d2b291e0922135c48b188a52240ff80111a3600b403884a70ac608cc575945d2896528c16c824b0f921f4441388230fd2367415c9495056e37046d78d3307a616141ff87850b8609aa622c1ff0022346c016807d094e158c5758da31ac210541f394a3104a0b643e9824a891707fc0088d1b005a01f4253856315d6517404d848b1aba522c6ac448b87aa07fc0088d1b005a01c4253856304662baca2e944b29460b6412587c90fa2209c41187e91b3a0ae4a4a8dc11b5e16141ff87770b8209ae24587c483ff004468d802d18e201f4253856303fe11041358d73186635846b585c1013646543e487d10f9a470c3ce85cd913e36a2135c1ff18e211040088d1b005a129c1198aeb28ba0ef41df83c12896528c16c824b0f921f448e1879d0b9a52cc16b80ff00460074135854d0502311469e83d501361e1405c805328d534f600881ff18e21104a258d1b005a129c57594a305b2092c3e491c3077a0efc2e682d700460f0400e826b0a9a0a0462294b30fa21e7469e8df3237a323a2e6c0111a3600b42538aeb29460b6412587cd113e1f248e1944b03fe31c422083bd077e0f042a786270aaa1904135801b050231142e68dd71a7a37cc7018e418b8623622e6ce2f1bfa39046a5809b0b9a49e26ebc0110f9a227c3e8879d0f92470c68d802d094e158c1198aeb28ba0f542e0809b084e178c3e280b909f616146eb4c4598c2313c6228c57185e1704052927989b2109a8dec1cf287d38d620783e89b9b51bca1f4d1b95d601f4a0794ab15d532fe3e9824698e351e457594032379310612382b1a422177a03ed47915d6500c8de8d1b056232fc00884a70ac607fc575945d0882465403e87c90fa21f346208dcd1bae470c3ce889f18e136a621380b909f6) (ReplayFast.packedGroup 6 0x221444488751346078c29347058b9a1e1c70384450df600d403a856123f62084445853f0a26145c0c887052a36373c207844b0f7a13dc9d686549347211c22a47bd8a262dd23dbc7bd0e511c160c88071006a15848fd882110da222c412879f1036212c28985150a321234249800d01fe05743828bad134608540be87b70f722dec42b8879081e149c38f84bc8f0f17342e087871cb5480e1ad94ac8f0f14fc2e684450df600d403a856123f6206c42584d9092603fc00591c30136108c410886d111620943cf92031caa15848fd88250f2a1ac43c3817103262fc420a807ea70f144c99cc51709a9480e04d87058a26145c038803d03224eb432a865b0e0a0b640a881c1016614048dec0c525d11e1e289851727591bee03a85130a2e369c6e586fb0d4a1ac47168d7c801f13641ea927910761e1c42887c1001e124a727c5170a32161c2c28bc79a0e4a946d046fb9b9612846d980750abe136431683d5178e14248de848d0926003c0ae8e4f24f220ec3c3888b0f8219542c085830b0a1bec3829338a37b212c45a8e558e1a1952727c5c11b89137e26f84dd116538fe01e818f1c2b01840464ddf8a2e146469492a51bd5046628b85150231364608b82d4888b173403a8e4b1bbe12ac6dc855f23f620743bd88250f3e36fc6c886a5088a303c20a85ac888b37dc6dc809b0a26146470a84451c7e181c07c84849c7f36fc2d3840f270e376a70ac5130a32384c23f80e3016936462e680751c96377c2558db90abe47ec40e877b0a26145c70a86b11b2238b60c984d49c2b01d46dc8dfb1b7e157c2d64dfb8a26145c20a84d50322303a6efc035095636e26dfc5170a32161c2c28d499a324a946ed4ce98096145c28c84068b9b12b46528c930b9a32c2655c5632405317e26c8da88b9b026c03a855d0b82317c64f84a3190e00d48fd881b104a207c8e1879f0b99317e2e083d524f2470c40d92670952321a50ec641022e0c3416a4a1383a602e203acddf143a36fc62f83d100ea499c727407580ea38fc6558a1d1b7e317c01a88250f3e33a405c8d490136284a03ac4ad00e9377e03a94f52a0a317a6b8c8250f3e02e2674cc5f143a36fc01a91bc982750fc9c783ea9447230c4434a1d895201d2509d50f1bf5284602d858907f9238631692ad23c101d66b88dbf1caa01d4a8d8ddf18be145c0f981fb0a2a146424e84ab1c7e38b465581d7039e23846fd84d9143a288c1fa8a0891c312ac655849d1c5a38fc03880312a1e352472785c3278901d66b88dbf00ea37ec71f8c5f03e607ec2558cab03ae073c70a85170a3211045088a1329fe28141fa8dde80eb317c60980291ae236fc72a8ce903e607ec28a83d5013638fc24e84ab1c5a32ac0eb862d09b2041c0e788e11412124c03a952190a21e026b8cd71006a317aa8ad2910d7535c66b885130a2e33a4a84c171275935c672a8d710c5a15ac8fd8821111619543868e3e9ae339542b591fb1042222c40d87f1104a145c28a8e2d07be48f46b895150c5e1ed42b582ed10ce041432e83a10581540e42d87a0a75b1a9426a4ce9aa0637ec72785c1275a36fc71f95211c5a1364a918ce91caa18b4249800d000a109c8dfc83707d533a6a8491bf19d1548e2e0884f10a220e4410842700060faaa84d509248e32aa8dfd3ad1b7e38fca818dfb1c9e159c2e0803b07d6207c44f91beaa134eb46df8e3f2a4238b47278039020e5422a90ce3f1c9e4eb46df85170a2a0f7c91e8d71094232ac01c81052a1354241f5551f80c6492a9d6c4a91caa1274716862d2a0637ec255951f1c7e32ac41d84d9020e4eb2a8fc49d1c5a540c6fd8e4f0b8238fc93c8c5eaa3b170426c8420aa37145c28c94d2aa331e0c4105517961a277c27c8b0aaa23041c0975503aa0638b4a889515894232aaa89c5550935544662f80312a1e352404c85170a2a0f74a818e2d247a35c40828e3f039e02e43cd87b1025d5176a2e8824aa1320943da81d1025d540e62f950f2a0654246558e4f1c7e26bc6a487390e62144c0f981fb0a2a051c0a183950e1e074c5a289e5070a0e5c6b88a03273e0da4919550f8a2a1464a86c0af0bae10faa85c64105a9542672781252a0a541c6df84a91caa1ce439881f303f638fc0eb87130e1228642208e14aa0f00c408383d724ae499aa82c1cf1c7d032e06480cb0eed540e71f89af0a2614544a381f303f6076aa80c5170a2a5362a7fc5170a2a146420284070a9a53f600d843ea9f700ec9fad3f523f553e62bc9248a9ef04cc956d2ad0cb926be39c87310e31251e4a394f7135613f44d754f789f213ec4da54f5895a32aa9a6c0cd269953ce28b8515172213dc5cb54f18e721cc4a77c67d0e2d53b6a718522a9d7145c28a84f709fa288a92bd257025d53a63af92fd84364bf2a73c75d0bd6085c977d2ef079153963ad926529c722c430954e18f321df2977d2ef1025046608c849aa9bf0bec6da54dd8a2e145407f8107020a314c61a864b0935536e08b9268a65318bc08283e91036209441087f10f6a4ca2a6cc3df2479535e1518380a9ab310c9528c2ca9a7018c20354d18d1205643ac835d079220443dc885b1186060c25e84130d75533e37981bd07294c2e2e0848b8ace122a4a7c06d2615251e4a3894f129148563b19214a99b041431782ed0266493e92782c0a61307ac98454cb8ed6)) (q (ReplayFast.packedGroup 6 0x14e43f481331c9e1ecc25488bb0112377a700c57f1ae137ee2c385850b3e04946d4c05917a135c628b8519080934c628b851917f64a945f24d01895a167c39885130a2e1cfc632c6d309a92f4e28b85191b024a946804bd18a2e1464a6a4bcd80a21e3a20ec5170a3210725d6c4ad021d20de11b855d28f516f639c87310e3201642de8c5b0e1e31923dece5b0e1e392a2dec10f00b2010c39c851303e607ec28a828318b60e5461881db168a0e1461a85a1822e0c2416a854b04a50ed641b8a34821f308c02cc3b500b2543c63c85bd00ea32942e186fb0aba168465c84a9190e00d4087870f23bd16862e18237179a1c24643849d193e0f5c2d043b58b7a1ef402c83b500ea543c6608ce5175a12ac6674bad8b8602642ae83d1006a2f3467a84a119be499c3bc881b104a207c1c1884b0f3e227c50e80b90bc6331427d8da8876b16f41da80588907038c2414685a71249aa1dac4ab00ea1574a8783b50d0a351469b83d109423504933882111162eb43168654975b543c9238d528e0f34ec9528cf88cab1c2432a4685895601d425086850e0e12b46e5470780ea12ac2508685175a15743838627095a38e431c87791af20e0c08b830905a92eb603a85870b0a286e2568dde8e0f0f442e182370e0d1a162e182370aba1a141e88bcd1b7e389c3168707a4fe499a342c5c3046e15746d98e4f0d0a36e21dac4ab00ea1574a8784a1095a0ed469b8db31c9e36e46e582370b861a161eb87090b4318b490343b58d4a1574a87841b006a16841f48825103e1e7c44f83b51a8a354c3588d31061e064c28a851911b216fc21f8093004602e40e09268876b00d45e883b5143516862898517081e1054a7f84d503222fea1dac5c3013200d42ae85130a12145428c91df0b420fa438386ff0d0a206c412881f23821e7c44f943b04e650fca4185df076a13ec27e80c30c122eb499d935094371a947258dfb062a286a5e8c03509421a945e68e271bf618b42d04bcd87a239048f892669437170c352855d23be168437b862724c116862e182370aba0f441f4881b103e1f1444f85a10bbd172e1c28b448b7b01d465885bd0ac2157c2e58dc48b7b0164a8787bd19de32c42de8035179a37122dec07500b232c43de8cef143616f41f48dc52a1e2f367228d4d0e721cc428981f303f6145492392631cb61c4c184839503b635d45e0c3850e1a2d125dbc62d0111172e2578e5a8b7b16f465845c78c5a196a2dec4ad1cb620743bd881b094238cc1eb950f1a9a08dc50d8bb717a6142431687c50b8e172c2d685ab0eaa1a9c2de4bb78a2e14642c385850a392e060118150943753fc6f2840f095637124d1c4411931043e087840f191923f6412879f29051ef63de8058906f2edc27c8bb88f7b543c12182848f6f1e743e891948f0f045c0a847059ae247ea36fd1c3293d173620a83e68b930e143fa45c58b0e014412b45438ac6465228ecde5254a348a25bc4152981114e1928d06888b10542078dd12a36300a20ec5870b0a0ff665e92a519a50fde10d875f079248b495141cba71e0fa20aec5130a2e056e0cc84d4821f145c28c8415080e018c5ee405980ea145c0f981fb0a1214642e6810f194a324c5e081d719720f5404d855f088a321c01a91fb1036209440e87d523861e543cf877b0df6016421385430b8a17240ae8c8d254a546c63a8bdd00a210544d1877724d601fc12c815b0d4e1ac435687b702fd057665c8ca5190e157c01a91fb1036470c04d81f303f6075c02c84270b9217142a1853f08460f5428b8515081e114c0e58b810abe00d48fd881b07ee05743bb41cb891212c20aec15d0abe00d48fd882110da222c5e085170a12145464f83df247a31f408681cb0d1239520e5c4bb10c2216c3df88870396147428040598df6157c01a91fb1042222c40d882707aa2f0428b85090a2a136426e8c9f07be48f463e82390c5e1b7c35386ad0f8a171420e888910be1c1425b84bb081e01641fe47058a26145c28c8ba909f2286a37dc5170a32161c2c28c75254a323236fc62f1ca9111665c844500e9114650684f9171111162af849d193e18b42288c8d0b0a1112228c5170a3210142bf8445801e1704658410f895611142e680750e721cc425086fb07a2158401a810f08a237c4703862d23f6206c26f87c50e26112c700870911f9137e28b85190b0e161468592a51b9d114601a80750ac20f4425085170a12146404d87bd17a238e43c3841511a61b7c40d8825103a209c3ea91c30f2a1e7c3bd8427084a268c26e84511baa4a94689858700a2522c12b93ed0b5a16ac34585ed02ae1ab426f44518b0a014c228870507fd1ef601a9279106e47ea3c3c4a11812064496b8e0a821f12840878df10b8238ca382c5ad00fe1a9c356948127b51b7e01a856123f620943cf93ac821f14fc22285cd0df600d403a85610a1247ec40d882510961e7c3c38bcd1c0e1c145ff84150dbe124c006810b021e1ef42f789a310924eb607280b49093212422a49a3806a072c07380b28f7b145428c8b7a8dbf10545e680350ac247ec40e877b10361f5441385370a2e142428c86df09b61ef4a4c8dcf254a342c028948b04ae4fb42d6826f0b561a2c2f681570d5a039407388b28f7b10545e685090f7a144c2258b748f7b17bc36f80350ac247ec410888b0a7e13dc32a86a70d5a) (q (ReplayFast.packedGroup 6 0xbb431792892a124aca28ec5170a2a041c0828d1329b233f225cc039007616f465e43db84c60a4c1ca40218476122410081fb0e7e00fc030841d24fe50241a18d5b02460b6401082630c72009413c8d37187e17246e2415d905e1f42040c0810aba12e2040c15d1a62167c04083fd0b7a00ac28b851907b614746ef849d1caa14f4952853b1a3114f66ed853b85fe2c4a28ec4a907b7145c1ed83d102ba34c4469881d0ef620943da859f01020ff42de853d0056144c29d812f02e2147426a453b81020ff42cf85bd039a2f4228ec15d1a62105402686a524d50ff628b851907f912e628b85190a3902062cf80811b510f6e28b8519178d020629e815d1a6200b42b185170a320bec12687c90fa21f3c3f8884b0f66208c4458d03285a04d41ed8bd302e64a9429d80810c9639543f484b923a2127c6ef47e98a2e23d4469849d1b4112e695d84b88c9718e415f849127ba1a44a14453b8a32145c952815d1a6254041988e5500420f5c4698da10952377c29d865d092613ec6ed453d820e041429e8e550c9602021edcd0907b60574698802d0ac609343e7888b0a26145c681942d17a605c426a86a50d96377c29d865a8e0f00b42a146fb86620de20aed51b1ba203e4a8d8dd11a1201840ae854d0a26145428c84850c0e022c6f28015004e010421f8da12616373a2d1c037296514f628b851501fe041c24d8e548a77145c28a862d0c5e395491e808082bb1cc439f859f2a3e342411e806102ba0204a80853d1caa2f4c29d8cd30b7a00fc9419317050e49fc6ef86d305f21ac43168a63058a0b1c2d1855f0cb6368445a83d90af647040128559012609e42df82731a75168e31681070ac200e432d88bb011a1ecc8fa453b82ba020429e8bd32a3e34242cf85a30a760bdc50d810e8b472f44a8f84df1b420574040853d17a6158ca808e55006609343e7888b09522edc6ef44df8ac634f20aed51f1a120184100873f055605741a1826882bb547c6849283262e05745e58cd2883b0c44a04415d82ba00dc1748563050e34245e882931a76026412687c923821fc4139853f0b4505762cf8da8809b167c2bf85870b0a05740268d312a3e137c2de810f083a1bec04082eb14351bee2cf857f0b0e16140268d312a3e137c087853d17a635c450d453daa3e4cea26fc5870b0a0134698815d05b215fc684853b083a4bd4a04854b1bbe0be41768bd309be020229dc2e905ea02047008bd289bf342404ec33105a60074a4a404d8b0a161c2cf8da90b0a161c02687e91bbd020628b85191a0101362c285870ffa393c20a802f178a160c29785390a7614f428b85090a3212b437d849f07d236fc72a881b020e212c248849309b2136c26f950f010205dc0b984bd10c21efc0268777013a1c1a040c5870b0a127c72a8dbf0a7212b437d81070ffa393c20a802f0a5e0fa440d884b0926136c24888250f2a1ed45e285830a1204bc040807f0416013c0269503097935c60ae859f05ee0be49a847fd8b3e4dbc2c285870fd212a46ef47e985fe05762c285870afe167c3f4815d1c9e35c4684924b1a621ff49b7c4ab021d492e0cc80411c291ff601585850b0e0574727849d1caa161c2c287fd1bbe14bc6df8b1383a21c3447047fd82ba12a4727432b8622498a0aed36f007216142c387e906922f142c1852f0a7214ec29e857f0a2e142428c832b1bbe1b2c0ae83e91036209442587b527124a94925951b009634c43fe8cfd2a020c1c72a81070926124494481350eee06940ac84bd02ee2c4c0649502a7134dbc01c852f0fd216142c3832b1bbe1b2c0ae83e910361fc41a485830a7215fc68485a3250634c43fe8d5f0c820c1c169801d04d11ff601c83e91036212c3f8810525120afc0b9832f0ffa127c42f8e55097a12422d1c3230662357c08282be82bb16142c387e9082a0574698432ba6de00e42c285870fd215fc28b85190b4610741958415080a34c45e5cd09033200fc70a432ba6de00e42d1841d0b0a161c3f485830b0214bc29c857f0a2e146495986ad06561014684432b80720fa4410888b0cba4acc1a48bc50a2e142428c92a50dfa221c3fd8bcb1abe0cac1818331149d2f2e01c83e910361fc408282bf27a64a225e2c5170a322f2c9528bc48b4714bc2d1536f8b0a161c297859f0b7a043c20e84ad0076377c2d1d36f0a5e14e42d1941aa6a316f420e533b9a12380603094949bf700dc0994d019abe4a9467e47e98b0e16145e98dfb2a0238046988d010056395408387e89cab145c28c8d13254a3752680cd011c17167c5d64d018b0e16145e987310e7e167c6ef86d30d62298c705810f028e3402705c7310e7e167c3698e010a26145c092928509a9380639885130a2e1cfc2cf8e5518ca37ec70586fb0952393ca8085852a3638046ea4b138a26146458984f91b7d380670081070b0e16146df933b026a073c5e8533b8a5e4a8e3d8882123f539566fd95010b0a546c6ea8e0b0df63804083858717a614bc0b881330f621ecc3e788bb1caa377c126841d24ff15e418592f49cab14bc29c80889c03380401b841c9c1706446804e018b0e16142cf85bd00622f426fdc5870b0a15fc100873f068637ec37d8e011a12382c015928317f5382e2c385851c023424100873f068615fc9418dfb0df616142c38bd31c02357c0828d310fd305e42c285870a5e) (ReplayFast.packedGroup 6 0x3dd420a8f56aa77018c232501f85da0c0480f553985860c7a421c84308ad36fe6df9050a39b055c1aa91cd017518363aa860caa6f426c20790909b6b36d489b4dbf9b7e40daa9ac157265d3ef60ab8fbcaa671a2425e55318eb6149aa97c15702fd54b63ad851e9dcb35047cf4d539aa63b92197c7fb065d40d620a841320692336466807aaa5700ec8fd5529870e0812a93c67f0af947368e68182aa4b1c3c385911aaa471624200551f805a1c1c2098053243554560b68344913322643e45505805a00cc73755039dea45dc20991489ecb3e2473784131ec94546780914108224542a22d4450f9953262c494c8a9eb439c761841121e1537e01987b72905535601987b7016d530e36885baa807090ca618e8505d23aea8f3d1e7084d078601b9194830b1cdc3979402830306140f08180a9831fec7de54bf92ce2a5c1a88a74a087408c7448415205d3e5688e8ecb082a43b2772d0431f2a0bb480d48c780be1302460c75727a5221603682668f771b2c1c04455a9863a5a0d5cee51e06103c76d40a38ca61d34062851104221adc46388c10f76211c0f493ff110a05fc0c184550206028c36d8129025601cc0d5877ca967085434581570eae149c43c94a98f721fec4618fbd02fe0bb435b5497802a006c046548180c2017c1a3547b8eae514610a8526a04b408c8128e88905f1f6c417921ea44f005491348339d2e1044821441787ea105c25e8857106540962089024a87312749ba542f87ea12f20a8c11705a5045608a8150a85b104c20a9126a853133424253dd828e0c829e9d5150a4d02ee34586ba816f02ec00180b6a47748ec1f353cda522149a9e5c1b10725288e51186ba8c1b183435d93c5918622aa5dfcbbf02694f0610f81d4a767018c20442c18c5e041416053af823a0b4a9d6c5a90ca21f129ccc1d113a94e3e08288d2a3df0f448f74c418ad231026b5c6391ad54976019925ca713143c9d752eb84224baa4bcc5cf12f1477e2b391de8113157c04453518132284a32ac5650ca909ae17f826aa6771594a4b530b806e50ba685c11d1a152f2e10c8bcaa59700cc8ca453d806e14f290ac3bd24294aee01a91faa56b159c8e752b3844e4f02941c23b256948862b7922096370c3c58d4cf98d4633e26bbc03b1aed499e1e8926690ff08cc43f523d824a16f268ec76725950f7e1ef8d1ca44300ec1f451f58b0a161c83b45cd8ac217328ecc0990b8609ca8e8c5710d8e4a5a8a5c58b0b1a1d226cec2dd1b39448e2b994469f7b1a2c1964fbb84ee533a76fc1b309e13b3e17a82f91d2d395603584069c9f07d40f681d69c17173c21f4e018b261022698c067040934367008d0d1a62104c8994d0d9a1a3b4a700ce011a1a3b3a700cd31224537461b382649b7f103c81f4db5a296103c8bc4da98b0e095a6b8cd7105d20c048694d719ffa0bac7de4d539aa60bac1748fea9aa73eec18090ca9a83350486f83011f85350617582e9201d34c620a8411228d3436779840f1dbd2c6e92392490aea2c6a685c1fb03f2340e9a782d49a03146406a820499fb084c0bf4cf9893e4f3262bc20d042e084c47f4c3590d6213a618cff7209e0c048ba4bd18bf615625e5c0c3276649925e3c0c50bd6115a5e2c72f0e6e1c4a5dbc22511aa4fa428a9398962708849194a1b818a032c3cb80b493431d5c9e548f59c0e543c6a948d38c5e0afa3fec5130a2a2e0c50484fd170d1fa618082ed19891f7e27b89a08d03041c62b464b9096124231fc107020a35a228ec5170a2a18fc24d44b98c821a021edc03723b100861ed84a90042333c2b18e0b006e46543e887b3006e127c6d9810705f604d40e88db8804312a42cf85bd024a0f6c24f83df010236cc083802117ee104c2de8c3f024a07cc0fd81d5039a27121edc4b907b6020420785610b3e1f7c12185bd0072041c28e83e9103620943da879f0c9649fc3f4464b8c962f5a3efc4b907b6382c040840f0ac200e408383e9104a1ed43e9853d1852192e17894508a3b00bc040840f0ac21f7ca5444b98b3e192c256810f00720204207856107d220943e9879f0f6a206c1ed83df0a3a1fa412184b91b691fa608380390fd230a425c94508fd31fc4141810700721fa431c82e5058204d41c281cd18611fa601c8c35287234b2325c3db0102103c2b0873903f6167c61c80590062041c1f488250f6a192c6648579039a04d416c82e504a6355c00b864105aa0a0c1ca464b8b3e30e402c80310ac20f6c08394b287b702042078561093e0f7c2cf8c5300b200c41f4881b104a47043e9864b1b1a167c02c8561093e0f6ca6f8cde87b70c441ed82831ad238cca1e8d408c97167c02c80310102103c2b083e9104a1f4c3ca87b5006252a4604853d19be502493f82d91ad20734910453d85ea093229dc5790622094a28ec30707b512e617282fb19890f6e39c81fb0c820cc416982d1003a0f6a1efc59f07be016461643df9a320f7c689853b0b3e341c25c8081081e15841f4881b2386212c412879f0a3a30b40e785c90a7a342a2e4c4d9297e49e229ed50f287e33e229dc3df1a26049402681f303f612a46948d190abe18b46868c2d03ae073c29d84411a16348c007c5c1001d14ee68c8d290e721cc469187130e1228621efc0810b3e127468385610972103c24e8d070a2e14541ef923d19fa1474289849f1a52))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea610893a8a5cb4b94ad756498eb64f7ab23c7610e2559163aa93df10f221ec46188a70d66590e3928612ac8314c49ae80b6ac7f4794af98504ac7b15ac433862f255958ee20295772c73165c3a456318a8e094aacbd3fd2c6143e6acb90f8ac6f169453055658b4a5594ad85623ac462aaab1ac5ed2b6158ce0a081dcac632d441cb8b3aab631d54ad847ef8a220ee42f887ef052158beab28612ac5b05940cd4fe79fce3fe28ebc037049a475c096562b8b4a1aeab14d5f30a0d589e32082d6ac47588c52a5625811601740318468ac470e94545562180c6022ab0fc5d3086d587633786d2ac3719bc38d55b38eaa56cab0cc227079d585e33e871aac2b19c438d561387860aa2b08c75925f9583e2d885af0dc54e960b28380a69b4d349d288470fd958360108074826f15bc0839412826304dc00281309aff162c6bf560b873627027f3cfdd081e3f9ab04ca7d138a0e645454bb593862a6c59ac3a114f528d61cd8a3493eb27d459a4a2f976a2ee427d8a2eac0f2b5c27d89ce84d71594135533b80624ceaae6c56f2b99562e3ab958a921b0844486526186164982a6dc30929b53ef61aa8fbca64317c49905605805a092a370c69d0dc14f2e37693caaa2b1a8ca8a48858b36221250dc095143521262888848918f018c46355b7ab6e54c2700c45f1c01580e116852c91fb23f41f4417d842a05f2b00c017003a0232affd579050957f62c585730b6d57ee4e38a7f07322a32a66c3852999007e00c801f011957e60318e00abef0184ae455f589fe57ce435881eabe313a40df55ef839e04d400680b2abdb1d54a5652e1845a11d492145958b2a0992590c159164118463ad92e10c2157ae0e69492abd32a2c554835314d5579e5458aa906ba256aaf2c2c32531053e0a78048abc7162caf0c5750b6d577e2e085c3210d5776183834694db2574546835114d9576e55b8a8d06a629b2aecc56526bd575e73184151e89575654a8a7306a62b52a68c21b041e270a733ce67081e39b28a9c4150822454aa3ac21329a102960529474a4b3016c92c416182c24a6aae9c95d156e0d745465327a3d24c9c91055d186420cc418f55cf8ac64632ae6c5670ac24192ae5c5630ad215bc8a055c98b2a099aae3c62f0cb9571644595c38c5a1972ae0ca95139e0e6454154ed8eb653b2adfd0e71d8610548845547aa8e3a9290dc02d24360932622c325188956f601c9222a48b11c492255bb8ace4a22adcc5690499537e2b794dea6bf170c04c935f016955ce2b39240a0ef014c02890768cf719ec2be4949929255caadbc75b29c556d691b934ca7474e8c9d2557b828e4a1aaa8d55109a952961aa94a4aae755ecab955a18eb256841e455b3aa621694a7155b18b4a184aad7c75d07914fe62b793f892ff0d4c1ae897eaa5b54b4458c8b10c1d3d8e2088f62a6671d6c99955ad8ce21b4a5a3c1ed03fa03f24a4d57b042608344a449f5968e0e6c1d389f4968f2d1c1cc8a32892f125c26a55ab84ee4ef2ad4c54b05a94ebe1ca93af0721569e3ab93cd1341561e0fa81fd016205822e8c7450e8617441409587014e0812ad2c39f1665568e23b844cab43232435c40a386b61a240ac80a2ab3f016c12c559d80f206028ffc14d03b91c9e3a691fe882f01e42d2868902b2105a196c7270659566e1ce839f1405562e3ac958aab330bec7fe490d84260824486557588da4df2446c21b0a4d1c464468710830b1cdcaba818525294f4e3ab868927a5565e766841121dd56563449594aad30b0cab48392aa47016ca91559584322302ac9c40300dd56462e09206ab1f0e7c4f8558d881e18a2ac5c74d16d11c7e019871e96630e745985589858609f2334c669058e0c62ac3c0ab2af12cd64ff8b3507422da2ac1d583143256161cd89f2ab070e9c1cc8b40ab03434c1719054aaff1cdc39794ee8653055c194440d8b2610324f4c12913d155f632082d2aaf7086c1078215128955e62e88280aaef164c202514f8a8e453a5b5c2e521712cde5b58a0107422cdaabac669242527e61cb83a3074a27e2ab9c991041227faab8c7370e5e1c625c6c7590eba2e328a7c5490c0944fe89f9189081e453aab7c5a51df645368a68411227549863209260aadb004c00a80e0aad722c4a96413982c204e4012527b858649ecab4c1f50685559e23b937c961713dc58541a589f206948ee5565a78a1ae2ab1c85f10294f2e16593caa953055c34594a8aabf0fd4aaf8526aac3162c2db555fa7464c8209cc13903351b861b286e0a94b055c34594a4aabb0d5c531555b86860d040b48266a98353043d052c585860e4a948c23d04820d02820d2910d712f462ff8bd082fb4b140be46e1858e4c6a270c6e103521382421d041082240e238fc56923291af606288428d731af438f86b8aab31a2435d52c7842a055c9635557819a210e0af83f50d22210a196c7fb0659553eaa784d4a65f1d449975555a21243c420790e6aaa7041c1ed5551893a1302aa7c49526e95386a7080b8a94b529435b554d8eae149aaa5c023003a0382963d2c70a41552616191ecaa8f428c20a9090aa8b05b41a3554388ee08bc9bd4d539a82354c2098454aa83057c25d540386d61b4a80fc2150422249a772c75715b135066a08ee5203e419a6b8cd7120aa3e64176901c88ab500c22a553f9eea1ac47bc553d9cd2) (ReplayFast.packedGroup 6 0x229cb2186ba99d30edc0ab87be999707d41c94bc7818a4b6c5e34c838dd21f6261dc561082a09ba5e4c8b124c92c661b19514947b17b43ad94e32c91267e2a6855505aa556a4bac9752aba267a4bac35906ba25d24f3c1810c73084c9bf4111822218e24ecc73d2bee0d123fbc23f04760a123fac243206a431c1748fe48fc715bc2b190ea8c6f159c2b0856b231918ce34c8342856f1cdc1c9410d835a0752084c10d05b204246658011077a0f043198d33290e368c6e08c3b0b8215a495382b700664c0c3e886f70e161e746e38ddb0172320c0e083a106260c344f38ce91af518ce1368109050904360848ccb077a043431982e314a118ce0868109199630ec01982e3021a042466583bd07820e1469994871b46370461d85c10ad24a9c15b93030fa20e84a2c410d8212332c1de83bf07763564a20944900fa4e7c1688daf0066320c31388b9060205c4a1a8a20821335b46ac8a3d179200441de83b1077e0eec3fa8d7b064a30ec1418d991b8234cc58c82db287a0f141e3828b05121f8c3fb82bb057a043408486370c6622ca3facd6d1ab22c6c641810513b20b641888dc70c5e35b46ac82831b32370469987f51875276658d8c831ada35641de81f103f236640ea8c3b05ca07344ec4a3d947a35b46ac8d99850636626b6c07d1ada370251ec3bd078228f26edc031039a02e26dcc56905621c7a6b6c3bd077e5124575880d1b5e371c99d8c829a8b0e845994d198b0e16aa685c3bd077e0c141674ce9864a3562672c6c725e1241e1098217120d316e0b283bf0e924c641a383650716342a607c5f12aad23ee2e185e289074d74a1f42719c2634646dc848300ea09c4b5096a9181d09c67098c5b1a3236e424180750ac25a9c67285bd00720fa440d88250f3e207c44f82711bee01341e8809b19d25834725947f1c8a112c2e088fb0f8933a668c8db92d4e339424185bd007235b41e882350eee33a402d8dda84e3470468c8db92d4e339424185bd007201d42b0950f1a8a316c722943b23b209c4a1f83a10bc5352611b80990eed3296a84865a890739146528df71a3236e4b538ce51c4e4bb460796a10ace17041f3881f113e316c225809b0ace00bc28985190bbe181c24196a4994b34646dc96a719ca389c9768c0f005e5a846a4857507a2543c6a28c5b1c8a08dc04c856707ce206c3bb8d6d26da3292713cd191b725a9c6728e272d5637dca878d4518b60264722856724ce170c92c881f194a227c18a85e30e16392ab55cd191b72389c16c96a719ca144c28b8c5b0136496465283151c9615aca3f92bb1042222c32d86a5028e135292ccd6d05b2073409a87af0f3202e2713cd191b7200d462d4d19ad6a110462d8df71c8a0f5404d85c11c4e01d468c80312d553466b5696af1bb65a9c672856528fe5adc68c858924b235b4b5556b78aca15ec2c8929724c616dc35282d90c0e196c68d85dea4b308d492c4e2798b65a9c672859f0b7a3914254849d1c964cec71356b5ad4e3394b59c57b2d63011c1f856af8a2e1464b4c56a9881e546c6ed56a7ad4e36e4b54856d2d5b12a472556a998b65a9c6dc96a92d5712ac65256a99ada168ab53cc5b006615bc8ca87d11046499c72256a5a7220f9a6a4c5170a3201440298d48ad47188424256a18a2e146420a841100ea5a646ed569f8ada5064ae14d6d820e04146b6547f8c5e18b46b6cd6d2a02389a9a3c62d092548b62b18707268e51fa44cc8992329219611081d890b3592491695ae8ce7219442c46638ce6198c2ac56998b1e10120ddc1bb2d315a761b187a6ad3706f43798392a38b0dd48e25699836e0092b4bc5f72ac113d60fb84f48dd71bac3778558ad2b12545cc56938ada1c3417e95c2ad2315ac95d568f81aa11a2b46c7d30e3d5a2e0319674ad130a4c4425687853e2212b42c49d18a15a0e42988ba90e700cc4394273813209cab40c2f9011159fe3b48624acfb018c046567b80825882b36d66d0f9147be1fc882723dd58161809604acf3128465756698a221434b34567798a212846105675807e0232a5dd4bb23c159ce316850d0a1e123261ac50d0a1e18b4b358c35091959ae286850b2cd559c6b31966f90aa1f4c43f566d8c5a1434287884b09194b46286850f0c5a4b441f5566b8e1213fa968d2d109191086288850d0b8210821fcc5110a1e0fe2b34c09b084546e68dc9662accf073cb318c350a0159960e78500acc714342878107091d598621191c310d1069e4139414814347040508275034e1dda31cc639057d597e2e08426a7571f4c38344b78b0e014440d84b70faa4eaa9bcd53126f212f22eec70b0aca1772a60d2f50a8e4c5a080c10302020414a60565d807e018404554a7877e1a643a4459b815e529a036c06d0b35595e2d885af0ab1423e34b86d2a06b595c18082eb1f713a36847909508263a82421ce8d206a210ab2dc1990326354ab2cc91900f2254a2cdc59b08113a367498e8b081e3a32b2bcf9305da4062b2ac54d0a9216e2a0dd34f05a128862b6941a8c8f2e1c1fa8bae8c870fd4510463d8c8e190c3a4463b8c7a18ec3a45653827a052406b52d5819a4b5297ec75d25f9594634a86930ab1593e1e481e710221ee49d4564d8eda0dc458952f7842e4bdab25c3730b7554ce1b69318a3ab528c8ea949ea5ef4bdc07652e782b254ca917d2e7245d)) (q (ReplayFast.packedGroup 6 0x35e41748cf4ae5304146ad5727962a2c5ab92cad70ca62b52b91c55f0ac633d2b73d5011ab55506337928a94270d141a3836505a9215e3a893308d231a44aa0467586c6215cab483430e565b9a332c6750cca15624fcc9f914255c8631785650e16170c32e88b523821fc46c9571f81b2037409d571d85f205e40db571b8ad61c24a8c83eaae3315c436484b896172c2c5864b1593c613ec58a53a5a74a0d1ab8bc3011f6d508e3cb943e9a631c1c01687c90fa21f2c3ea87930ef6522c1918d308c271d6c3094d318b5a508c03f406b80d634c2962c1bd0de64b12b8ac21d2e274a1c0ea571184aa4a042c8960cae1f0374012570d84fe503c2ac52ab84324aaab1cc7f709721b8c65fc7630e3102262b682f7197e02225b2c2a1290d2c8e08384928aa7154c2c8858f00de0092572cb6115ca2c8c6078b64ab631cf439786d2a5bb084403c92dd2b6120be417959ea39316442db45938b2658e2330d1c929910f661ec86608cc70f6433146eb87b21baa0ddc3d9037504361ec810c835b0f640d6560f87b2583ab28c3d92ca1594e1ec9652a6470f64991416187b20582ac3c3d92b0d06161ec818482730f6409c4bd187b22f425dbc3d9176d4fa61ec93e8a7ab0f649ea413b87b204ea580c3d916014e0e1ec9382a3470f648d1529587b24a52926c3d924991b8e1ec86e2a34b0f648d2402587b200922acc3d90ab14fbe2d293eeae171c24298570994ee1c243cd879f1116229432e97078a7e2362b82ce411a361952a72c4fd29c95b160fc96c4ae07085c1e456c98bda5b224edc3c313b535663aa8d5890b3086c42c57018ac60aba6bfc5711afd5ab601d96ac95f30d9c57c488d8ebe22328dac36923695bfe2b1853c920f086c4834d0b822e342a06bc3d90fee035aaf7c0312bdd52a61a794a8a7130edc9c454b386b652cab7ec0d508cd48c63b29230adf7050c0ee56f9836621129b3c22126cd5bde3b18624adeb031497b56a7842e56baa17c1fd05350c760a3831c847f090411f9298a7c317f414d53d78eb24bda42bc7350e5a5a9c1c9445787ea210442b84570e4a50ba40cc81927c102ee3ab80ba9f7b1a2c0ab87b90ff6230c0bf8fbd0d6e04949eb42bd84b214e415e5491882215ac01783252b3e52443ed46c5897e253a35fc6bf0d8a1d22b79cb8b141613ec5c154e3929e2766a7193188bf317e44ec56f18d2a167292bc039020e495c1f456ef8082022ab76c3a51431595e1ec86ed0de2595ab75c20f041a082c49852ef8eba4bbab74c56b07d1438e20990e29e8f3d3c2078f469d7f3afc2078ec8a1eb104420a90f4adcf07b4919422b8eda08ac91955ad8ec256b284ec41521395b963b68b12903346a440c56e38d320d1291dc02f24751b5e36c86d70f8d5b862d28a3c8a3f1d5c28f56df842656ba770ced51dc2103c77d56dd8c9e1c6ab6dc4ad03b94d563b19354adb312b438d56d785860c5aaafc5ed2b6523ce2f8955e87bb1dc458943d987b20f7422588f2adab0e3c1c881eb0e5648ca432c1b110c921de09281dc8e231c4443b56d388fa121cb68c0d508d55b3e3a992f6ad9b0fd499056cb84da0a12b64c75d0c255b1e17e93269b5f00cc6d756c583f61d22b61c69906815b063ea959ead7f470c40d92baad7b06c41c756bb820e475a99fc2330066026c99f53d9846615a42e093d904995ae62b794faad6f0b4c191825893f31e5c8e1927893b7276c4fc51e3a3c613b20d2c75103495ad6016856905624652665c2c306820cfc39a8ccaad5b15bc8ca56ab8ace177c8f883e6a47748ec03f559f8b12567ab54c21901d509a619c82688c23086430856a783d648cab50c221079d590e2f59332ac570b0c18c561d843203b4afcd1a710f65922390c3f50e424c7aae5d117082a3b1a954c5f708c5449620991248e3b037c38e4af9858618ca3ffc69906824aa4aad4727842a1c9c3ff8fbc93b70e9c4ed49f993b627e457c559ba21a0bbc82a556d86ce5522aabd55705fa35eaaabd5571f460b9c7c7555785ca0bfc810554da9c60d12aa2c4612ad954ce1d389c4aa53271c1d38ab8aa130b0c1c054e38b2e1a8c692548f8ec25872a46c0ad087d1026220840889cf139c258547f947e4c8454750358bee57e23fad0350fe951661ab834d14d14fde1ad8a52a0772a64543839b15b92d2619d9528966f0c4c1c04a358cea15f24fbcb37146a27dc1d38b48946b0e6451a50398a924fda336d5cb2b9a40ec2ae90388cc319843368558a8832b641ad8a608d2f1a5c351837ca86b1d9ca475391a4ce00d49c8537f807e021a981c035056715842c382b2a5e3247c1a9891aa5b72a541a98a729b270e146c98274881b17dc206522f8eb648ba95fc2192a99496695f8130a4931a8caa24685882a1a142e647f58fea40f28e2d48d287546d6113962ca36315d49244e4b85060a6a722c01b002a022a713c4591ca9384e23f82a708f937de22c806c9b8f153c2a585b29b8318842dd4409a36a11641f88013002a51c42044daf8c5a28826d1c4a921b536663d981309af70bec1718fc69adb1a64a9945578586155a6acc6892c5533de2f191b104bd27be3b691c493b7276c4fc959b13dd32fe65f88bc9427026c5094779870a1de234dc5170d35078e9a782d6836f18b40838cf681df06dc24c84ee81d303a40f180ee9a671d5440888131186) (q (ReplayFast.packedGroup 6 0x31e6561802100ea5abc2798c791b4e373c2088bfe98f3008403a84f32d5e046425683d7158608cca878b5d1a1232346d08bfb1a76014401b81070ade54ac40d87770132310a5aec02100ea13cc08c8ac30d9237046d6841118052b0e25481189577145c28a851915760fd45614021823212a463c8b5d0ac6046401085130a2e127c36584d502e2066468793ed1812495c0e78bd69a1f144c28b81190d9613540cc8171093e31e45ae8037004236cc5fb810700a201fc3c887b1025e335e0e78c3e98f32d742b181190a26145c24f86cb09aa05c40cc930b18f236cc662c10705f6504a63cc5630042013428b8519081e54ac69e841510360b645fd8bed0faa101c320804b003a5ada5aec59f175a0462516c4511709288638791cf11f628b24e6c4f71399214e31f94528ffb144c28a96f30ffa13e427b8a0e8f7b00cc51046478da2343a279c19907bf144c28b86d109a904661ef864702325abc6f541198c8e13cc1ef81190f7a5abc2558c8c8fb3597c00693468f7b5abc6d041198c8e0f7c08c87092d5e379208cc1190ada54ac410888b07c2191c1ef87bd0fb21f0425847d98a2e1464a8096991abd1ef62b682eb2b8d191e08c84f307be0f4c32387bd0fb215b43e08c8718ea12c4a95858909125404429862f18f928b66d3950f1a6d214e2b68233103620843e2888b0cba0bac62985c10b86358ca878d2c8fb30f7c2798cb90f83144c28b87c08f7b1ef41ef84f30a26145c3848cb10f831b4471646478c8e12ac658464787a608cc39887390e26145c28a85190ad212ac24e8cb918ea327c38485890c5a1f043238bb28f83327c26c8c932a1e31e42e19206823313cc222834919ea32f46778c6f0aca046411a8a2d0f82335c42983d50f8a22d432a86a50a26145c5ae84d48f8333d46778709023215943e094ff19a51f0651682350fb113ce22284f319ea32f46778565046a1c245168cc10f82335ca7f8cd30fb30f4c3ec47c199ea330411a8cef10a61f02660c62d0c5e331466f48538a2e14642bf8589080a334a3e0c3d5145a33d42b287c10f8a214c45a86811306337ca8087e8945b17042e18cd72a1e3302279c4f30ad215b472d44f3824a0f7c22284f3145a5404b958d61093a372a516c0370a26145c71c86d109aa041c0b891950fa21ecc09781cf18d513ce1ef85130a2e13cc36884d502e222e2279c037024a11145168301006e0f7c27987091a9a260c32f853f0d4a16ec3038da98bb650444524d638a2e14546b194d91be135361808037283113ce24e8e3287bf111427983de98a7145c28a8d7529b238ca516c4b12a025cac69e824d1b9637146ad87cf0e1218bc3c14a2585fa091c3e787cd1116227c457c65d0a7e482a08cc6270c5a046466f44f380ea5c8c0f981fb115e13cc6148059039e04940eb8cf502fe1ce4398851519b6127422097310e2633bc3848a2c89e713cc6358059093a38e42d1c1070b4513ce1a48a2526de0c0401b94dd049a504c3e7817111161274289851709e6314a512c075009a144c28b81f303f6142402c81cf0066049418081d707b60934005810502061f243e887cf0faa1ecc3ce888b1b52096409895ef0772030c108938902022894a75865e915f01d4b9188af1a9a372c61f8059039e049418084b107b65404b944d4d915e01d4b9194fa915f33d46678c2900b2049445784b1198b5404662491585da58f2488c915122213dc48945cb8e721cc46a644458e720804398873f088a172c1888b9b0d960d1c6a6c71924c12f062d289d29737507c1bc4b458a2e1454a6c830324c612c22e5c1f303f6172c91e81d90b7a1ce4398871703a2275450ac70d0f7923d62b0803923f5172e36885ca8fb3162490345cb8e7e08043ec8303068e1ce40fd839303e646c40ec94f106220b642ba84450a2614541bf81712d5e16ec2dc86070afe285420d950f0b9623d438494f3168a31f41c28c7891eb1ce40fd83930a2614546ba8bc11a99172e39c81fb0726144c28a8d790f7a172c47a4a1583e607ec0ec8b9b142a396c3de81d10a6204c4ac8c7b5114953ceb8588a328bb1ecc9ccc1d102612e6e65c8c7d191a32c4649870d047218bc1e985652b212d5e8f2803928b911162898517088a2d5c3ecc57502fe145428c926304a6005436896552769111639c82010a2e1cfc28a923d088a0d8c1b5834724c653643ec9261096111161ef85130a2e11145abc37106de135250ac70d2731111691e9263142a12c428b8515088a066497a96010a96126a222c2a500ea01342898519088a0a8c0b8848506fa36b460186a50d09111603a85130a320a9415184851b5a300c22293ec942b498c0bf87390a2a14642bc86cb04a61f6400a9039276926be20a93ec896f12dc2e6488da9b236323efc037269105fe4d797330a2607cc0fd8515142a53cc0ec812502861f7c10a81592e5a05fc3dc88792a622e6c152888d16ad5cb628a9733142a07cc0fd81d902861f7cb97972d0e620d241ab8b1316ad5cce2898ab2ae5f07cc0fd94f1278e5cbab98ccd709b2337a5aed73118dd25d64ba8b5d13160d6c57e4b5796ae13dc5af4ab1957213dc5585731832633223efc7df13355cbe2898515173b28545d08b9909f6285a50acb9d143213dc50a4b9d89f213f45ce572d8a261454585cb0b16215cae3f48cb918de0bac63e47e98fd2) (ReplayFast.packedGroup 6 0xafc16c81c9001e18fc93a8cc88c7f0f7c20881c9095a003c6cd856b07ce208444584a108f75a4c6c642bf839212b40078d9b0ad612846c683df057e2fc4221c41108860f9a15fc4ad001e366c2b584a11b1a18b4289851703221354352865b1176208cb488c388393003c23d84b12a021ae40e4863f0072190c15f8d9b1aae18bcb8d8d968c870b6497687e8857f18fc01c8201001e1cfca80834325a61e346bc8d29064a0afc8fd856f0c8633d215fc1050a2e145440d88250fe21ed415f81330c4e05c4b00849a8f1b145c28a856b23ca2084445878d01fe126c2a786270a9653123c6d1e5104a1ed401c94528c7f0804007873f2a020d0c9698c81197231f463a856b05c20c9431f952b0c8631ba31fc62f0a2e145440d88210fe2222c469865b01fe1a940ff849a83931ae4100800f08f612c4a8083df03e6066c31f81c9190232e463e856b0c5e0b848fd8821111652823a3c35529090726a80800f0e8e2fc46cd8d57082215ac0e44747aa021d1c17c82df1af11d1ea8085130a2e14543a380ff020a126c5f68d790c4e10440bc856b23ca496441081c1111633ec4a347478f1a1f043f88747183a396c20881792b751f063d6881b026647943c8c17918391e365f68d7902f22d5a3a3c62f271e15ac8f28b5710420d545f146b98402003c39f847b096254041a18d7d190e372c6ad82f9020a18bc35c874717ee05e409987b31176260c6e24747820a003c6be82f907be4b4c683858900b60c9446987f30fae096235ccc870c7e00dc667864386364bb223dc47b0c86321c0188c3e8c8700d401c8c228c7f18fc01c802f17b918fe643802b17ed11ee23d8c870c7e333c0e881f303f60764398800f246635f436383df0402144c28b873f09aa4a148e892ed068a19f4af480cb0e1e371231fc47b190e127c6d98107001e35f436385130a2e0bd426a817109e737ec3d887cf27e111ee23d800f09e618fc17d82ef190118fe66482f118dd13ce36385130a2e135424f817109e620943da87d30b9615bc12645cb99be36ec63744f3a3f60fac2b78cee88f71b1c00785130a2e190c23d91fb07d614cc26a8171250a4744976830b1b2e32c46ba8c451a4511ee41287b51036212c363849f001e05fc28985170a2a1464279830b0b9613540b89285007e16ecb2a847b0116006c21f86b90c7e04ca35ccc9f18fa317c64945cb904a1ed464c86c7093e144c28b863f07fa04ca279c73103e6003c91986c7093e080497684f3033625c42e588531901190e363800f04021cc40f982d925da066c91984f312e2172c64082e51aad13ce3638571001e080439f8343068a1644b1c85b487bf5abc0078d811b420f7c256849f0d8e32346ea8039020e111427988250a131ed4178813289e75abc646803907d63792222c5130a2e0ff60b884d487bf5abc6d0800f1b0237ac2b583df09623234a8091e505f2357c40d8821020a18bc3f8888b16ae4e3c1aa865a87bf15acb5784a11baa0f7c1fe91fb08872084445870d2b850ff6b57803518850f7e00782f31b010716153808e82b7256c1ab8a8a8197145c28c8643144d0326a89843e8043153498b400f804205fc28b85150a32032c007924b033238fca4b96010962126c2aa93b4801f008412a80c900ea0204065815b09561274007841307bd003e026817f183a30242af862d17ae300c2208c17001e2ffa0adc02104aa032403a80810196056c0e2856107fa30742218125039212c4a808bec8887008406580c900ea0954040815b038a0ff460e856107c62084445810f0b7a12845f0969318110ff606480750ac20f8c40e877b009a008406585130a2e0ff4087819309aa1a94a5b43fd824a0f7e39c873103e607ec38981d90ff907261f18821111620943da82ed0c5e219c32e81c10dee1ff20e2c0c900ea008412a808102b6032c28985171b962fdc2af8053038a333c91e85bd168a00ac6ad823905da041431781c90f5a22d4652813283930f4c02685150a32209c3bb87c5115a024c2df841f087e369a0e2c07505fa00b402685130a2e092c9a487d10d4a1e4c90c84d482b7104c2078bf681930084065817f0a2e145428c86d129861f0494b81ff2caa15cc258849b0046032208cc3fd17c2104466740cb84aa1d1c39c87312e223394b0640218a26145c08c80210d96056a010c021088a2f8465e81190a26145c25684a9093e1b2c26a8c6f199e337c0b88039020e032c4d780748197333c1e88cbd17c2014411a817f0a2a1464b578cd308220f9440d87772caa16ec04980c9887e1884221402182320d24119802100ea5abc55d80cb09e612b4254849f07be321c6838da117ee36cc0b88037020e016c1e994850f1a1e4441387d50eee1ec490f8a112b3e03240978dfb038a0724174938889e700842798074896b0a9cb7740cb804201d4279802100ea032c0b883de81972b0c55d8119004201d436483490ade193c256849f0196344c63a9257039e30b2065c56f07c620943da881b104e00ec1e882330a26142428a921f14224fb45de8bdd181231e408384b5038207140e480cb0f42230c35c8a2c95872aec01080752d5e342427983df17f605c49f64abb95860464010807516ba127cb5796b91b66368426c8aba98f32f74a888c0896bb046463c8b5d1a1d34b6b2a843e96bb53fc08c849f16ba3752687c49f1be1)))) (q (q (ReplayFast.packedGroup 6 0x28c427b865e82ff07ec088923d03e6075c2de8031039e032c39f800f0e621b4c03a817f0e721104389849d0b921ac42218a368b9300c40e78e071cb638e42e0810724f204bc3da883e8887044403a855f0d620be438481b71c65032ea8d81110b7a48f400787390e6207cc0fd8d9b1b0230e40eb81cf0e26365c3fe870901950f8e08885bd001e22ec3d9844307c630e4228c00f0a2e14540e78031025e172c083888d1aad110e45d87b3022216f428b851518d6073c018812f0b96041c6bc94d91c710f8e45d87b3022216f417c939887bf02040888075001e332466784a919ea33046148059039e5a0417c8d99117502060e4811100ea158404080390b7a2f841ef951b19a6103c1f192b108850f7e0888bac8103044403a8561039247ec410888b01022f84a8d8cd3081e110cb0684ad07bd110e0078cc9022201d439885130e7e14543698cf50d6233045c28b8909ee4672040c11100ea15848fd88250f6a0f8400787310a26145c0fd873f0a2a48f42de84432c1a020436984b10b96103c26a95011af2355c3588b8525f61142221c1110b7a48f403a856123f620943da83e1001e1cc428985170e7e09542e486d309621354a8092852a36172c6ab8d5f081e110a2e5c00f020a04cc16f82ed1b351726007873f04020d1408885bd00ea15848fd88250f6a074428e45adaa36360225cc579001e1cfc1008345047604443a185130a2e07ec28a85190616190416982d1003a101c2ce855904fe49bc25c84d1128d1476097813101fe041408382d90a3a55f46b4445385da4aba221c81d0ef6206c3ea804d0b5a1ac46bc8deb07fb0c94acf43df801e33240e48be1022201d42b091fb103a1dec41287b510361f5402685ad0d62546c67a8cd3093e567c1a785ca839304440e4810f00ea003c25583df1afa10542e6802f27da20941fe8bd287bf04440e4810f0a260e4c28b84d5028e12ac2de84ad00ea01341ef84430d620bdc3428cce888704440e4810f095612b403a8dcb082a173401793ed104a377c1fec79529090f7e088807514c61ac46e58cf5082a4c9a1c9c111001e1cc439f84ad0da507260f9820100e2003c092819b0222144c0fd873f0a2a0724a4783fc839307cc1008071001e066c9c3411187260444255800f08a607242e48c1683930f7c0078111095212ac1c984530c8607240bf84430f1a1ae44d18c928f1b0f7c31685130222145c0f982010956003c1c9819b09aa1a945ff950f2e0a2fa235cc00f02fe05e46c284411b11190e6cd87911971172665881791b2d114e08884a90e621ce438981f3040212ac00783930336144c0fd851507fb075c4a343df83e6080408884ab001e0e4c0cd849d09525abc39c87310a2e14646ea8c9f1b1a30240bc83df0e2626944d483f513310f7e088849d095238e43848e328727044424e84a907be38e47198709022212741ef84ab03ba327cb578dd509521ce4398871307250f7e0e483df07fa110e08884a90e621ce438984ab2d5e003c28b85150a3213645d78b8717660fd46c08deb191a0be431686812d06260a1fec11109521cc439c8713039212ac0bf96af07fa077422087fd1892324c6e781cf01950ff60bf811107da145428c844907fa0a9c12485bb0a9a1344a4b843e87fb145428c808f2dde134400d8d2c87bf072408884ab19625abc6f284a90e621ce438981dd07271ff40e880ca839304442548a148233470c42585c88223072425681191b961c340e483df032200f41c9800f023212846d98d7d095a372c9768ccf05ee18b4289851709aa1a942b6865b116a1fc40888787038222dc44f88bb10de141426c8da72a1e34dc47d8dc48727144c0e483df0322145c26a86a5095a04646e584a11b6618b416c8393199e15b432d88b7113e28846e241119afa080439f83431ab64b4c229811087bf072425681191b9612846d98bf707be0b641c98ccf0e1a190a1c9c1c9029a12b408c8dcb001e35f439c82010e62144c0f981fb0e7e14543c68309068a341c6ad92330e2e0e4c192870d13ea2cb427c89ec87bf0f7c0e484ad0232372c0078d7d040207cc39f844305ee0b846678d5b0f1a536c1a283fc888704645fb81c9095a372c2508db30886190c93a8cce8c8700b4b4f444382320724256870d1b950f7e08c8bf7039212b46e584a11b66003c6be85130a2a050c0a383df199e00b417b969f07cb2c5427e84f713c10f7e0e4814724e904660e48119032205fc15fc643011d0466b5c82bf039212b41ef800f040207cc39f811919ea30743c68411005e0d1469483e527da206c0b887d52b3e0c946bc830929b60ff6936939e82331ae4b5c81c907be144c28b856b088609543c68cc117c2046401783e724462094352879507fa52123c6c591001e080439f857524ea0c241a19273054216da221c56b0d72072425083df0f1a2f942218d128f1b15ac35c96b9057e0f7c3c68cc117c2104401783e727da488c40d83552d811e3635c82bf039212841ef85750e1a4db42b583090f1a30245f695c3064a22d43f881108f1b15ac20883e729222084ae28d688d735ae40e482d90d721e3493a8be08f1b15ac16c96b903920f7c289851900a6104413780e324ea5a8c66d46b985b25ae40e484ad24ea33d2321c0f9089918fe0309276857f0724256800f1b360afc16c863f17e24bb417e8cc88c7f) (q (ReplayFast.packedGroup 6 0x4ae2325c64b0f592f962a6828097c70bd417c905497c35b8c1a2858d0b652f76387870d22f52f5e36485b907020dfc2c695dc97a7443c0e78f4a979b073c2b494d48f37201c3cd4bbda4225c2a247d1c31096597c006848e97674faca4347b780661edc01994a295db18b45764baf8b82479a5d6c1d313a92e16a418d490f2d2d76a4393eb2a192d2608381cd006252f405b4b2d870e0a1250ac51305a51bce98c8d6d0b1a16e225ac6f3054e12d2429c4ab063512d637980f7096a214c23d85730b6e153450a801b2246517c5964abb89d62bca429c1f90ae62d1455d87350b1a17944294b458c32558255dc1f915761cac30f85e50b752aee0fc84b5142a006c89183fd15761124579c5d3087d2aee0fc83fd09d61122379c08f03321bca51bc70f0a6127a615283788de728dc25a8573144e16e4b2a89e90c3e285400d91231576146457986f3165b10fc2244b2989520c8258ac5c319ed2bce25a8a2703fe018402085730b7216348e9801d05ae28dc50a808f0952466c38d8a651587051c18d4abb896a018402085730b7216348e9857f03fe181c50a801d00960ef40088e191b0e0b5c2988d6511360c943ea8258946f285451b8e191c1e1c242548e1c946f27a430f8573144e16e428c84b5008259540478a150036448c0ca85ad089213ac21f4a31864201aa516d1070e1e442a515d0530e1e413a513c4d1011d27a64f4808e8e43296c52c8a4f14aa297c3908918942b448c96b80f90c422854242438d871a0a02510c6e7037d285623b84d30b75220e1de965707f91f6608381cf006204643d6813484e3026c13845458aca17041ea84d90c5a220c2a2883910a21f624a3ca3914b229944a38a5e94133c7481681cf1f2127b615385ba896b010404684b513d313442dd49e18882561a4d7c4fd09ee28224d6c1b9134706d401249958ae65a5c89180410dde1104238846b01ba022a4b8c35106ba2ca24a3d3a32409048e0b3812291a707bc99248d1877e059410246efad1e589227ac4330dde13d42354675858619d2446c49527d5214e2b985b88e471d3439186fd0d691ff62b7952a8fe72c043f4c0d7053501a6034806504091f06151837e8f2300c40e791e08f1b157c8d6474981ee08123a1c56b25851cfe176938e8e7300f408a47318156081235fc6992805091e2b4824680d72654527941714c5003e007806a8b27003c2c946b9801e1afa321c00f2835045600781148c7b003c5a445e5801e17920f1c00f03c518ee0078c5a8b97003c68145c9801e18f22dec00f0c7516d6007963a8b5b003c971451d801e529a28cc00f2295145e007925a8a2b003c90a4513801e4d3a26fc00f277d12e6007938288f7003c92f4453801e2342228c00f25011116007924c8887003c91443fd801e1d22102c00f04090f9601980311f210f8e1ae94e887bf01849894393a86e32aa138d2a7006650da100c54f0a9616da0fdc7cb0ef618a20f9c293050907262b5845282ff00346ed4111a6260a842da410f854a16ea065c02d17990206016805100fd01d638591de809b0134129405980264e5a026c01304cd003e138800f0726111402c400f80b205c428981110e7e003c398804d0da64ce2026c0590222043c026817900ea12a424f8081069a0d54065817f2a3607246678db30ac6041c66b83da8393044403a856111ea34f440e94af19a505fe088807517ee137c5f040cb80b2013404083550222583419284a9001e1cfc1008255068a01d408781790a2e14640658bf717da23d4185864105a6207400e877b280a101c5fd40cb80b205c4289851709aa15e401f867704a50206007873f04020444b068255068a013408780590e6207cc0fd923303b202041ab89e8810307cc0fd81d9001e1cfc10081112c1a09541a2805902e2144c28b851509aa19dc33783e515e5013602c81710a26145c088810f00ea003c0408d7d11ea20743bd84d50d4a003c0408d7d022201d402694b717e250142d6408180b205c4088800f0e62144c28b873f02fd016606584a9001e0724040811100ea01642b1803727ea35f202cc1c9001e044402c8c38839304440658bad022201d404085630a7a0bd4a2e87d08197044403a80810ac6032c0e483df024a0bd498584b11a7a5b9a1efc1c90102044408782ef022201d404081c901961cfc00787310da6158c28985151a7a372c3588a63028e05344a689ad09f226ca0e4c0cb022201d40408563001e35f46cd803b2a5620943e981c928ce355a0e4c11100ea158c0078d7d2a5620844458d9b0a2e1454a6c847a81970204088800f0956043c0658d9b187211443d887cf10fd032e08884ab021e01d4040856305ea5bfc98594130fa21f3c08387b3111604c40e78c6b0d62110c32f40818392044400782010e62144c28b81f30e7e02041ef923d01962fdc0cd817f89523192065c11101965834007808107be48f42de817f039e07ec0f981d7095235f439f820104aa0d14018851d0f5a1f54a8d84b91b420ff46ad417f819612a40408c3e819704441ef85bd247a020403a800f0e621cfc36980cb1afa12c46e595010d620be418d8a62819705fc06583e318d604442de80750abe1ac417c96810cbe18b431784438e12314a0bfc0cb07c6044439f800f0e621b4c2de923d00ea144c0f981fb0a2a073c0eb817f1c42157c35882f91456) (ReplayFast.packedGroup 6 0x4c5a9b7c70f03a6590285ec54d0a9216da6ddc0351b753ce679c827121794d3e01980371e1d31e6abf859d18f14d260d88b2097ff31f4b78968f17fd4cfe385935ea67322eca155323a646521a997c59b2d36521a992c1cd17d14c8eb4d950ca617521c22352e394760d444a852d3ab6218043324a6f92be29bc1a88a8ea5870e6c54152b992ae0e6c4b552af8ac65352956c1f103a92f065e089d0a5232a0c4e783a115ad4a165e88468a50359d426a86a32901497e2d28a98a4b72c94228525985f60b8c7e152578ea65bd21dac51b0769220e3b4888294270594509524d85ce5c82086c7f7021948f63aa93ee982700d460945a180861682847c6ed211d2ee63aa8bb889eb17ec27a4995932a12d2915c3072e31359e3248d6688a309542285229805e5a9290fc3d5267d48662e196aa814308dc0504101876e040231ec3bf0c79485694893d48fbf161c3ef51e785f60bf47ec45d98fee17625f1cbe327e533ee54689c70746295a58bcab719f62ae257fd48116c5278e58b8aff074a0e9c4f151ad95220fd4547461d8c2e1874b624b6dab161d445b64d239a4608f419f4d099a1216e28ceca57151a0d6455b519b86ba270a8a8c4370872153400d826696d32a5456a835d12c9056e0ad8a5495ff2bfc1d489fe962f28cc5b483a3162d452e3ab8b6c892f135424b9374a21f4a4499140898c5a022284ec11d0409423e165839099a7334c55c4c1d983a094a7f4caab074e2a2a7f0c7690da53f6e3b496510d3d2d5652b83a515712c7eac18b1e95132a245aa4cc994f6299c1a98a86976b33244b54a89976a0e9c1cc8a8896ab2754b0589c296a70b241c74b4b94be2b5c1d489ce8bb34a542ec498b842a262a595c7f72c1e1b2490947ef819a1fba590c0ab05012c7e59989fd07422d7a4edd58313b52b8e5488a8f14d2303c51f49db963e2b8c5aa8b4b181e2d4a4d4c9dd15f60e9c58249a593b62ed24ccc15702b22caa4c2c9a5133226a44b78c0f13091c463a887110a4525b64c4896d0ea24cbca9a8b209ec752a44084f55ab9643a234dc69b07f93ca642182fb19313c1e34f82d69dc701a41334ea38e163bda746c4d51cf712849ba4e678e1643e23f7c6dd0fdd052634c949a827b04f40a480249cbb0e2c2e54e5b8d8e0c8271cc8d1015a4fa24d6c3bd135938ce442954c9c5b13543519550872700cc1c94e218be617d433295b09c0f09541328451802211426f8ce551be137ee924888526e937c644293e5080937ae1ea93d8970f1cac39b8624935f5bcc4d78a0f09f22e1a6f2caab154a13f44e249ad811a26b460b4ddf83ea02c48d24a0596962de41d38a049acf0e2c08e82d696cf12b46b34b63877e46940128205023a0d1a593c31f256e0b5a573c9c515560ea452a498996a22d8c5938b67181e2b9a4b6c96d1311375698493c09b9f2f0c1254dcb92ca2a541a88a72985311ec6144ccf8586333a6e2c03b1e3936ee01c8f069b670104b3e4dad86a62a3a6d3d529151936861de820482470b1409143d98fee0f6438a48cd805a23326cdc9d3137e0d4c4e14d998e5a52e26cbc3452a120d1a6c6d149226a103c8bb4d8988920fc26c2c0ab182e525a6c0c02b2e3935f61df8559191a144caad4d79961a0fdc57e40bba456232405d4d75951653a45524d698cee30e26b1ca5515160d2c5354d5f94b6293c51c8c0f14b1356e61c908f0b69355e1c08c749a9b1a8c0b68345060649226a0c06d080a39549f24d3d92a625641ac89689a771014203854728ed34de53c8a9b06a62b72696c95d15662adc1f18a8c985b2ddc3298b7896eb16f4289831e92ff2d2ca748b7492e351cc4b8897f131525c64b8946c97c730b45f182f71ff934a61aa891a9a4732341a14d13991a4c6a687cc8d068d17262de85c88bb317642ac4d09a52e4f925dcc7570e9a2ee2514c56b0ade55cc83443b5876a13f427b8a288d3f0ef41fe84430d3d263e39a8d08931b43b4765841121ed25f660b922692db25f44c7896d181e2632684c5d91919341ea2484b09a0716742ac4cfb8ca6295a35fc76d0d7d33de034826299eb40cc80b82ed1f2132f665e8e67082a3d8a677c00f080d337e5458cdbaa662aaa66bc69906ce56b2669c9c7074229fa667c365263533261a88a789983083c1058926997b3d547ad84131cc91a7e37685588d371a6c34f8558997313f44ef4cb1842a240a2e4c5c9096132ae1ec95b0994b45ec3589176993f3c5c72e84151e1d25c64b88355163d326664c8fe11d0210447f44c99993210542078e7a993339e42098fda99273b0c884841321e13236350869d0ab1321e2e983fc82fb05f4a284c81837a08123facf611eae103c7ba44558fea115420a8d4098fb1b0c36783fc98f31fdc371867098eb545426a4c6fa55a04d2635d537214531968a8942d1db2103c7714c5f9d1a317c84e8ea298bf103c2088ea698b71da43328c53aca21b4a0c6c187031a0812624d53f1e913116aeb8f4e988719c439a95ac84d316641344c3f85e6298a338c6712c8d30e639a872b0da530b65f18f98985305bc1024c238b0a519260ec0171429305e0c481950409302602e953a9807300c795855d1e51300e2b185691f1125ce4b9948297ff1bac5794bfb8be221725fbc1cf17e32fa43e844ed8dd613b25f6c1d10e1e27924a3c94713792fa601887b30f3a))) (q (ReplayFast.packedGroup 6 0x20665458a5506b22aa2233cab3151a248c521895d00f22062205c40b2d32019c215846686970d2ca0e4d6b92462acc55b9595155d3206a22919498f3175437a459780da165a604c94f19952ffe20a93f88d27089c3b892328bb31cd434985d8974b2aa4535834f869e29525a8d2f112552d062348b3f81ba4c4a59ecc8d0689165ea8a84051caa165c1a24b1b8c06037c14d4069803606fc0344341991a0d02582d55b24e52bfe2b08567223927de01780391ced07267ea90eb223e072485b49db83ee0a6a32fc11b05ad196632f85330cb10d2ea2c834a9333059cb714989a62600744cf498589f624ea338c67114a925e6238968e92db17b499948c7a8062aa239ccec70e123b2a361c58f0b6d19c64ad834d14d519ae08d82d489c74fac0ef969a88c72f4423142bf84d20afc1df837706fe1cec338841d06925a2c27186c3099a023c07c96b30cd51b0e15f83bf06fe1334134968b057e080c3a283bf06fe023c07c846906ee1cec33881f1163607e40ea8349098a0ef41df83c100e227d4a42844d28be26bca74896c8cff56945af464d872e0e945a042bf811e0afc134838106060dfc07c96752502520439696028bcf56244d1838e857f09a4b45808f053e03e407882a70506107401f823b069201c436886cf0d860afc2bd92632496127463c830306ce525cb3a94471b12231c97f91ff17fe25242f387370722193494289f713ea5184a42870f130a26649728988857f1b0c134808f053e03e407b80f1054e0a0c01f823b057e0ddc97a94c1292e5804b3a91a515fe11eca248b05299e453c4bc8c0888cb11945a883a913f50afe36186d104d25a2c047829f01f210741a4836704a2500463c82bf099a19ae4bf8d8d1b6a17fe3858ab884d309a41df837706fe1cec2ff808f0ce209a41df837f06920a9c1de8a8d167e4bf42668b3c8bff09a41de83c1011e03e41429489088e0104a4b94191b1109a696b8268856f17841424269811e03dc078829f04d20dfc1c08739060e19fc15b8db30082511c70a8285174a112215bc26907021ce433e867f0cd60c1c1bf808f054e16eca4b801f23fe0a1422689db15124924962827f087a156464685ff27ca16740fa82b693b7023c15385bb0cda0a141c0867d0cfe19ac18382d906fe0a7c07880e32c02525c00f8e15110a4c5c0138cf9250a1534991828127e20e0c96289db093628146df8d611e7235ac89c473984d20e041bf808f01ee03c4a4b801f0e7200f41828e3f15fe4924396960309a91ce613483810e720c7a5bad13b1ac2417a39cc26907020dfca9c808f053e525c39c8285290e0a042a48449288d1ce6134837f07020cd404780f72a720b6415385bb053e525c14294872af20a0422385bf0baa4fc41fe873923fe4dec8b889db0e1e2c9e5a08b5f073228624edd1411ac2419239cc77522ee3dd482886f72609164e9e88ad489cf0e6c53e42698d9609a2232c3a50746283a134c08f053e03dc0789601292e007c23283770d3209a401e87391c7e469426f8aff05aa360c1424269811e0a7ca4b86cf13b6023c23283770d320a7c07b80f12c02525c00f82690082492c0128aff08f62cb4aff8b0484d31b3c047846506ee1a6414f80f701e25804a4b834904d2139c2c982852af20a042ea8c7c8b271334226969b1ae22c2a273c3330b263204273426986ee023c14f9601292e4f64a0884e7290209a41a381f52781276e14287150baa4efa2c9c333040a2cb40df44e7abfe172a232c3670d9e131423284ab029a58542268da688cb023c07b80f12c0230a414f9497164e2dd40df84e7253e1192273c08f00c636cc2ff840b09ce164a232c08f16ea5804a4b8e5d053e03c4232804107e21524590828488cb276c23295f109613976047829f0892521c1424b75965a0c7a593d3d92bfe2dd45934b058d9e397463e4ae5a7fa565c582496d92da2b92a42c3f712d92e963fb9323015e5a3c39e8afe967f2cfc5ad839b174951de5469473a9d22acaa38c2fd2b312cf659e839b1741340e580829b04f632346814185830a1892585cb0b1af11f7e3ef8ffaa8db15b48c65467a26e0bac85f41ad835a076aa30c9f7266627d24ebc5ed0bd6275a206c40d0c495176a2e8afd13be0e9c588545da8ba2d7c1d489fca8bb0e8cb764f0f9fbe3d640e88f0e9fbf074c0e68fdea8a72d94142499986921b0c1b3818318f22662a24c699068e0d9cad492f4a85b0bec8f4541fa77a0b5a4c7c73d131d4af62a392bca5831554590509d80724b02134c269262e57dc59283fc8237046c84e541b8bea1672a0cc54905010d2e4aa834b12b1505e3a087330da550460d993c09c17382c225540394aa0d6c4ad42e99faa40bc17490b6a7ef294ca748a5ea7eb1b9c579caf30895368630a91f2823b047408d8da105a14fce531963714a94fc654e8ab50b4a2ada643c5cf190d382e5798e0b0a3906060948180a7df173c2e98c7c92e7170c4b953eda26e4fe482a53d9843e4ada80ec2e705fa40729eacdb3132917fea698d250bfe5bf269ecd3d27aa0d74aae53d5a7ee2a629dfc6e905014ed628e8376a69f00ec9a753b390fe5184a34525fa4be2a5a9d1c45928e24eca9ccc1ef08d54e5e7b981cd1fed2ed65da8a9aa71f0ef45444387870e360c16b53898d32485253fca7f151a0e6c55c5387aa1a2234a4353838d42) (q (ReplayFast.packedGroup 6 0xaa23f4c7e90551327e0e881d3193d4396ab192e69d2f4f3c56d4cf795ae4b0c54a41b3836613ba3f9d4ab19ed0b2616487f299ef099467b8d6708a13a1e74b82e71d0d410e49683a1123940760cc8f549fb707345e04f55a5b20afa134c37106e609a279cc0351e453cbe80e95808d371cd439e87410d35047608e82d2988b51c482a82ff1f3128860a1927c93ef0b0c667873507211cc697285de88ff099422886e904aa0044132826319ee114400d801d14410c9e16d82ef19850ac652889bd0732294a0d5c1ab22a644a420991428373170415840bb8372134405d41b9817606e40a180bb2e2a06e605d84cf0e6206e419380bb054a3cbc37b82a70c0e27dc23f8c4526c24c64aed4c45889e31140a48f9508b214c444d88a32386208ca4f8ec121fe173487249f78e6206e419380bb054a3cbc2378fdb0ec61bdc3038c451f2a3d5429888a3114a1e743e98f390e321c6c9fa81d3248e024c6ed80b913ee3f2279cc71f20853cbe3b195bf1a1a485c0c2859700d50c9e0dc80bb064e0a94af4936126312fee98c806a864f0a9454e95a31ae906e60dc82a51b4d06e605d82a521ea3cbc226846f05423ce4ad182a70fee2a2463a8bfb0506533c193931902ca165c39a839503ee4a1c0dc806f02750c9eaea8d9b1a6e48141d38875147e2a3c5348a93246e0ee406192d5064e06925fdc2a50e622a241538607050a09b49088597199631944218db905de17045fd5211abaa366c69b9205074e21d451f95b5151d3ce639895a3197a4844153846f0b2e3ce2908c7312a793cbe39890f50c0e3cbc7ca8f5503a646a638789d4a1eb0a9466f506f874e2a3a797cc451e5d3f6e9b093192c2e01aa79ccd371b362d44aea8f3923524812219c43319191cc631087309ec71d5c9e68ebf8eae1aca221c21d0885360664693188e6302ec26787309ad70504b8a4d55ae3e234a398c731089a0a942cf919d0176131c1538d6a8e63113415280bb028e5c54b0b8da68b93029c39842478a6248441234467945a3972221c1432e25103608b85ca82cf1ac42af8d8082933d8c87a8ebe8177052426680ba829f19f490941498176052415284c3156e2a344ae8a9d28ea2aba0a4d5a301770a8405d814f0b921a64b6187690da60524b7181672a1607b491981692a2a110c15387f7081a186c28e8389050a15e434f96f102b6165c2378466881b1034686815a8b93110c0a482a50695110e0a4814f0176172434c96c30ed21b4cb7181672a163554221864103da1fdc919906f0af24a547ed96f10b2e18942378b54a0df1a64b6187690da65b8c0b3950b2d861da4142906f0712186c28e4d558be61452655ccc705c635522e4c14f0176172497f45f38fee17cc2fa8caaa5ff052415282a71aea4fdc6ef94e914d2256448f8a9b02ae215a6efca95074a2b5a2e4c66f1bbd05260a780bb0ed205240a780bb293a17226efc7691887550436945c9854a377c53682a51bbe053c05d87f718862ed42e48e210ed2189423792a11ab644fe632870b0e1e44fa94ec07904324a74a284ddf829e02ec15387f71c4217241528c430542377c2338d749bbf053c05d87690c4a11bc6ad92b91bbe35d272ecb5f29d22e826efce671f2931e6a9291210e1a4462585c92d123e0e6c48e499f871231e22ecc6950bb1172633b80ba82d71da43fb88830b9503760b580dc888b01e44ac414f817616c42d787690fee18643608883054211141df851d2dc635f40b3899f0baa321c0fe8ddf049e053a222c2a50c4239741a58d870176397430c87f70d821b1c2d885af0ed20ff4375844526da49c400b85c8888b02ec30c87f70d82220c1528e5d0b6216bc22286210d8e0a841a587690c860ff437582852322521c2238b0aa1c71c2c70e508598321c2c60a4e5da3fe02ec30c87f70d82220c31085af0b621b1c72e82a51423113458f45c9898a17249ce49a985fa43ba06ec0dd2b2519863308a1088cb11944d44c75923e242c1d3892c81770a9463a80ba9e5f3cbc7a74f63a1d6438c75e40bba5fe02ec153860709aa54549b982a505063d8c7ca91ff2c2e31149c38ebd210a43a401493d921de1c245d653d9a48e4984787949321614e1e9e89386891700d424553d1806a4efe2e1848aa70f422c20a8e9ea6e70a946ba52ff81761fdc310965503fe15d42ac858f29ea4bfa981c0a908794bfe2268a9c81770a9405d8c7598ea22fa05dc0bb05420a9483784d51aea0a9c142846708de4e1c22552f180f25bd205dc2a1054a0a9c31080bb089a119a05dc4d52a2a167c1528a8b154a2aa405d8a6aa0df181cadf906ea5cb47c41f44f639a7a4b944938ad512ca2a5452f8a730eb25c0c80f8f62a5cb34f4a748a9912b2294ca598a6896ab2d5454641858fee1d8c0c252e383fa377a797ce631e8a00bc797858725c516f628985bd06354b8e7a794651e894ae656b94e9153541be88490e720de4c0c7a45281a4264a7cb0f524b85ce0bfc7db41df8642077a47fc219041e23fa5fdca6314b228e452f89190eae2fea4e6c4fd139944ee150888494770d4c51d51398cce19e42ac501994de51fc99092e29e735aa49b980c3148915f6128857c9cbb1fdc37192129c7f4ae44ac42b18ad20ac41264e159d9a0c0473b4db3a0320b8481e4d839b060bdc1708e869b073aec16e8e969ae342c481182eb21dd) (ReplayFast.packedGroup 6 0x319237dc54b1689047e37d810d054e047cb25836506de08940c584cf098e0d245ae89e1077a585c58f4b5d853e07dc0fc828513220c7c33e8da68df70434112818b0df60a14225844d291203d410246fba48a047c1b28225053e04340c581f703f20a144c893230895047e15187f717360efc15394c3044a0a7c086818b099e131c1a48285023e27840fb93090df611f45ae811b165a542a5aed32f28ba2b16333867926c22f449fe49e1854e3404677847d1a1a25fa37dc225053e2e6c14283bf09a2133c0fb89e102361bec19a8b2d2582284a4f0c3492771047e0869245023e127c5ae844a823f0efc0868225023e081407a844c823f4914263810d023d23566328cbd26be317a08fc4b10896032608f80c889d3545c6bc40c9815a13a4064410d91aa050c56282250336020c042810c8337050c727819a91ab2784b5988d493c327841f688d525ea02140789617054608ec04189ad1511235656284a909560c8446a42c5858a361246ac4a9158a278426884ab01f22352691d1171faa073c7a748d5854e235415394a080434a4c0108d22a9432f8c9f989bd28b245c292ecfd5205e3d3c92e911ca3cf131ca6949e1844a2b140cd89e1168d066e255819a93c312ac4f096b3044a2b14254962d099e1344151832100d6479c9fb49e189562b1494d94a104760a0c4f054a1958a0894b16829f098e11c425494ab0642357a879d1171d8e104c8794ac5adf62b12833d38f20ca1594833538f8ac6157c2ae9068958b064c5629263054e530c9c7849d09a212a40b88c4527e652829c7cac5099e0d24254822501ea0a8c5cd93f724c62344aab871b165a2692921c5a51a652b169c7836506de066426784c7044a2b1274bce9724be0e9c5e04ac5853e0d249218d75158a53a49cb89c2a71f0d941b781990316133c26383490952089407a829f1aea4e3cb59924515c72b14a748ae2958b291c5628a73181e2af29c7c31f050a1c6c9c78990a11f423c2ac54a1a2f245ac82888b91ff1357e6af8a54a91f1594b844593a9d2164a4f0c3ef13c151b612695b928d9315e0e785069323081408d838691ab15cc4c84499a8960904a6c8225093223549f449918d862652498c90718ad179e4838991042224c2037c38f03ee07d48e582510bce528403748ff93021a444d3467f91fe407c4b2464d8c9a19faa3ec2a5070126464838c571321513e3a88526a6e713a421c52159eee07347fd5095a12e02647ae4cb1a286430c84a924d2281315e10c8cb0942b523c50a494598ae2512877d0ef05d642c25d4c50b0a1e14445d44ddf8e5a4dca130c2612429268e6ef8a5e84fb0e3c13e89a2a85f0ff42ce86eaa32f465c17982ef20c54e2e8d58b8123220ef42894a5194a229941cd8a52a713092c2b1947c9a63158c698400b8f26002c03f49a985de26a2512c70b144946ae9c594aa99571fdca274327864e32aa1c3c0ab070d3ef61b393889773146c5dc4abb8c42530a003c0ad157500160168029005e3c7c038918f1e4612bc79684a51e4a18b4002802723560fc42208f211e4e136424988510006001c79585450a6e20ec2134e5b86aa3ef271cc3731cb52f5e2b88bd6983b50cc60e4d5ba82e356a6c2c2251c7128962b28a24847f08fcb8643d98ec20f62053c0a71b092e06a55815123210b2e1638c8d068a2c04a1742c983a6074478641db85960b220d7c015170104fe0d781da804b052c09f8024a72f51649cb54bd8e5e48caa5cca7306aa259294fc765253d52de358878ca967153c34e955aa95f2c4457e839b15ed52ae8f382ef05e60bc47d151e7a3ce40cc17f8f908d371cb434d54a9a9520bccacd4dafa09e45d47b98daf22d152a6acd82fd2051529e13b8d9081af035c15442cf82360b3a47fd01f11fd02c60d780b0a9470184b7740658fc21c7403254a1a11e179c130855889db13b401880371e4513b67cc80331e2506ee27684ef04c206ea8a9d15306f1527600b9495a8d6153ca4a549199c2073c6365467a8ce40daa47c3bd059d33be6808ceea90b32f40e68c989dbb00b403d4eb1881e3ac2768cedd1dda103c7684df1a49237c2a40c3890819327e64f8f0ea8e33f747fc84151cf951868cc919f00dd51660e881d31e25513eb299418a8932b7456a84fd13a5511600a8252a83b1d5c35b4afb844649b257acad715362b741f1896a93bb2bd457d839913b927061cb89c0a2a7323497f406980d2454a15cc2b9291550660fb81ef03a9500ea67827d087916d61c18a8880cf0efc2028df10b6a3954203854f00ce0e2a9fec46b110a0d1a9fdc333066a0e2cb62820496774fec59d958f141d2cee1d4839d16754f661dd83bd13494f3e14e8a52a79b2e3c1d48a0c898313342dd4065910a098c2ca806508d5100e26a84a1080613029dcd55727ed4cce2f688889777275c999496392d6258c27b896497732ee43a8875b1775181630283fc81b30364b874b3395fa27f41ce8b3293e30e5c4f853a5a2f244dc20a8ef69cf7221473d95d0a73b358467353878236078a9b9c72f0b39410e821890aa5ff4e941bc4a458bda17ac52252e583560bf442152c3add215ac9dc527d85f60bf47f2525b842257b2302c4510c09401e2b6944f04993b9e8ab84151dcd22662c38898871708141c5866a9e1f39fc7878415200e48460e68f82a2a7496c13351299636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4151829f07be007c01f91d314da1334233401f81ee0a7c1ef82a30f820a9c2dd86c7298642f41008021292e580400f84db050a0a044ce84b901ee03c401084cd098a13a4b7191a503ea00f49e094ab00ce35e2274c3bd18522e040d881bd09d112e61de83190642332c1c384b8933b29b4665898b951a25741ab8a568f830a9c2dd86c70e35072e01a81cb26851e3e9a78dba8a43008415182be89b703e401093d50899086e10d8b590426267210dc21b131502460478a5f12320864527807109b628e406180ed0122469c52d887b257e132c53144db811e0a749fb84d100d502460af850b076e086407687a50f46469c42d878910f61a440ce8521289e122426d8a65012229722e8c02d0f1d0b0617682c08a53066415f4497802e0074045438d86de023a19cc05d01c10b1626684cf06fd02ae54b83f715a501be38486591a36473a034c71b058a01a4037847906060d8c14f80f501f602ac6a68ade815711c451482a708f21dd419b80ab0896008471642c580de0d8c034831f05860ccc19a8479054e0a1414f80f501f617441028ae3071902ae19b8339040a001c162406983ba01a2037c0210f8101a6151829f0fee0084153837f0156093c181828301f614a456f9249110a125c38d806f2a9e1dd40344529853e02ac1818283049e00841bf87f725c228a403780dc88fb073460940dd8e362a22055c02106fe11f414f87f7063e5744a9c828500920ccc19a80f501f61744102838d01562d8c29480dc88fb008415396b3063e0a7c14280f501f60a8c1bf953906660cd4a4385d1040a0e34590854d0a920fc4009847d28f22b8e38d877488fb0a9cb68852908f92b7e01084d4945322146f84a118956112a012c7f7004927ee2f6956493e32bbc5838b09181e2b7a460c7251181278e2b983f08c0b3dd4828860522ed27762618d3a81bb0084153847d01ba13524cfc513133e0ff22a0c1cd1eb914d62a085350bc526b62c38258886710cc4c749479ac635d22c9c5931ae9235619f9383263523462b493010e3d03f64ee80fd074627c2335c32514cd063622d80ad031a5b121c6c0ab2d8a17541c64667880e101400996308b27164c92f460584e2455a275cbc1138912662e180a6886b4514782841122a90b465149240858b321c3024225a29e55820fec6c70b750636275843c80435bec010413b86d2046e98c872d2465043631b810d228615948a0410d8aba157c8a240d181a23f8a07ecb3113f5034e8e5908e81a30bfc8a240a78aca178c8f891e4810b3a1c17182fd1d75019e5888cb91619008603387f7004207f406880d3027603c494d408396924442010c067014e0a8c16c82a709a203f42dd80850fee020c4d681890322131c08680e301f20a7c08d8251031a538c0108499058a111c54e93f11fce3dd45a4916a831b0644086818d0cfa28420c6c067021a063208dc0a705b203f40c4819109a2133c3fb810d054e2354b0b844d176e2d72053c0fd010a1fdc04189ad032213442638067021a08940b882a701f20a7c15180a72812530497a85470a96349408d83bf0cd64a4a08dc5bb00d60b44aaa81c9089a4fc2053c2a3053e03e415384d10b7602143fb8083135a0644086822502e20a1446a80a7290e4fa422380ff02362c7a07ec2a301f90636683831a82c3074c88b40fd844a03f426884cf098e019c08682a7128e234414f85bb031a051c57181610cfa10d46cd8c9f2bd110d62dd897f1cba199c7ca870f222d05860b8929b054e11f416c87f706420c6c141824f02c2561c21a94d913c52b8e94d82a70b760894468924516ae39546cd94852bd106360338225053e251c46880fd09a2133c263810d00d62d5c571818d095a1c6c9ec4ae3854e11f422785bb01c64a6c9f88ae31d9243ac7a7911d1c4e00bc8ea90fe96af08944689245119d278e2dd93f12bb62d5a4a3c4d1099e019c0869287028e12b414f89e3233a206403582a70b761c6c922844b0b2e106c0d582f3128d278e15385bb0e36038c3338f4f223a445ca92936f03a6278c97e8a0296af43ac88f91111faa041c5ab4b5d8b762e749f88b74963f46749f882e924b92b8e8ce814912fd2b160a4884305ee06aa033c19900cd23560848cd9192a0bec6b040678326019a0c5c94f05362c6cabb411f8ad65462033c2a700ce592c08f830306220dbc26884cf069204340b880e30506062c65888d5158a499c01a88250f3e520c05b81cd1f612b1679b89e19f1649347a048d5a15a3e24806918d21ba00c4a6648cf95c635d20c5c2a70316199e74b8d7483170a9c14192991aea5704a74925e80cf0a8c08f866700ce0a0c15384d10b7604340718cdf13c20e0c4d2406789a20a9c267877517360efc112829f0316131c4a78cef00ce4c24141845f0c761cd419a83911349199e2688225053e04340c584cf098e047c1a488d50506199c15385bb01c625fc65e8c9913c207344ef839713f9199e5cd83bf19de4c24153847d08b2113c0fb86f7173616ec11d80e327e21c6c333853b158a005c01382d507062c7c5ae8f37119e3db25aed1d516ba159c8964b5d9bae4d7c8504b1fa15a233c8b248d58dee043426884cf098e047c1a492450e36199c29d8013002e009c2038283054e16ec0718d7518be31944f088d507060e142b3855d05aa430a4f0ccbd193200c462f8cbd12e6) (ReplayFast.packedGroup 6 0x16ec401c01f144d0e1e01985430f92470407c834925ae05c40ca8189070e3b947f596212cf63f949fc88032a9a38cc149828723b23ed2401c0330a861f3c40187c92382090c1a487e11f5228c418d808d05ba58dc6ce4a31996a28c4154828723b23ed414a827706420b3a518c29d2a8a28c2772d2d70312065401985430f921f541218ee51fca103c9fc4ee581f232d4a5196ef1f520174a64959f050e0c8c192808d14632644142438781f200cc2a187cb0ef61f3444f87c90faa15a412183490c0e0a941c38feb0b0a56342d48fe50d4a528c7d4959f064628c21c3c2a10c0e4b5c0c4819501f2125c65a96211c665514102920123f23fcc7da8459070e4c8a3a3c2591f465acc7fe8441093a402c8088ff31e3640142e0802913f1096678d8fa904b200b42a187c923863ff42b19011084e2ffc7f2442788123fcc1ffc5c101362d24468842709f6402a12cc58700a200b42a187c90faa09643e88793104e01c47f58d45082648b40fd83ff2a3e1d1c92d4ebb85ba0232756c5872711153e2a787f7191a4f9428a82d49d2f3d240e78fce945f4c4c05d43b5876a28ba4c2c4fd13093a1e0b4833e9cbb1c3c8bd4e35a336274a713c2db05e602326f8ce510e163932323c01104aa0efc1dd878b0956191c05d4dd797e63932195d26306560c0c0464705806a1c126ddc1d11b4700e495181349a8b3a143eb8fea95632ac45594b339d9a0bac75645418ad61972289c5411fc50476289811c964f0b8c9934af78b8648248fc49fd806650dc38f49f3a2163d248868fcf26764412163c2c7296506b639683351429052e3fb8221029606b21cbc9fd164e19f41cb45e98bd24bba4efc1d107ed0e5e5998af713e60e5c4ef4af787320e8c57b49fd9a8a56144fe4d45874e35126bcd2e3131e0d126b1c0610ffb010404547d98b764a5c05d42af8ada00b415744bb80560c04b4f408d811a408425d87d110461f643fe90c6963f2c7c2dd4853889e12023eccf43011a12ec3e884ab1f8e368c0e7955717d112ee04690211e861c7c870409790be07a404b84ba83f7158c383841303f51f5e2b1841300a617422adc4130c5102360468f42869f0fa4677881e811b1f644298ebb25da437c01f926325ea431c2ad803501160234031881d1c6a432a046c77b0fae1f6493190c725da437c01f87492172022c030806320da432c207959f069e5012045c08b00420232561c03f23d5214e14190830052434c8708853218e159c677881f0b9a0fa486f85750c42358a429d2630fb31f64863874910a51f663ec90cb1e862b0c75d802921c2159c20883e71af2207a6c2c5750d851f665618ebb0e9242e46dd906d21a6375c86f84b7218e436c3ec8d849baf0944869883d8b1e20f26ddc7490fc247b44a74d8589563f1a6b1c4110b6e163c8654d4d84de00249144ac395864b5c8694ac38e922b0a3c5c01f0f151f667a182d92d66110486687d9093a435a69dc1cf02611d263a48ebb1a9a358c6c290df24c6431c2088d3a9b0b358c6a687491d7610546c24d639a9a36148708d632362437c2ae87491d7600bc1f3881f05063d0c67790829b0b498c8634d639f8e43847a181cd1b0a431c2b381cb0132358a6c2d2631a9b0c3c6a64d7999de358e14190829a9b3f1c7a190e10e3607740e691a921b534ee8658d078aea163ca634749a1c2341c86f855d0e92431c14190831e8600d468dccef103e499a3a4cd0721be1574931830f05063f1c7a19083006207343a48b30932b59ec4ca4d07803e4c423a4c70f21b503c6078874899df02648d7879919dd224e04c888f112e224c8e0879d19df227ca1d80b9074223ea65cc55d0b564cb48fc497d815a25f2658ccb107520e9c5294cb1937a0e944e14c9f900e0eb2640c039006a3c6a637c48722112dae9258b6b1fb12f5eb0b96a10e3619bc69e4b3789521c6a595ce7d1cd23bdc99d8ef48fd3159c0e546b5a08251ea131d61b04c616ea31dc1f92559154614187e8896b1d6435a42638ec61fdc38d957103ba46649b087190ae2145492386e3050a163c150948708d61d8c3fb871b26c255c438c85152c1e098c0ee8a1d050a4c8c6e0844884c71fdc3b187192c1e1c6c2b8929704c60a9425a855101762cdc7278bd68aa348940ee44b58e3612a43fb87630e321c6c2b8960f252e098c05d819303b9098eb0b84b507be0a943b182a704c62cac1bc83812ae20efc10e8165031e154419c820526c218ea131d57104c530a61539297081b023c05d42638ec61c643b182a1054e1cd439d86e90dca07748cf82852df6103414092270686006c13180ba97a3064496b4bc180f2248a4f8c9f116052ede2b48c8097235b640ee418b83161c725bac57323911af6287850d172117c62f886bc96c71e3c8fd4b5d8b3611b4a864b59abe647ea5abc59726e92d26019945b25952cc6a1f935d11f504769fd811c813b152c2a3809c964300fcb104b1f8042134c2434b07a4865a9a42bc751160e215a588c87b03ce4bca584c62f020a31ba583c1e725d12bbe239921695c705649d44adf84261a241ae8c709453030c2f692dc8f47084403c875906ba593c97b4457818a483c22b87a28f83084403c92de89d313a43ad8ee489d32b4c3aa8ad489b758c413344b9854629b2233c2a3117d019e1dd83bf117d007e15384db0f8216ec36094c30042)) (q (ReplayFast.packedGroup 6 0x1dfa3a4ccb7169a47fc188871b08921e6c18182d913aa342427586a510121d248c58f8716a62fa614190aa9013157c404870b17d24ce486c4d09a312340e3859186969b47fc188871b088227543cd830306220b64386870f0e920a0c5a64cd383a2484265bc2a508ee11bc8ff83110e3632dc6698cd7939e2a541d38ad699a70a848ff83110e360e34187834919a60dcc66b83f72c22512266bd4d1153628fc547875111e6131c5484cd3854e53a44ac89c3123e01e473f4cb7a3fe0c4438d8cde996b07344044cb1898e233a5d7c62f259128ce0188cb0889315d418184492986133423b876f2ace14b416281ed1a1120267c2870b1f0d1126a618607175e47fc188871b0f360c0c16c8349089211044048f79196a3dda404c1cd264a20245198cb71cba45d265bccb50e1a45ca224c621089128ce51994e9075d32d638585650a62228c450932511161974135862f093a3cf2037c56500dd32ce226844b08de5432658c02b007239925ebce4b05512ebe55d844c871b14a4151838c975b07347ab4b8f83a207347c348af8e16159445748bd917a14fc0534b89839a00c4082862f070a493c09a4b53820a00c40e6943d272604d25a6d0af1f1a459c1c293250fca097a578c56b020a18bc947498983ba4e5c4e34931820a427208fc11f2dd1202e38690088f370c3c80e880b1d063c6401483031f8a0c4404b82d905063ecc1c290090e1a074c9a8879b075922de2ba96b090170c44187809705b21c2c4c4880b116e22f62b2865d2562499a45bc30f116d202e187880b116f0c4404b83031e1649341418f08901724c4578904113120c4418780970e16159416c83490cba22ec45e88b70f3a21bc405889f0e163fdc9cb970b016e141c42c83ae95e30c3c18880970e16077438d8fdf13a927e62208ee493130c4418780970e161594181853f0c5e18b47858fbf0bc6228c4119267093a3ee2498c311061e025c385856505b224c431789890b821dfa4c4c311061e025c498924d05063eb2498c30f06063c2c18880970e16077438d8bad1f81240e8e087f10c5e364a46dc063011511ee23d9674884f109c7cc802b1d1d0cbe19787ea852317b414848d1a44a0c82371c6e30e31224e44588da906f12747be400b806e21fca09800b0fa11fbe082862f29ed1eae30d848682eb15a40ba478f8ace48023a3c5612b19062e06f818a8277089c09d438b8e760e2a0d6c73d03591cc61a48bd68dff0f843c741b5836a2d4a2f3c5e70a3624c2056c0ad26e50b2e00f808e8483090416546e78fee340a355c98924e5076e12081da837708f40dd468d8ace1cc2205c58f08151a163b192808c9b472ca01438b8c920e2a2dbc64d295d156e3aa874f171d0836104820b041a240a26eccb1153629941d189d485930b247a681cd1fa513064c595d319ae29b2240c0ed0f56184a213c02d006e39f21ffc3ff0eae1d645a643ff97121d7c5a7434f869e41442b09036869f158c2b7913286575084b544259854a576a0cdc21d0335092601883e9104a1ed405281ca834f00c46ed81cd014b003409740979ffa025c0d3855a812f069c7d182491d0a025c7f290110ace09647da80a51f5209bc80785750b6e3c6c2c78feb08220d3a137c051005e159c2e684150b0e206c159826f24761a143ea860b04225294a4540a584923a1404b8fe504b2069c7d18387201e173440d91c304aa0cac7f580a500d90e1e2ba91c88657025c7f290110ace10441f3881f113e206c41391c10b860f442c29499282a20dc3468f1b1e864764578860b0fde23ea124cf6d1f46069e04b96b91fc905ee20a85611a9902962278459014a3fca04bc17b1ffa40442208ff30b82025c7198e851e3600a4805849d13f240120bdc17b012e15cc1f8801504b212747fe84871c26069c2a6858b0b1e5b4421e93eb282216ec2c58cb50bca1b9c66941a7812e05ec2b98ffd04b20924243417b812e096426040979e363ff404b8e85201e05ec7f9844101f2096424384cd27e105ee04b8e851eda3e8c808871f0f92470c807856307fd05d604d871f175e17045a484fb11a1025e808900f0aba3c6c014807104b232dc65981a71fb20cac7d182330e0e1f243e88827238621bc7fe84271fd63514029841303f6547c91688ad282a05ec0ba86090c16038c07286ab089e120404b84850882402c444851b1fe61bfc26e84fe8657403c78d855d00520a0c7da900b0e1e074c59841a78052069c7d1828306563ed4a1e87e50f3a4d4480541a78aba1c1c3e491c3034e3fac2138ffc834f157420981a684b31d1c7da9011070e3a1412c8fe50c0e486420a8fe28e8f09647f283871d0a3f1c807841505064fe47d1455b85063e8a12ccfe30ab63ed41418fa3070e3a14303825903f65a247f5455b9e3640447fe8621201e15741c38e850c0e00a43a388932276156c7f5504188825aca1c3c2a7011e3db47d18e33201e40447fe81991fb20e1c78d5021854a14a27f1d00f1f8f18847fe4fb18042535a0d3c34900a600b42e89195236e48b40fd82110f921d54a5681a69f2b0184045434f99020d3a7b6cf1b1eda38cc8078ffd25ae13440ee900b03a613aa7b6c6071c66403c808855d05060a9438d8f1b03ba3ed48fc889b238216d4a1d4f439902170c3984ee58af6511a719ca311ff9265600f89949b3b5a3441f4a318c42) (q (ReplayFast.packedGroup 6 0x331c1df83c1077610341a580210552188466c440d8bfe0de400882550c56103410086c729691036153840c8c5717fc1e083bb004238e432382a88bff144c1bc8cc7077a0efc1e083bb00ce00841548621050a4c2caed43798bfe0ef41df83c107760de4368837f00420aa43108285290e111c18781412bf50de61df83bb06f117fe1df83bb0bfd177628983bf0776309403e8c330bba17fe08183798da20de22eec283185e0e1400883bd077e19ac61b454f877614a2289d6b9021113962b7803b232a10d63e8882324cd107e0108d20871b18846904311803e48d2187c3bb0c7657ea181c59116090b06a4180b5012a0a3a0cbc769262904460819262821f040c29d80172a1503460819263032e043c8d881dd022244f48a2871b01a21c344f241118206498c0cb91b103ba0b040879271002615d436481110606431417289bc84730f5c0838bbe832f065c15294c2832f040c3688381032e05c411c8379066650cc9388013002e525418185751a0e0b04087926323624bb42dd8b452caa4dac30f811d0a9e506418791e5104a1ed417f8130861f10d423242398da2040c93880130aea08ec08885bb2caa08e2181c10324e2005c0d682830d92542c9158fb12ae2320c937851503ee2f5a160d1b115763fea11cc2a522a5043e8d88abb2429040e081810d116e08e4160810f061e144a11cc2c1021e043411c85ff062108e60868103116e1d2402983d30582043c3cd802b0606041411c82d9177e0a0c84a43119a0e449a160c10d0c561e6c3a4802b06060c4416c856b071a530c15382c10fde01e438d892c8583043416c879b06061d24015862b071a530c153810505821fe43d9886702660e9c03c82a5123d0b06315810d0aea043c16c879b06061d24015838d082215ac08282c1074204d43d988bb28561a942dc858f157645221c6c56b2651043e086810f0c0e530a08fc3b70d16288a087c62b06060b6408785c312061772087c2d90f360c0c3a4862b0aca1c2c086862f005617fc08f85410fde22d40b887f10e7e0c8c368810f06fd047e14182d90f360c0c31585650efe3cca086c3030c5618bc3cd87490056041411c810306220b642ff810d023e0e340e684e522822e2409a90970f5a209c32e912707a6014c2c29499177e1f14227841f0bc244ba32ed1350f360734315874900560c0c082823902060b645c48baf026a425c19187b128ae1f84897907507aa026c028878089cb0e340e681051b450e36317802b020a3e247ae8415213a0fa4470881b0742139208fc62b0e160c442ff810d06060e343cd830f05b224c432e870b0c5e04147ad811f1b763c3c48a49318c561c2c18885ff021a0c0c31787490f360b64141877f11c2493479948e1882a047a3bfc70b0cb9177644d85dc8c571e6c3a48303020a040c18882d90efe2384b59918d1f1a0734315914491c30c443bf8abb22f518ae086862a8eff040c3cd874900560c0c188830f0e362e3c0ee877f0e1e286241ec575107920262b38b148e93202408196b30f360c0c082838d06220c3c16c88e11cfe1d22470cedb1dfe159c6dd480982065acc181838d0f360c447828ed9101224543868efc90130734737411f8072047a3a4c70b0aca0c0c1c6879b05b2202232ec031039a2c222ffc1032d650c0e188871b06060234081865d0bfe436232ec3030622023438d81030f360c3c38681d103ba2862272c7f1058111262e0809b24164d746ed4103871a0c442728449020639c4188838d1e0a1e6c181808d0062524c1418eaa82071e6c1818311089202342728103005645ec7bc94930506429a224c4e502061e6c18182d90892157c32e893100561d2438588e11612127486747498f3624c4015865d0892157c3a484e502060c0c16c870b161242fa498c74902060e34769865d020612741c6879b060624c475a933b1cc124c61c6924d05063a9232ec65d02060c445ee91728cbb11242af84e502060e343cd830305b20a0c32e802b1612434232eceb91d5218bc584865d234246ea224c4e508920e343cd830305b224c486e8f01020a00ac09a87ad0fe20b041c28283215924c6224838d060624c475b924d05063a9a498c79b005615943a484e508920c0c18882d912622c243848d08926300ac2b290c30e16238424e90d48e93040c181879b0e9213948f288250f6a219c868879b0e92479440f889f1042222c16c88ae8e93112418886370f360f842728103071a0c0c16c808d274a24c2159c41505651396081830f272d040e1c6879b0e92040c2728a33141e07343a4810309ca3d62519c02b1da9283e3a4810309ca44f41818749020613948608f5929260a0c84944e586221e6c08184e5060602345c7918b00721dfe7c3949317d118ae20a909c89cb1e6c081830305b2479440f889f1042222c41287b510361fc457888af21b1040e18884490e9204341c6879b06060c3c16c871b0efe28cc0ee844b08362d348fd8da3104a2084082810702061ed4445886d011a04c45078709130658fc32c85070c5613949bb947a941f437475c870d082a283a5a6ca330e36043416c8b4d196a43143868b08996b1c244ea4b4d811a3d7c8a2949305064262404c915161200ac76c924d05063a823bfc1d10f351d26224879b08821d2466981d10f360c0c18882d9039a2e3c65a8f6b1f0a3cfc2af85c10c5e) (ReplayFast.packedGroup 6 0x16943528413064e00b40088051061e0d241df83bb072e1034b0883d506f626044d882d9119a5c0c408885b263a130c4d343d587aa019a206c5a500ce0eec4c983d58326307c6448c95081208346564397864e019c2558067183e322464a8271081208321c9c6a5077e0eeca26438d8c7233f21bcc327005a0044028830f07820eec1bc824d24361f2c071877b26e234621bcc01100a2161c1dd82d91a610c9e67880ff19ce157c00885870692019c11a873b0e6633ac66c871319c21c241938379088233541ea85c10a8a3374a258cc30c5e481a1bcc3bb16be2de42d28ba725fa13345d043278e12019c1938cd508822ae2193c5c107aa03fc673855f0022161c11a85450e1233742ed944b11364d14661430f81fe158ca3142718c0e03fc0338011046a31847268c15195a395c9c7805110fe1f243e5877b1a32104c6f084091bfa0f5404d8777020a041c6b9944b1c5d011603380450e760ef439981f103f20eec0eb8713151103fe07f818f8952019a07fc7330e761c4c0fc80ff03fe4f0403a410d989e1274033400b8602002a07fc0ff00ce0f041dd818f0552181c3108c4b0e3e1f3444f810d095e3874b858e0e821b0434600802d18961c7c3e8879d03e207e470781d728de05d44e382031bd908366508175191d080e03383bd0782521c2208dcd1a7d07fe2558066837305e469d40ff81fe063e1e083bb284a386207fc18f071a03fa0c7c0670e760ef439981f103f20eec0c7804724e24f1ca778a88831f04342cf8067184a33645ef80050c42121c2428441089e338466a809b293e170441f91c30f3e226c05c88d9292212bc678410d932a019a084c20d121a251207fc73303e214b203ec561115101d61de83bb1511019e07f810900ce01d4726807d05062bac62e8d470ef235ba03ec1091c9a2d9c2728ce680eb01d403380ff0212004412a83bd07820eec0868b67050a521c0dc80bb031e01f41548a1d01c605ec5ef8bfd064e09c20dcc10900ce03fc03a810d07820ef41429487094e1b2c0dc407d8ac201f420a85cd27f220946368cd50f3e026c6ed407d97be2f6403e8bfc8373362c0088255077e1d041dd837f25fe008416c8d210c0e0acc5ef8c1503722ff2086c3bf07762bac0ff810d281507fe14181ff05060c3c5f782030623038c0bd430f802212dc5f3830f17d5063e0088c15096e365203ac06701fe042403a924715d610740c7430f870a0c3a0c7c283031e351c62e8e4d194e35bc01a95ea831f07c40fc81d5050615840ff8035031e0ef41dd831118f635cc0e68b310dee2a22188c385061e3654af58c7e861f00441de83bf0cd507fe00883bd077e30cc6178c37064a0e14533418f80220efc6958c771a5e0c940e689be80eb042407f806716ce0f041de8285290e01d4225830e80fb07345a44075877a0eec50e814100fa36547268ceb1bfa35cc1778b270136103c1c98de101c601d203ec3bd143a0eec0a0832700fa0c9c9ce4141831e0afa03ec0351ac233542e08cd901f201f48ef870f19c101f62078cd100eb018ca58406781fe0424008806700fa0504612803b00e90506399873b0e2a0ef41418c3318c2319ca218c2e80eb31746198c6118ce0a1417e85870c5e09b46f58bf880cf03fc08483bd0782019ca438283028201d47268ceb1cae305420a96c680eb042401a807503fe0bf47288bff183107fe08491e9264e1f3444f81ff1bf210545fe41ffa56a37c45ff908480eb339c66a8cf117be10542e080748283042403382830776050429483bd01fe0efc8d581ff17e6339c728870b260907fe399873b0e2a0c4401e819103fd0c461de81f103f20eec0ea8321134907fe1df83bd235603fca0b810903fe1c2cb5c8cf083ff04241e083bd290e00d40ff932723be170466a41ff82120f041de9487077e0eec20781ff088e25c46c341ff877a0f0407c9455244e018c1408cd10b7e4c120a0d6b919d5019e07f81090c6e1ccc39d8715077a0efc1dd828503fe0c442a794171b2a019c0358a89028218ea188c03f0622351c5f98e5124161c2c44d84992382329ca1e880d1add0c4601a83c107760c446a7870b06f20aa430385311146208c1f4840f2c4234e21bcc3bf077600842908bb51a5d0c4601a831101c603e4871935e8623170c0088587006a0f4411a83bd077e0f041dd82a90c0e177c57b868d1136189c20791c1092e58841cb41ff850a042407f86370e661cec38a83d1002208d40ff831106f230445f38c19210a161c2e18499240e2f6431684a118090de601a83bd0776080c6a38e510e162cc40e08a88840700d400882550e8a080c1dd82b30c0e2f5a188c6370e661cec38a83bd0776393460a8d4b082a026454481c1039507fe31b801101c60c4402881ff187639320ffc03502f6351c99f8e5081ff042400882550e761d141018733077e0eec2ee8379081a0a0c0ff8621284e37045eb86c72bc2080407180210e2a163c188851301fe34bc6a7870b1769144e1df83bb1b2a378420892a081ff159c0088051006a0f441de83bf0132520c5c292290f2e03fc20891c1072f0b5ca1e8d5c862300d45f38c15210a159c9af41ff86f2004412a83c107760c4415480bb05961344188801104aa0de41dd840d07820aa405d849703e207e432381d525da0ef41df81ff05ae0c6c22683bd07760e5a206c51306f2)))) (q (q (ReplayFast.packedGroup 6 0x25c71b81cf091e21a428040ff9bd2016c67985110a1e00fc4ca801f01163724b2e804b1a4e1624200882701fd0fee02d8cf3086a306c1fd8827103611fc4ca8dc918d2057601a815c88ff016c679843518360fec23f8d270b12394c2ae85cb003a08d441887e710520f4c287882f06460a0c6348d51287a170ca1d808d0f8e0e0c31382d68b97016c6798435183600fc8f58e1e88ff016c6798435183600fc70f806123d50fee01f85110a1e0fec025808a886b31a4288850f00a60fec413881b105620e402d8cf31c3e00a4a4f8e0502ba41046e4415d8ace0fa202dc05b02ba372216ec5110a1e014c20883fa80b731a470f805b1ca6172c70284411856025c38f87c91096598c24e8e3680b7016c70f85110e0e1f2441391c32932527c6f484091c09016e70f8c1b01f2016c6348e1f02ba37242208e4902ea38120aecc69086a1c7c634405b9836387c16e8c1b18d2016c6e4871f1c3e1f243e891c3104659a49108e05081e37a49d180a908fd016e63480330ad2387c8918e530bba38142048de900b6528c693405b8b0a1444287805b232a057420045dd98d2172e2888d9d293d0b760478e530c422c7a15ec32505ba0af22e4c29d25050cbe19788ca8b7b0d2c3198d3c8b5b2e1c6cc8fe11c420e5a2cec833207907569a481d48b331ac45e197008a9f1e9c1544519801e101a28bc46d2619144e2b4824d0f9a227c29885e90bc513ce9b0859d0dc5139e125946c896f415c0e78f9a88f733d46bd82eb2e2d0046008847a80d3004403444a78022197a23fc01112f903c600880f0823b004408e44538022267a167c011059d107e0088ee2881b00444c843fd802250ba1eac011270d0f0600885bc877f00449f743bd8022321a1ddc011182d0ec60088c7c801f0044007439780221ae21c9c0110c8504560088114871700442f241e38022078a1bdc0110b950de600885ac866f0044680432d80221462193c01108a50c1600883fc840b0044102421da4e2498c0098a2e80f72a945558aa7043a0c144908219065a01ec53e8337064e494a03dc32d154a0c144908219043a2aac5dc944f15522a9443a923710fa1b744908219154e142c03d83370e220e7c3048a5527fe1a243458aa114d62c6412a829d1196290219bc4f726ce2a8a03dc6dd154e1a9c03d829d14810cb61828921043a2a9c5558aa509d60cae9028327074229f2193c8ed11d60a743478a40863f0aac187c64f024a0682182c2a3043b2a2c5558aa5074e13ac2738a8b15520f8c4ad821d24d90afe117937b08da1fdc5c895430ee648cca61871b19064d8438c95710dca0a7489c84a9057e167423f833705820a1429d801527e90afe3b9822f26564dec23692330e36320cab8829d0cfa0c1426187190dca4d84aa194c3099a1fdc4a782be860b0044a85954b02390b0600885c905010afe267867922720df46878e550b390a2e1089334851306541c542758e1606aa130c59904c109c692f8a8a84930824a9741ad8da20c1408b81ad049216ec00886192902145a124c3051f62187c1e68dc7294e0aa20b5c0110c3205aa11cd5b30b4a2302106c2ab0c9e0682101c5a50d6907fe018823883f3010446d41f1837e07a6214846a83b30bfc38588bc83af073c1244003800609d204ec103013a094a0d0c31f02060c6a0c7c10325e904362fb93bb168101be352867705b201bc04b4101899e121207fc81b24cd039e2b986c2818f038c42940b585de0b6c1788f8e80f70ee49994075843a08841bb4067adfe1f3c44582f50d621c2432c40458d62025a008c01100ce12a425580450642019c25584a90e761ccc0f881f903b21c5c9ec404580ce1cec399926323fe53bc03a401180ce04440c78327008a0eec0088529183100461de83c11cae00442e185c11a9e521c7014011877a0f04633807b1c060044a438d4e80f705d4723401180220c3c07f8e51005a014444c828b0512387438387c90faa522c41380670762380c2048de707a61f5ca8f94990142055c1088848808b0c9c187804501fe01ec05a8c11005a39346eb91950f9a227c07f88d91c7502d607f8011046a0eec15f814102e2329c46d88b910fe377471487c907a616246eb944b0f8a18bc6b7407b877614a419383bd078201ec5ea81ff17b221fc3e6889f182a02d45f3948717fa05d460540b59c82302a03dc327061e019c01683790826039c03d80c705d604040ff8c89195a102405a4101992a342c6b240c780ce09343e7888b0b8e12742558c9a816b083460f407b805a00440288587061e0d2418096050f921f443e787cb0faa1e4c3ce888b0ef6522c2e285c70b52040403d817302ee04342f68301076202d495782c10342031c3f587ed03d250ac19641018c0e350a073c37908260c9c00883bf07761a942d286ad07260decb0287c90fa21f343ea91c30f3a227ca4585c506fe0d2419383010022014418788cd01860e5c206802d0776133c1ea80e706562a52073c02d024a09c4180801100a20c3c07381d7089e14447098101243e080a206cbcf1896039c08084f287ab030c180830f042e5c0c40a87a9108e03ac99081d7179e0404a0941d7824a019c39d81f103f209c4a4f88b904061274a2f81d724262e74711420384065c2c6f94397869222e420f83bf0776264cb0897031362204442d84c311fd0dee1c986ad06f2) (q (ReplayFast.packedGroup 6 0x26348128e671aee144c5af421b85460084112847104350896153829f044917fe40b83f88bd311ac38e8b3e84cb09943558d7c8bcb131446745dd8da630e434c8e068243048425845d78fee4a5478345cb8996534a182c61b060916ce02e846a8a731f3c29f878283374cf40cd84d48a5f12a48c544fb806e13ea288c1190f2e3452286c50d1221143e7958f191f1a463c27d8f7e8a1b261449e84f9127d142e8258ff109f721fc3e887b30f92212c180969f23b613ec8f0445d88ba0ce2281c46f0899114e229828485630ac428189c3073a29ea281c3a313810b3601182cd050113d674b910688a3114413344bf8fee4a5208fc7f71601003e007811e893f003c4594495801e471a245c00f19d111fe007888688cb003c3d04421801e1e22200c00f0f7d0fe6007872884df003c444423d95ca5af423240af8da630e434c941e80b7458c8ad94691fdd003e05784210a1a142c24f83f900b6073c280886910da212c410966324ce11fc27a8de3001e38c202dc48b09ea11fc11e842100b6193c64584591bee12fc6398caf17b609bc65484c32d310fe60578421047a016c1fc8401195232bc93384951035100605784210a221434287850b039e1404434887110da209c3cf8821257614bc2008009268512fe27a848b08fe116426194d2893f08f46518421015e016c24f8e252cc6214441092671c85125641385ff23a231ca1fcc4210ac202bc01a840f07f20fa223fc23d015e016c23f849f097d11fe11e80af084200d423f8494891714342858acb0a06142c2d985cb0c0e140c11e84f5084202bc288850d0a1e142c2378a1f0a72175c933848b103614fc425848d193a073c71245d78b9613d423785e48b97140c28585cb0b6716cc50b45cb8b9613d4288850b08e20a8c5b085e50a22142c2818a1f27d60e645a145cb8b9610841f084f5090a10a422545cb890e13d22d9c23d015e07340e98ca28a7308f40578caf039e390a281c23d03b913d627a823d192d13d602d84f5093e382227ad663109e21ac057850d0a16599470844bf8a1a142c6fa8c912cce37ba210c05b0952108224accaf1bfe17747214421815e10846de8db71b56188402d8571239234146e1849510d221c441387d30bfe367c2c7871f2bc23332210cdc31b6e02bc02d850d0a1610844368501039e12b46424421815e1f3c21088a10aba36dc38788fb0bd1129619685b8892b143428581d30e1e140a210c71f199908f6256805a815f016c05784ad184102be02d80af1036212cb31849f18a102be0578c3d00720fac63140af8952016e05784952d0a02bc2528c2100b608f4b388c26847b016c28680af094a30848ed884f107208f4b598494847b02bc6318495047a11042108c46894b12ac24ac0af187a016c0578c6318b230d424a80392ced125602d856b015e318c62c8b592cd511fe8df8420847b3134057c0af00b6386c11e8e091c221c242e58dab094a0bfc384850b18ae21b4450886f11765c1c4c142dd839e21fc1808bf0847b30d470840af80b612fc2b280af006a4b448fd882110da59ac71280af00b612fc01a856523f62084436966b104a1f4c40d88270a7237d4439800f1bb2338c23f82dd0bfe38f46068d17003e5972057c0af093a18ac25f805b047a37bcb39884f10d659ac6fa423d815e12fc02d850f0a16110420485d7092a18dc5c98e1309ea5acc11e967310aa213c3e9886b2cd612ac671887f194508f626384c51ba617fc688823d0c7238ac2b985910d361bac2d9861d09e118e6288850f0b0a50542008c0700964f2231bc4c3253e12fc02d84412d66143c5cb87091c4a338cb36871e892b110435e8441098612522ebc82d10a221b4b39966b1c491256286850b173102be02d84bf015e36c4b39884f10d659ac6db40af8c7218ac6d284bf00b614442878db70e1259ac434886d104e22847208d35015e2d7494f85d7085212545d545d7892a2e5a057c0af0bca10a431b40af815e175c286850f0a16166ca8692cd17062ec42388d9f127617fc2638d051356597403c8bf48c7312fc02d8ccd1b6e59ac43887d310e518ae02d84bf0a22527c41d886d2cd618ac6db46378a1a143c2859695172518ae288949f107621b4b3588512ce6127471245ff8a22143ca9145dd8136144428685dc897f17fc6e185110a1a12ac65780311c86073c25f8dff01361776b3085dc897f12ac657805b208212746768e31060252ecb39400f897e11642038ba9019214ac00745ff80b617fc718967310a22084b4845ff9c86016c286850b2d2220844368501039e59e22f4c2831a69179624a8ba88bbb143428596648b97143428595f52d2112962528c968a735afcb34448f8ad65ba4911881d0a72224223fc40f23dd0fe690683f8886b0c045fb405b80b6396207fd3ab107d016e70f80ff086a381422c805b0a2214342858b7b16fa4a7c5bf870f1c9110d6286850b18d21084724883b10da074c280405b81fe016c6798e1f107a394c02d8cf31c3e14446348435183610546e490412d6612747028e371422527c8dc8096886b03fc02d8cf31c3e018c56143fba93e46cc3c740ff80b633cc70f850d0a1e142c6f483fb01fe394c20784131b92306c4fc84ab093a381463484351c9103fe6348de907f6016c6798e1f0a1a143c28580ff183610446e49041095612747248e05086b) (ReplayFast.packedGroup 6 0x3bc48ba8f731fee38349c78707046612ec31681070f920f6c45c8daf0e061be442581c3038e05cc3538491097a12cc430885b129e100423f907901ca025402a8a1b051a033a212c4251e463de427d8f12884b1094512933b1f31109682a80970ad2168a02dc2dd2d6612ac31e849d0952102434d844f00b610d42128097039e124e0ee89c6884b0fcc2b28425144a4cec7cb4435ad660fcc60184351e4210947964435ad6610d47b78e711f1603fca8e443598060fcc21284fb0cbd1096384862d0b821364a8e883b2386222c428886d11361954249848d09fe14142ed86890216083c9bc405b87ae463c1f9805b180639ac7c18f151f0e31547938f6b2c0a12ec08383010c5a08cc2e087c90fa61c0c37c94130f86212c0b985810b06124425e826f90be09ba02dc3d700b6419c82f8f9d1d22418c82481070c5a170404d949f1076214424884b3129e404c11a939480b7016c77f9163231203fca4f405b8e3e18b41f987c90fa2470c42587b3293e016c7758fef0cba12ec45c8b2323c21ef4983867325cd0b76255849d2d6612a416e8f7b1ffe46048b4905710fe102434d87c922b6113c36f42dd89525acc24e84ab0c7a190c335842505ba10248238ee922be3fb421a870685bb3fd482682dd22dd1096254849d2d6619ac212817520991096254849d09565acc31e86430cd6026c2e0938f231e05d482e84b70e121a6c2278425107e20ec8e1879f10da226c059850701c6146c24386070bb51a6e4ee8e128cd75acc7928a251f01197e78984091e21197632e8c31060210247f7465da09e1024824465ba88e151c69246478ede2bba321d0591efa40048be82dd230518f62b9858f13c616e400984c519fd18ee204863720a518e68c684fb201918de254917b22e61274255916d09f63fea31acef91d063c1427d8efc8c632ee4293462b85ee3aea313d399090918762b286590cb61c2431691688c131c2c4054589893a4612288c10324e1127e4af895b12a22584607895489030864240448384f60aa2228c447138d0ad67a490892216439c04c87e8818f007c2ba803f018d078624191f880af01bc4ca80f900ae07847a88f4f1e3a15744fc82832bbe498c0478f4d05920b640b8870f026256442f141e1893a01bc02b8f4d1e9613ec25482b480af1274037803101f2528c4ca84510b1215dca2384410c3a14445048bd3039e070c0e38d23046615a41eb81071b1e41c487e858703c2170404d87c91b721ddc3e2860b0c12015402b86350c62127a288c577288e110407c808f02e200c4313902b205a409c08385108c4f15a45a48cc521f518762bb9447088201bc01880f90506502404782c905b205c409887af0f323454a1f90868b131c6c16481dd18f22752228c06f2226162415a84512d660f92228c03108a1162603780310aee511c228c4411ea244048899119020e11422a2c03108a3073c28843e5a23213ec81842b5a23601bc0e882b51d9a31e48908995223e15747a981dd00622cc44e3908d08820a0c881817520650ad688d806f00560ad481996b308823d4c88181cf013602e415a90332d661104881911b1ea644842e08797238649e424e9114856b090ca558321223601bc0ee91210e362fb20fdc0f9007e15d431080c785964724ab085bb092e27bc2a8406f80de3f247eb85671e1a00d4063406f9fae01bc7ea855d1e1a3f3c1f28e770052031e7868fd3018e0b243878b3105063eaa037c0c71fa63f3cb5984411b82498c0378fcc818f031c7e496b91f21031e7868f911fa63f3c7eb81751f9a10247e581fb0882031a0fdcfcf0c0e18847ea83e503f639da063cfcf1fae3e447868fd302ea3f342048fcb0e3e1f2441382b51faa0f9473b951f018e526215acfcf1fae3e447868fd302ea3f342048fcb07a61c7c3e487d50ad208cc2b991c913c63e9400b94c90b12567c14382b51f56521c2cd849d27d50ad619191c10b8650ec3e28383056a189c16b8fb685330a64afb43e59fae0f947e984411f9a3f5407c81f929463f2c7d28585046a12a424e80970a8a3f421f2cfd51dca3e44a238577012e0f942a187cf111612747e996931fa107a6243858f065a07a459243dd806a00bc01d8e5e85db18bc17695bc82d305a41778e1482d33a247678e72810f021c2d081dc810f0d241ee8451010e05a48ff85bc88a30d24021824f1c9e16f2043c28302d60d24043857b0c55021e1538087069247b422887350c3918ae3fb861d1b3241044c7461da33e0d0a228c2a1017611443b4876f09a916c68b982678e1645d2132c96b06ba2a6a0cdc75f0ea2452a0b5c3490c3e18840b58b13117e0994a8a82cb033602ea132c16b0c3e0d241328b13117e0a842c88267003616e4b2a8ce50aea58ac9ac426582d60a9469e416b8c32187c3fb83490b5e16c430e888323fe0a8431582650c321fdc441861f072626640b5462b86920a94150955b0695187634c82a523fe0d2a309d6b311a1115e0ac821100f2115a2ccc5870b31180eb07838a8b2b1d644f3458b87764b5a005c55f0015144e220846a88bf255c1a88a668607008415389eb12960d445004225aad6184a10dc22508be11c4301801f25c217ec15395fd0b160a9c55d8d7f054603d407d95e10e7a086c5e282850a261654181833b0c7a0b02289c01f0b3e00845aa82d90a26267453f451392fe))) (q (ReplayFast.packedGroup 6 0x150625596b9228914ce96b917a88f715a4ae7431585063cdc7c485c3062a3e2c90588a11116498c23d8f1704d620da18ad2631f120a0c79b85c305b20c541858f171e820e147c18cd30e1e0eb4402880723821fc44508d930a66178a23dc2831e6e3e2418a830913c10b7e31782e70e16150204ec103013a004ca4e424986aa092216bc47b05ae0bdc16f45f1921626ec4e589c5137e17c44e446c986b606a2361c7a312c91af61d289528d730e9453046b59a7a05222fad61707010f66560906f13910a3e465938d051d0c9e19386e90a2a17d41ec46ad9a6e26fc1d38a68851b0a3469e46ab92ee250c27e897a8d3b2ecc2cd469b85060c8226fd655252e57a46c095e6859f137c16746958d2a025c1738fc28d2b0b9417f808c8d034e8498c450b8a160d12339c84305de052222cc459089516b63fb85ac8cd71d7c5b6445d8d624152079c0f308b90ace01782b2838f071c5b5448d8dfe123213fc6f104fd185e30b95fc84d3040c134466987c22d8a0d7cc290b7504fe09f81ae8cbf18ac877465d8ec2310a32ac16511a9034e3fb80d284fb1fdc13e464b85b22e02321cd3d117e1846161833e88c7164c88442df85c20be47c742d7812e023416f847a823f0c5c32082d7023e118a270c2a7144d0a46010837e8517253c05d41a983520a44525828b0c210a4614e81a8851706a42708aa90186190c4b4829115ba06a40858ad50c0e1d3c14587c08c87042c2678ad48523042c56a81a9057e2ada0d4c10b15aa06a45c889d30eca2a641d1839914c62a1c37494ee8353190c81d810b15f62b52085c10b03522b744e9829107422a1a308c2a312550a4608581a915ba274c32582911496042c28d81a9289223e447b82a31256143c270c2a515b10a460d4810b053a190a0d4c1a91532042c32a89d28353320c0d4423fa4f65794350869d047d06a6543810b13a6585c1ce8a62821723e447b8b9115ba197c56c865d05460a744958a4b04320ee406185ed26ce2b3c27b93e317964aaca76861110ea1a3c014855d246e218c5439255052206a4270809919de0144210810b0ef9197e152865d95322e4456e91ff074a298a32dc2210ece0a749ad46558746585c531464b874e2a62321cadd15320e9c4e9428b8c7a16943d3834905161e943dc8ae309862b22145c28b01860a74525463d92ce25a42d2895a8c77259c4948079154d18e6b2c8a548c6f06c416188d68c6b1334ae946138cd249ecaf286a1047d124ea2c84928bb7115c55745b395661cb43b88763151a2d5453f94e92bb6333c69645a795662ae455884fd1dbe271a2b2c4a92d6612ac2b245a3a9d22bf22b2d4ab0642295a289ca63169e0e8c506450f8d1e4992285d2930d3a3642283d34105091416aa48c0888bf117c53d4501917e052227fc9a509b309dc142427f84fe0e4224fc49f007600cc7ab44b78d2a16bca0d449f9e7240da1eec3dd1aee3a2c0148f1e81b31fdc24280d9090d12369a78f1f00623e4a03ec58500f90fd653692a114de0a9ca5f88bf08f2372c4a4953110ea210480c83f5098a127c53883511521118e9d8827713b510d634c910e884b074c4e344238882384a204c42b08c51006576887e87e7018c2d940d981b2144a1f2d3cd14c503be07791e287b700ec1f542b9857217321c5c03f1f290cb60ee8e7f138d0b7616e82e505e20bec85b9261205d0b7603782ef05b63e7c9308fc2851b5b8c1a54235a9a25bac4ff421b8d1e5922102c72d0e6a1cf49de837a838f0bcc17880968387110400c41b38a7e401a0c6cb331d1105de54e8bc112b905be592832c8033188400c40f58716129200cc5bb099a15cc55d85bb01ce47241f88019217a594400a8e13090e086cb68843d0042005c00986c7093a1b3426293eb01ea05bcb61861306f503d607d80f5099a0814709818d2da504be5318129132d04661c585b881ff3d347a58f5309f63c72067c0cf222503967fb910722d23bc48b8816722e9033e7eb83e5224102ce24e916c81370bec17e809680b712ac0ee40558956127402a84a900b6026c8c296b320b615b47bf9003039e45b42048b4922b9026e02d849d00aa5acc25484ab0166253c32d918f0a1e033c7d08e9520d24054316823500a2070c08383d70136548434040cf89565acc02a84a900b602cc32d849d0c7a143c8c786350c72033c22780e5038e026c26c80ff08450396b5980550c75033e02a869b0c6d02ce255805b093a0154b5984a903f2143c25496b300aa127402d84ab0c7a12cc0fc80e5231e131c261812f02ee071c04d84d9051a025c0678107039e06cc08c8b7313361e5c03c80b2851b136404d862d2766123442788390846113c7098ffa838f142c8b341778952015402d84ab096607e4b59863d01ca102431b412f9d063c1418081070c5a192c3c840e5a31e419c79590651f423a5483481cf020e18b42488855109a213c3da879f0ef620e44358791025e05dc07281c3a096102482940e58136136493c80b308461414280853700f2194cb2185a6819f3e3404b81cf138d016e24e80552d6612a47c29061231645fc31684ab2012041c02d84b32cde124202dc10707ae5acc83080330466253c32d907f1dfa014443f87c9109635243bb91db2152026c26b859b22c101560fc863d09561274b5984a907e6463c16e83d700b610948b88c31209e) (q (ReplayFast.packedGroup 6 0x56c20eac4ab0cee0c820d9c2771635067694b92730ed20b1c25f851c801b15bc95391d70fa200343ce9342830306047588eb68303104420a90c882bf0f2c08e4137818a17ac24040ab83022b6c05581370752298209bc1d50692077c10f8967044e06cc569818115b602ac902887910b613f43a8813712520e842638a85158e19d453a9233076e057c348872b09120a7452480c323ba06940ce84f1159907560ef821f12ce06cc569818115b602ac902887911861fec0ea81a9075229841d08147150a131c33a8ac714ea2684106939a843f06cc569818115b602ac902887911861ee40ef81d503521d441d48a6107422a1433a8a750d161c9c1aa8249063e1ada0efc0ab03022b6c1d38a96832f09dc4fb40ab93a202acb7d8966815727440cb8a9703aa06a40d98ad303022b6c3a8813712520d740ef80ab14ea055c9988aa683bf2a5c0c086b915b502ae0ea81a9032e2a5c1ae81b315a6060456d839b150a4b1456684f70155065e0cb91ff14c1065e110819703020e7c56d41d583022b6c0ea8a9703be2744b26934b14c20e7c54241df83022b6c0d98ad3240a21ec8d381d5152e04dc4948219053a27bc52480c30c7603b20eac18115b607544e891ff0d7107560ef8181ac3606044b396fb2c2e29844e883a3152e320c1ce8a84830306cc569817109d204dc4948aa70c764f7c43c87b92c2e2984a20818126c621dc4e841b383664df426684cf152e06a44b384c3158e51d455341b3956a04dc494846d154e2afc26789670986115c5634137826e06cc4e881d503bf0e9c56d41d5836627441d1961714c106ce5c88adb043e0e6c0cbd26d150904de1518a968263084c8728b1c823f13440d440f18026006c12e910e817b17ac3ad885c815b02b414380f1026d02b605e80c9015a0aa2078cd0d015a023c08f84d3017a1a94988955503223f9c0788dbf05ea19b42468189092e03243fb824d0f9a227c154813109060a4c14b81b32de236d43328090823f02b4686808f099e047a09bcd0d015a4c44aaa808f03223f9c0788dbf05ea04dc6c6411f817a343405693112aaa023c0c88fe701e236fc17a8189092e032408f82a9050e3634098813798d649443fa413185521fdc241829304ee2cf4a938680823f032468680ad2622555403580bd01e2023c0c88195092e0aa408f8285052e0a1418b829504ee0f5208fc72b0eea19ec14283210526047a05ecd0d015a4c44aaa80c900e204c42fb8647242e11a4b3f874b017a04dc5a892e92ba904de09885f708d207dc68680c927765bdc9548d9901e202b40478191032a4c4498c841f0a9a04dc5b281d52dae137209bc0f1050904c668680ad2622555404781911fce03c46df82f50312113409884cb2cfe16b40cb85f913e104c62268d0d015a032404793112aaa0624aed85f90c4a1dbc2d940f19a1a02b4047818926225554064803f0716022c02e80f1281249fc19f81370b5a04c209bc7f705522f5c2fe86010cca04c2078cd0d007e022c02e80ad011e0e2c9889555019203c45eb873d2b6204da078c0f1015a3434047838b2622555406485ad1b3204de98c8131889a576a078cd0d071600fc05693112aaa125c04780c901e21544b3f8d9917f503c639e95b117f503260568d0d011e06447f380f1026e02b4686808f1b1a06447f381310d26077c0ca92330e5e00fc045805d08d227bc1bc817105323dd40e6950722d65bec22884c701910a662078f612df63f6a0efc9ef22662eb4b7d84ea826336fc24f8d0d1b1a56e43e887b3015a023c0c88fe702e2077c5d6813083bf35846df4137a03a3432078cd0d05e24074aaa40ad889a343429080f1015a5554010813703be0e2c01f84350971077e686852101e2127c3368dbf015a1a94aaa82ef049a1f3444f81df1b6a06ce24f8dbf1b1a482c38581b283bf343429080f1015a5554010822b0982262c2568a6d2dae29fa09bc021292e3432078cd0d0a4213341519555089a0084ae940ad8042555468684d5015a0e2ca8a8466815b5554056802108cd02b66df802109aa0a9c07195551a1a54549ba816d053203c4177844d2d1e02b49f8860481b33a446b08ed4813f0a8c04789ef2df6089c0b88283053a0a8c03081910332025cb0c854f24661cbc04f8567190203640e6926718261c14412908d001a142206cc03f018e58847c58f67081e01ea04fc191012e2e3c01f80c7092e5884275809f01b245e204fc0c709d6450a030c53300c204dc04f918d0322025c7c681cd09a20774275406180c241a404f918d033244840c88097007e022c031915524c6451420782f114a904de030906904a206640309069007e022c0319155013e0e2c14181df026e186c8bd41df8c0e42048c6823b06464c646bc959f1b3241043ea9145111e1d1a09bc06120d23e340c88097007e07340cc82a50636022c02e8195026e4adc1ea862322f504de0cc912109a2366a030c13700c21ff209bc24305a245147c685330322066404b91210a7a1f4441192ba813f28c48bd40618a82025c030908100c645547c6809f02e2066489082ef026e14bc4ca81cf08f65aec2c44137a2420bbc04b824305a2451429e81370f9246143ea959f06460c940ef808c813f3e342a08097013e451429781cf1eaa4484177849d230a554c165847a813f150404b80370ade3d54890809f0a79) (ReplayFast.packedGroup 6 0x12a402a829f03ba0a8c238831f0e361374544869b2a720d242f28068841b135cb0389cd09f227520dfc129138d035655992fd151901560df82a3063e008402a820d0521015602a9615054612ac0ee8da680ab06fc36784a909560154b59801900420a8c07c837706920c7c70980d501f60a7c52b8d751aa60ccc08e83370bf62cb4222c2c1050906fe18f8e132d66006402a84a9088a56c4b68829f093a06fa222c31f05460084696431f854611e40108635063d0ed62d281a8863f0c7c14f82a308ea11e401082a712ba2a3405596df102a204c42388a7155a290cb6696c9155e13249f8431f88f22a72168c02125410a56990882f25a901a615180f9004201a41c040db80f20b42069c28304a62a2413e80d30722036c14a431597ba16c2167c55d20a5099e255804a80eb045c1988787234601d4167425d9d463bd212bc3bd1b1105d619883cb079a1fca025d135062a1144899831f212240dc7ab871f0f921f443ea879d02ea0a1c149825d20e6161c12b8009009649dc1334175889a0c5481b8f5708a244cc0ba8445255d05d618f909102ea44aca4383830b3644d418a90371eae1c7c3e6889f04660ed4298853508a6074c55c8a432462143c559445381c644d418a90371eae1c7c3e7880708a6584c1d543b5876a44d20bad135062a40dc7ab817522610976228831f04ba4242229c315093e40dc22891330a861f3444f8607226a28dc898425d850e0a4c12e445183fa44dc18a903708a6439c17b84510d4a120c89a4453a26a114c22886a503fa44dc18a903709073d5c24f870b200e14fc982445383fa44dc18f9091062a40dc1809467035a3f72228c315206e44d40fe913705fa1c2c2dd8607048d11160e99130883f0a9c05543b58e1e44c218fc3152d950c6635486af0d62125218ac2831eae44d484883151fba00c45d68319226e48fc3858b3086330c6485f830b0c8215e418a8fdd175a3d5c0188283212244d48e2838328620b5218cc3151fba3d5c1419091063e44d218ad247226e44d414190910b863d5c92690bf0b420e0ca1d91c11136482a181c9030cad099e6ed8fdc8493247c2228a8a83b712ac93182d9054e038c9cb81db0b7613ac18a917722e23fe4a47917883b74e5c2bd829f013e2d1c01089492d660a9c08881db0e6e30e42cf80e723922f8424e897913e60c0c6e589d72b6d076e141809f26120e5406e409f8af6011c4ca818f09521274255838b0106133426895b118725a2c96c808f292e0774b2386ef12920a7c21a89f3272e2ed41818dcb17ba099c5dd408389561274254899503ba020c152809f272e13ac18a91771ff24cec8b54083895215ec255838b093a063c4ca8047010636648e981a193e607749cb8d9a8107011c045805f24c60b64254871b0af612ac0ee838b093a063c4ca81a101c6092403782c909d6020c18a41a1808e498c254857b0956068438d81dd07160a0c15481db15110a565c382a8849300841518643151108ae35e896a83df414482a904d2052059c7cc41e9852a3fe20dcc4fb03723dc20efc0971ef206e488641bf8d3a0a12090c49706f239140df40d9853a0a94368876d246607b409096e303fa08ac3d380d90b3e0e1c190824883870e2414241218da20a943d3822b03be121c24289ef05961db491981ef03da07ac06c81fd0386167c18c81e906420c6caf0824f25f204842a941e98b3e07f406c86d10456077c15287a706321214100876d246607bc1da85752bc2578c60e96d503d10ed60fe80d90da208ac15294ab08a10c6615287a70d360a0c124d4ab083d077e06c81c3089a262206cc6d103be18843d3822b090e12140e180d908b6112a06cc6c103be18843d3822b090e07f44f792d70eda5b9412481250386112c24384850e3610a41da80d908a60c621dac71b08a6464206cc63901b21aacb93850d076a1d6c168424983be07f44f7876d0aea46c43d3822b2dca48cca6d81ef05061884b6a94292bc2578c10081e98e3607a20efc1df236208acb72824883bf07f40ef837104565934124c1c313de0b2c22689c702ee09220efc6d10546077c152829d08a1077e24189ef0eda1224b72923300b207b414e93132dc6077a244c1ad0509120e3689190838715cc3b682a30956070c08896e524660a9414e81ed03de039c8e482012ac25b8c26284832852410423544838fee4a14240d3970be1070e152829d0da2070c9be84ab054607f419094ab0b3e107a0e1c0e70eda0a8c0e186170da21e9c313923288cf2cac777441f883e02aa228c0ab0f4e167c20fca39123228f452f440f8036005404541e98b1e1fdc0f4928487f317b4061848087ab254451e8900856b0ad40e68f48876706a405584e9148a58ba1aac4b511922c7218fc2e516a50bd62b48da88533040c1c041fd8d8e37040fe84a9089907f60fe862105310bc6083854484c718643fb86030ec6098c152871b0ae21294374867d05610b36263849a853312b44c44131859a284a029c131261e014c14c42d184325144588817c842b0854adb42998ea60eccaac92e715be1a242af86290b0a1944447877b104e1f1436b88ad0bde0fe214bc2a926265724b7b4295a0a245e48b584fb22e1097689990730b8a3b4a124ce6903a63bc2118c4fb1ee10886485892709fa24b210fc3cb0461083626a80552871077e9c5864b0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x41c31683012c0a12ec00584010f921f2c3a681730d4e212c3bd9347092216ac36d84bd0b0209ba004c70b05e900161538055001201c403385bb03fa0a8c03e83e104ce375400296b32996076a002c0e300aa002403882a300ce167c0fe82a7015601f407395fd2d1e0a7c52283e104ce375401080b7019a0014791805f1f3103367bc809700bf073c4e18941042605e4977400581c6015400480670b3e0a9c03e8b7501ce41dc002856d232a1f443c98edd00be038c02a807d07c2099c789939729a9017e0bc805f29863d2205bcf73209e45d402f8ff680fb015403381fd0e361134034c3151571019e02a800901c6019c034834f00fa3dd4828917103a6535203ec04b00fa05ec791407d97fe012a034c00900e2015415183e100d20d24033826700fa375415380b7019a02ac4e192fd139d033602a8267272d02de02a800900e2099c6ea82a7045a14b43b5939709d501f602a807d22ed01a607180550012019c1f0826700e2109c254849d17c603940f782450fa21ecc3ce81df00d23fe47fa808900dd01a6af781b901fd019e02a800900e2008403383e124c604441338dd52c2e4e5c4ea8941145a05e42548609012d019e00482830546038c02a8071009603ec033923907d2209440f879f113e058403483111e6a170c47d920b0dee3de49238dd519bd01a67ba80cd2145019e0258071082a551ca9e806922ed007eb04936919bd002602a800904ce038c00f8e7d1cd202dc06a80671d1d035602a801f1cd200241338e7d00620a8c02580e30506498c7528dd52c2e3bd42da8972816f0154004801f1cd2099c73e803101c63bcc0fe8ef700be3a3c1418ef51d4a0974aec405f8ada0734a6a401f803e0154004804b013e099c071805f1eee414c8bb8ffb00cf0734957405f803e0154004804b013e099c071807d00be3dcc05b904e80bf015400482670096027c020802101c6019c7918f9905463d546b1808b2052017c14682d9291e12a482a406780aa0024133804b013e007c03e80e300ce3c4c05bd397255d019e02a800904ce012c04f801f00fa0154133804b013e13b42a187d10f3a038c53b80211eaa3d2403384a91ef101f602a80e31eea41448b88bcd1ff100460fc903e8013002400896b900aa007c0108f55016e0f8424f807d00c6022c01e8be320aa3e648f28821103e222c44f88af20a501f61f080ad27da4fe48289029207e1ac403e40b78042525c7aa82a3003e0f8402a80e307165a2c01f828301f602b405b8f49019a422205bc02105a210d4af34011801200847aa80f70546007c1f08055016e00441c5968b24fe0a0c92381f5015a0cfc95080d4816f00242568055003e038cb5c8f2320a23e640e680b70f3e209447a400980aa080c0fe8ef31cd20a7c5a381a51d1e15bc1f082a701c63bd4a6f8ea50e3e27f49fc80ab255e1edc3e480091dce34341da81cd0faa1fc4a4396870d9639f41c18e992dc63b0c15e87dd1d65080e02a81a51d1e3bd477b803b23fa1f4441183da834b01540d28ef70ad6038c7348283006a0974752935f1de9069602a92471cfa39a41418ea508fa3bd20b0c05501c63ddca4190a481f70f8491f85670ac207f48bb40f983fa3de206ac2b500dd033601a88fc80d302649c8405580420a8c02a806913160154151831f054e03540664055854601a402a831f01f2008415380e301f606941018fb11b82164c7a790eb1d922bfc01791fb104a1e7c0b080b68407131407d41a5898a34f207dc0fb034a0a8c03484dc81f70c7c01084d5053e03ec034805524da4d9422594872df2080c148849b042a15242e7839709624db4142421588e2015422596f904290a46238805508965be42aa8215a91a2112101c47100aa112c0038844834b01a40d2961b1f61069614f806905460084b0d8d3d063e2e4438d864f054e12b403781a508e2164c1d941a592ba271c0d281290b4506fe21b84390a9251120d2c95d037e2c32066cb9f29d22d6a034d61723fe080c03491ff019a0a4420f859f053e00844a089bb02af17b410a40cd82ae167c0664157840647fc03440cd854603348ff8021063e252420f8291053e48bc52640cd874e0a8c546829100420a8c4ac8a8b240a21e442d888123fe0c7c4a48471151e0b2453483b702ae4c7c548829f147e03340d2848b1526068c4468a7a8593080c151847115160a44902887510820b248d6829f28fd0b26ab68b3484070a4420f91ff00aa03e401082a702160b2419982a3138613f4187820306922a2c2dd8da708e2165cab74203938613f4085802112b20a9c54585bb04e2340c101430f92b251ec43c88c309fa22fc53487270d164b1c155830f28390cce1518a9a85930c7c01083c315ea0a4408591ff00420e9c1f1894085230a8c18f8a95063e2b5c18f91ff074e273a11dcbb50736117a034c2a32c2a369c151961515120a7c03483670d3235a4ab44069863e11c401083f50bc9015625582a3063e008402a8069093a11c4088829116ae13542208047047612a40ee82830e36498c9718af915110a4602a847100420a440ee829f07e90a461488069022212a4a7481dd0e360b2463c8a0285230a8c0ee831f139e0a4403481dd022212a418f80210e360b246e58b6924c62be44fa429180aa01a40ee8111008e08ec220831f00420a8c14189cf25c6372c1644069850a) (ReplayFast.packedGroup 6 0x400980090506429404c8b870072484c15291770222012c07d81030c0e3bd420a81cb0566070483e89a5013a0e4201cc009002645dc088804b01f60004923841d242a0a0c77a90a5082a02640e540138012044402580fb000200d415082a70c0e00e4923853b083a0a941418013007602648fc85c311461a343ce8ddb28e100ee02581032146551c75282b320d6027414b823c80730004088804b001203ec01a860700720a94141814127a2551c85383e923e247da01cc0010222012c01a8607007100260fe82a70fee15d400482a10076087406880bb0fb2029c2c8819d0612113437584d1098a53640bb846681a3002401d821d0aea0a9c3fb83e1008e0fc413391ff01a216bc3b484c501be18641e085590816102424040df8ed21fdc163869904ae1562068c1fd0aea011c1f8871b001200ec10e87f7252e16e42c682830c3e03446658d79221e10c40b740d1854a0f84133803b03fa12740d040a781761f6493987690ffd00ee0fe860700020344088804b0a22009c8d8803985064efc7d781d9214d00be71a894080130a842ba818f25da0a9440181fd054e0f7c1418009061200bc9bf8e87117e442c85a9089249a4432017c009028e4bb2004c61f0c320f7c9768575031e00fc0fe82a706360b2c01c819501ea359c1bc4003a3fa00243e7853f1125000601d800105063ddc79a85c3000a3d2401780df014e038c78992471ef23124926870b05e6196479d88b5117616848e088230706000cb7440e3824a03da053c02f01be0f84a9e807f964202b2000c103005e3dd406f82831e6a00041c180a71ed2038c326807f013a15242aa85d31e62063c9d78e6906460ae2071c0df07c21132053cf77005e3dd406f880904be1c2c3f28f79104610742e68e6880ff0a0ca6780050206193404e81bf087a4c0c58d91932786485c39b815f0551000606f802f1eea158400083e100fe3de420e9247021e54f47898f3b020a0b94944407f9eee170c11b810301be00bc7ba856107a2493479d809d23e616847988f711e26161c316921d04d500be06f802f236207f40688f131ef20a0c79a870b093100be01780f8807315d437982ca805f3d240178f13007214fc06f8f770e16029a01cc2f901be00e47bb971b1ee500be0fe8f7901be1e2c734802f00fe49d41848f3b01c622ec41196e908220e1c89d8f6081c7037c16f8f7680ff037c3c58e69005e00041f08f310176014407f88250f2a038c03f40ff8f16037c1f080bb03fa3de4734802f2dd2038e2088d851ec1000607180010d4a037c1f080f701fe040ca7c8f79089a1c6c58b40ff800203dc07186a502e2037c1f09247189215d40d740f781be3dcc1f0844d0925038e06f80011e46038c7a4835b1ac1038e79180df07c2038c07b81fd2a7a4fe207bc0e31cd23ddc00086a501be0f847bc80f72a7a01e4a6189ed04c6054c49640f79ef23c8cb6380de81c705c47aa40018002038c00081fd1eea03dc0b880df07c23d2401d838b01fe3cc42c3926b111e1fc41c58f31281249fc92382d905063cec7898f35020a0c941c282ba80773c8cb5c80de800303dc0b882cb01ee40747ba80df1ef215ac07b817107c23d2401d8f2307163cc407f94b7111e225c44a87d51046222c3a18f13094204cc1f4834d000226b207fd68b015900ee06f8f790ad600ec17b97010fa21f3c411888b026612848f28f1281ef037c1f08e6901ee3c8c07f8f4902f23c4c0b08f752a7a037c017810705ee123a0b0cf231e92037c2b781fd1ef20bdc15787cf11161284099cf790b8e3dc207fc0f701fe1b440d440ff81be0f84a9e80fe820f12b47bc40ff9e464fe406f40f781be39a401783e101ee3de407f8f77020e3dd4a9e81331e2612847b8862d2586054e3848f728267037c3a182ed103a3cec3bd878d013a3cc2083c0ff020603dc7bc91b10da23c4c17f8a6281ff03dc7348f4902f23c4c07f80df1ef215ac93a82d906123cec31782831eee3cd438585c3060503fe06f83e1035230e425084cd1ee6113432e85a681ef39a40718f4902f212b478940e38d9606a206fcf5709563d5c78984a91eae3de40718f2301be3dd404f8e69093a3dc40b381111e91037e04f8e69008e037c2888f49093a0be40bc8f731ee218b408381330f6622ec4c18f7681c73de47ab84ab1e263d5c24e82311ee5037e09284ed0056027c7344021abce0084af481650692288406f95e72bd200840b2834914420a0c4fb960881bf2a2c4e283a71556184cb04402180420e2c0f94021abd2579c370802101ce16ec1a4931913b2038c1ff80f701be1b9ca07963319bd03de0388921153e46f455240e7854e248407380e307fe03dc0388aa5237a2a7c2378a9c81ef57a4af381650692288440c961719bd039eaf495e702ca20641538349054203dc6cc818501fe4c6466780e71c8a2f9498b40f781ee0a84af495e702ca20643fb82a70692137cb2a857302a6184405d8e4526b1054eaf483492bce206415080f70fee137cb2a81530ae20cf418e4153a632333c989801b26b103fe14280f7abce57a440c86e102ca1fdc1a48251097e137c6cc96f726320e2c073ca2119bd03960f8858a81c7133caf340d59dc2453420a9124819b158c6e740b7a3da344c26a40b5816a01bc17d82e5202d01f62b6840080cf15b423d405f82a605543c2400b8abe)) (q (ReplayFast.packedGroup 6 0xc00280f72632034c12a8217163a203c91b80f9141603ec5be92d5016503ee2fb83a7171614541cc8b3881f311dc23980de81ef024c55280e307861a94073800502122c7440a87a9000611dc23981771266483c5b740e38352024c07140f58c42000a071c4cd1549034e49b84771265018e049800300c611cc55240d182ca0342031c69901a6000c06f847700c5037e267801281a7001406986990786039c35181a915561a0c0718905126a037c56f40e3842e31c406fc64f18f1034e1e1869901ce1cd43418b9102124a2c0a7864f095a31c4037812f1419024ea7480930786586c073409399b6024c0b294e9069203460208a2081270f0c0498cdb07861da434c94e90692056c0b5949a81670a8457440a7899e018e1e180628127039ca74409188ee000a029c05307ae4f6a02ac055090d020e4428cf91cf501fe1ca838f061630e2020d6fb038900ae0e2802b24fe50241418191032a000c311861b00820a9439a83910cfa58cc544406381ce35d2020c579054e2c841c5803f0fee506c34f83fd008100ae14182a5071600ac97a854b054e125c0e2819100c64c64949928b040a1372031c2a7092e0044169803b838e0242015c1c509a2094414181c5054a06441c5803f00220a9c3fb807100761594041904100565becb0b846f1af22d44aea86ad021619ac8de8dac807709440e2819106360a9c590849705060e2c01d80632836000c311861b0782175a031c2a7092e0714396873d0c8a078ca6782cd032212c201dc251038a06441538283032a0e2c01f80110fee4c644fb8d791b0200ec020c1dd024100ee3fb8433085e004a01cc46f242d00b681a81c52cfe11bc2e5402b80ae027a009ce1300050046153935280170014513400988c6000e0008009002200b4009800b03fa00ac303904f22e6000c8ba402b80020024008802d0026002c0fe83150c0e00ac82a824722f500b601980291d1d00ae009800b03fa0c540048607005a00ac3cf879d114a1f44b85824520a500b60e980008057004c00482850542000468a80b9012600b41c18c9f005500b63038b65050241148ac85bf05e900ae00480010c0e1f3c450887323ee414a009c009050a002c0fe803b2951002e005800920a2004c17e82fb22f212b47fc40138016004c00491772146170c82886071881004e150800b22ee002482885692d72000401991950f9a227c0099157290e0e0c3e7880704ce3fe417d81cd075a1c3c8b84013801645dc30392008017004c00096b9001200e400592cb0f9a227c02586070a6212a418a40138b3e002400080131f3207345c381dd145632fc4ea401384ce00240088e8f001600e4303841507ce207c44f801280170024829807f0096002c2558ffa801700b477a804100fe012c121800b005641f2016c041005a442c03f804b0486167c15384a92946099c6528be30fbe41f2020c02d221601fc0258563054e181c1338ffb006e010477a84a9294645ec2cc907c808301fc13380411ff500b603f802d04ce3fec80e8ef50083018c020907c805b407477a802d00fe012c2b182430c0e150c3e5877b1a32099c83e800b1ff501fe12196b920a5002e01c9053001612a48bd400b9c2e181c43f87cb0ef618a48a4800b0d8a45b2031c0710b3e540c20a86c5009645b4254917309f645ea020c02b082a012c254917322f613ec059402b8056181c17d8eac802300443c580110012265402581fd000201040318d611f31018e6b0905303b24152020c01103fa0024622403b988a06b47974011a042004201cc563059d0046004801104ce13b4153804b2946181c01c803b221240a488590f123ea08cc2b1854307a612a43e487cf0f9644345f1888b0ef601049d68bb6808312a4886853f1306441a01dc2a71b32004402594a300760a8402093531b3201c415382a50352474c5a895d50eae0864293887b234e03b40618a3b147d00ee3b4940c807307e4025401180220f840568063001257340008035054e5ae4a588f9923f620943da879f054e023c0b881a68023002415080010c0e004401a803927f2414c346853728c900e69fc90508023181c025801120a245dc38f87cd113e28dc8b840118022158c01985430f9a1f2c44f877b1a3216ac29b857f0bbe4c5c83e4011a0a6157401c889d0ef618a40084039a0a6004e51585308013181c00080090072004c04f804b006a03ec01d815d103e227c8fc8283013e012c346853728ca428a01dc09f054e01fa009c0090072004c1508607000200ec931804b01760a0c01a8885015a1a342e190a31846426a01dc00100720a84004801300763b0c01491090aba181c1419089014e221405d83e104ce13d40f040a78076004c00482832112442401c8607192643c42c28cb880770a94004824f030a094414180130b5a36645c382a700762a2406983952ad20c2494388be807735ac9de8087117d00e600980091b322e1c153917722160a9414190a500723bd401d82510b5a061412781a9194a0c2c92390d10722034c72783851ad60d0c22f403ba4c6012c20a962301ce17ccb7b40398012004c8858d99007250247f0917b194a30fa01cc0130012442c2d68039194a06a201cc00900260a0c5c382a71b32442c15285ad030a00e49de90a50616491c8688e4f070a0d0c664403984a200fc0d480d324fe3292009c2a50a52) (q (ReplayFast.packedGroup 6 0xf601e8439081e00f415091512d6602ea01ec5e1299e0a94afd8b9123fe16da008d01d09c2010402e803d0012004412c8077233a5b5cafd40118082271c80e801100ba00f4037819f054a2a320cfc9df1565038606080ec81172a340878a4301864f5cb6781a92c362ae202ec08b0022004c0d1805d033e00ac0de80e1077506f6004828481c303845b241a38bee0fca0cfd01d0ac905fe3f0850082a7054c93040e1837a32cc2cd40a9815203820b4c5c10ad24804b5a8c41114a0bbc3e996ad009504b60f9813681733eec09b40a5839a1ecc3ce817f025900d6220866d014a05740158171009600d41f488250fa6064403781d7285a3c72052c04b27f240b204ac15d17a2025402583e10cda19a441280a52d722822052c06f02ba00ac0b8804b006a02548f3879f0f6a3d1c0529342806b00d46e2409594620572025c15d0002015c518804a80af000402b809500de3d140e790e8812b05745e8816880af00047a2800121d2000402b90ed0e1e408c01987e321d64b2ca6a87d10f9e1f343ce8807113e02e451b80950c164bdc1d783ab05f626a4171838300de287485841698002012a02bc00902b900060ae8057093a12ac25489950001015e0ae84ab00ad033e255849d019d05767658e63033e01bc0b48ec102ba3b141788ec682bb057475e81a309463b320d1c1691d82067c224806e82d3057475e81691d12410476141699cc605a40ae84a91d7905a6766824302ba3af4255873902d207ba0cfc15d09563af20aececb07c205740cf41199bee05242c885750231067e7448ebd09ca398a0aec2831d3e398c75e80350ace346a03bc7a700ee26243d3815d098a0574a8a829d110a131c746415d854a1e9c0ae84ad01b21afa0aec05504ce0f842dd815d015a2a720aec4d5129e046e113811a80ef0a9402a40738aca02ea02fc5ed01860ee410c95312c3a25b451e815d10ea22040398077246e495446585c30132017c050c0a1033e508a02fc48b0842522c02f87da833f030c0d1819f051d08762378002842b186c001420d8292014a102c72525dd080e37488c481e702a4079406180c23c120cac241032906366c1818c83f70d742ca41f9869216f20f8c07910ad07be2b492a70a724c120f4c09318be319492681aa838f188c182415dabf25aa204fc15d013d058633b876d01b205820dbc1db12c9027ea68809f038d03be011950a81a31694a964097807e36840774089ae4a297a03ed28324c602ea022c36501a10006004800103d207bc0fc8044800300245f1808900fa413c82a904d20a2157c2e388bb0f661e44000407d801202245f1803700fa45ac8bc856d005605c40db407d8ac600240448be303e200dc12587cf111601f430e916c811301bc04b8ff91fea02247cc41ef83de41420fcc00917c607a42b181f10d62441427d910683e345bc8ba81d12aa50116022806e83df1174814409f842e027a0e2d5710389034e1718fb8800b001406941e38fee355205bc7f7016d0786002872083bf001412441db800a0f520ecc0050c71074e002821e8397001411041c9800a17c206bc00501ad071e0028234838b1fdc27941b9800a1eaa09ec7f7027906be3fb8d78835b001463741a7800a15420d2c005092d06860028338833b00142f341958fee0d020c7c0050cfd06163fb915283030014821417b800a2d420bcc00518e905de0028b0a82e700140bb416f800a33020b5c0051a51059e3fb8c8c82c31fdc629415f8fee316a0aec0052dd5054e3fb8662829f001448341398fee04e20a0c005203d04ee002942881c300140704137800a0aa2099c005090904be00289248243001448b410f800a248a085c00512310426002891a820f00144854101800a247a07fc005123903ee3fb855881f3001448440f7800a249a072c0051201038e00289388193001449640c7800a24ba04fc0051225023e002890e807f083456889cd159500ee33b85dc80130024015c005011d00260cc8191007e0e2c002849700125024129854b005604ec26782d3000a00ea015c03f0012094c2a592632812022c02e8005092e031c0cc819102e20e2c0158bd70e7a56c498c806b05a6027c0e393f30391027e0049263000a2c8406380ad03320e2c01580d30201002606381990056133c0638005164200240558d1d01c60e2c03880e5013e0324552892100f60fe409b91470cc241ea072c009032a001401f84971c8a022c59080c7033206441c58485090e52f402e819503321fdc1f9842b246607746ef80e504a20a0c8474009899e038c01f808b00ba001459080c703320e2c3fb82830552034c12893e1090a360404f8009015a57a2071c03f011601740638199071600143fb802b050627bc1548bd727c24b4a063c0c703f6000a069c283225102ce270828a814f0d640d440938302430c85d84131d5d014e1528a8b01262a9405380530692000c23b847301c602cc1e180d300a603dc34c8367064e03f207bc053014e0f0c2fa40e3800611dc002893281a7034c053c05306da029a069c093154a014c1e184cd23fe0e02059c00502ee2dbc92b8b7880c70014490405381260c8c00280e300c60344552892117222aac001847307861a940738217163a203c91b8815108e2044461885b0f72205c30382a111d6256c54f8a4100a60a52031c3c301c61a9407380630126) (ReplayFast.packedGroup 6 0x297a00ec2a50026002c00b80191aae5bec04f82a100a6545400e8a6314a61d6451c8a5b14b223cc52f401d8032005c009800b054a355c94993192df6000c00a801d0176108c9b084a9012e465a00ec013002e00640058003054a355c94982a1002a186c311840f034a06841bd8b2d0775006600b8011000611bc00e8019067a071c01382a500465b6c26e402380221ba407793f4803300b40118003002211bc1528013002e014c0058a6323da294c26a87590032027c52c8a5f0562296c26e88f3040628e2016c023003a0044001846f00da005c0298027054a14a407a80150cda0f744218cbd049a12b43dd87d1193205c4052402789520072011c003003a0044237806d002e014c07a8015004612a42568f288047000c00b801501ea014c008846f00da0074013901d016a12bc011402780060074008846f00da005c02980f5002a0cc419e833b038e009c2548672804f004420781a51ac64e9c57940238c7e19ca00ec011000611bc036801700a6188c07a80150e36009c198833d0676071c00e844b00460ef420781a5274e10fa013c71b0022000c2378015003a006c22540238c0e0f740d5884318ca03545de91fc803b0a940098003002211bc21184dd002228440ee401b85424c8c142401581ea498c004801700a6005400e80270086006c6328cbd193207340ee82a50506269462f838323890076129854b280e005c02992630012181c00d8c65197a06ac89f82830a62317c44d88a3013249348e0879d012650ec6ed83831b22326200dc01700060044237800b0cce165c263947c802b1c6c001801108de498ca03801527ea32fa00bc017054a2e449aa82b0802f002c4f482a500d60044001846f0026588c26e80190035002e152961b002e002c25581dd09b9005eb0d80168033010422140178026006400e800b0cee004c07a82152cfe006421180111fc20fb425580648017586c00b80190026002c00ec34906e6006c6ba400b801603d415080170ed200ec05d400b8542005c10a876900560024207800b280214742ab8506801700ac07a8011002e09a401684cb001228d4336817100260064038805b00820a8416c800b0c0e12dc6b6815f119e16fc02e85df113e200200dc0732571005e10a80190542006c015840f0996068400e8023002e357a011c7690caa14740b28288802f006c00e81a50056005c3b48215142a064405a401d8a52006e00d876901ea0a8405d85dd0cde005c00e800b0032181c142826d2c46210c339816914b24d3451c40178012005c150961b003601f426e919f0c65005e004801d01ea1da410a80190542586c00d80bb00fa1774026851d002e054a00dd61b003a002c07a80130692006c36582752571005e3b480110a8e12dc1298c1d013a0cec00a8017274e382a00ec769042a00640368067005602ec1bb8023098a101c6a08667003a070c1bd4067803201b407a8769042a004c6b684cb29a602cc0f084070cce006c00e8a1503261b2c22a400b89c2002c07a80190026019c04380bb00da31940298946810f019c26884a90016498c07a8fe10d320d2c067406780360d24b0d801900264ae4033807380e653a43a98abd12ca4bc407b4073952a25640f8810080cf586c005803dadf6137200dc349002635d2005c0130036002c033834902060dcc74a81df29d200f46ba4067a3fe03d400c876900ce19dc6ad4067802603d4b0d82152cfe337c00580190022319421183ed095619dc7f080658d36176200dc4e100350176352835f06c20c8c00c83a70542072202dd2b915ae2a6c0648ac1078e46f200dc2430032004c00d805b2c362b5c54d8ac1078e0f142938875246e0a8414293811499016eb0d80132571006e26280f50dee006c02d8349048607540598c6480b70d240298cdf1ad64a8200dc677002603d46ba950505b200643b486a50c0e019c27387c90f9647043bd805d06e6006c2bf85a900b501766ad815d223a104c87b401b802603d46ba83730036016e78081df29d200f64b2807901ed006e1b9801301ea35d4a8282d900321a9430380cd0a6e161c2c185810b0a006c0368dd105263d9484f828704e5006e009819d042a347c74e83b103be1b543a985ff0791006610e801080270244008c013099e0a945468011069251ca009c2a502e60a8400883490115004600c801100e6006c00980650aca000c0dc8053007a44ec22786070bd23b4465e8c65293e470c1fd889b1dae1574900403d80060064008801b002606e40b9803d03c611aa01ec011227601ca00dc011000611cc152801b02ba133c0b9401b899e257454e95d309922ab42ed810e8033004401e805b003244ec02d801b0c42043202dc05d00b600f402e96b3095612a4190871b054a137202ec03d002202ec89d805d153a021c65e842501a9021e00d8011007a191c05d913b054a0a840a4844301765b6c2ee817f1a7a1354aa480870105017601e801b002202ec89d85f70ed21dc43b1862308d202b40fb80e702ba05cc97d8a04807b006c07a864706920a94a3b401981760064001401b80360ada011d3b50701006e01e810300460a84026843b002a006c26d404d8a9a15240264023854a00f40818023002a10ec06f83bf0701008e01e810301be06fc2f0853b04a615242a5843b00460a94a67868507020ddc16a8699068e07b409f8e4f1349)))) (q (q (ReplayFast.packedGroup 6 0x4afc43c88c3247a086417993d2810f021c267809515222a2c0438101012200c4352805b008225640ef802b082e3bcc547846d151902562618087952a024401886a500b6040410c86f7010e21ec45396450e16183a018ca8d0202047c4ac82110352024404a80310ed6132428b8a8b03be2a3c8d68bc680632a5404a81c1012202bc54d874f023e256447388e902022a2c06d929d25d600c406080bf23fe5384093803c812b025454480afac3606a204ac095152606a407a8091015e2a3c08080c5023e25643ad929d151502be0d480af01eb133454a40af815e03d454840af8122040408f895911ce23a4259964900be21d451f8863036609dc057803d2c2e2a6c8ff89c3260e106c0c540af84ee06a416c80f9138656acb5e872b0dda0774142811728d649d492380ae81f306a41d4961b153503d626281a881df082c10480e4813b1a9404e40ed9ae2197c6d940e98072116401a40e78cee00f2070c0390159037e266803481af12a425580cc81ab464401e40b5862e02d401e40cf8d9200f2066d4ab064200f205dc4ad10c902e64dc800713650266b0b803c80ff06c403f8284807b00f404c8a5314ae130c26795750216254c52a8a5908ae296a04cc03d0172042c52a87a30132254a050c46102390266267803d821600f401d8091014202644f78a630bda297c10c95b314a9026605080910132297a050c03d1471026647288e300be254a01ec29d0132586c01e8a5f0142297427b8a6481433eec528409994be00f45298a63013226f427c8a5d1f760ac204cca5f07c65bec4a9403d8122297c9328881102e026414e8a532d4e028401e8d3c81430a7404c8a511f76024452f926514a621ec8d3887510c608643ad84d103b203b407480e103ca079c05f88e314ca254c52e83a702fa07fc96740998132297c04892651102205c050829d14a65a9cb0d8d3d2df60ac413b9369050a07ac004962d028a004a050ca5f01224994440881706925a9c9e74099949e297c14e8a5307ee0d4c53184d1069501464658051013200a405040b9899a298a011c0d90081001e003871b0cfa008c3d380b88047001c38d84cf095a3d540b9832c800f1c6c337867d099e0afc1c0871b26ae0afc33e8b9101fa133c015871b03fa008c2368b37057e19bc33e84cf0a56130c05d871b03fa008c2368b370cf21d9422593e7038a001c28c40bba54a1ad205ccb9119f5008e0118b370899008e5c889c72c2e4dec1038229045e257454684cd098625d4016881100462e545b887a301c500b658e95af0059008e0ac87b9118633f409480231606356453140b78bda5392030c70f0e1a0182059d0f905d642ca055c287007502962258429007102761da8090812f29f44e2839d14a9000e001812c812b000c05c400580060012048c0030155023600180d68117000c31e4087800618c203dc00300f5020e0018b8c80fb000c1c34073800606b2036c00316e901ae00181a680cf000c27440658006164a02ec00309d5016e001827080ab000c1004053800642f2026c0032985011e00195e2808b000c09d4041800616ea01dc003026d00e60018132806b000c02a402d80062e8a011c003161d007600189b68037000c59740178cf21d9c0e240158006036409b40138e36585ca034011800603e44db89b9136a5b844b7400b85c60232001c0f5002a002c0098011003a000c23782a50542585c8ff809f002e039caea88bf1b36066c29384c710ea210469b83a7235a51fa00bc01105420a94001846f003a004c658801b002e0f8402b801523fe585c152800b0026006466f40178006007400a800b0026004423782a52c2e47fc04f802300e2005caea819b0a4e05ec43d91a7241e0f6200bc01b002d008e00a91ff003a006c05d80230fc2052400a961721e9008e00e801b01761f8400a82a50016039c45f8cbd028e35ac64c81cd1b35007600d801d002a5524152961723fe2a2200ec01d0036005c00e801b0046127405d86c50419008e00580130036135400a957b028e059437080110246008c2cb894f08de18446cc8a128047014c00e80130016006c26a80152af601140088149192643cc22084ef2c2e00fa00ec01d004647fc00a4023802a008c015801b0542195416180388047006c00a800b00260044011803f054a039c54482c304fe141406a83ed016d008e01180030022006c2cb8053005a00d4220861500730a945444035802a0b64303884301aa31943878246805b004c011801b0b2e00540058011005a000c00d8011088215ec1418047035e12740dd402d8176112c218842f2a9e1b84013c24f04a2098407d4023802211bc99b803880370a94150800b00360dfc001801108de0d240098cb0803b585c00a401b803600540818011003a0b0c01183ed07de0a145b28d8880470044a298446803b00541b2800b00261354924913b0026002c00a836509aa05b400d80111c5a113200dc013002a0d8c1b2800b02060a8414284d50d4605b48ff8083038e365c0e985d5058100660d481df29d21b0c07b401780e2012c1f0800900221134281844b012a00d200ac011043a005c0298003003203d400a800b0026004414282a50542355c00e83490046009c35086a3066a101400d965b005a059c2bb844a805b4d8481c402782ca071c1a386490baa0e2409840238016004c5318a532c22) (q (ReplayFast.packedGroup 6 0x20642e48077014a26bc01b403389a2003a00ec191032600f400e8033007e07f493a801a807f052416d8092806700740c981870066015c007803b007e134c0d980e080af27bc007403f808201546b68150806f01ec68440338a164e7a00ec193028600f400e89c5007658641d48aaa805f1344020401d853a00c40a1803d0746271200dc18d01da104400d862b0165006e2ce902505c2406a007c011099e004400c801b01220ed40d4800f0062007400880190036010404883b50352003c0198031000e1e8c4b58037017e00ba01bd4e7221200fc4ae4033806206a40488349160e00760729475098604ba007c0910eaa001c14e87a72d3a0d2400e80c90212048434585ed001e1c04306401d81221d5403c896b12a225541dc96350bda1a2c455849511861c8a00dc1a9003200ac0088041013a00cc781803702ba040c7808e93003600ec018837f050e015c385803101ca001c583801c80af0c8c3ac815d03f6084c43f8b1d0f9220443ea87f10f72230c39f81830d763adc0aa86870662096c74d401b813a0104015803702ba3c040198f030032004400383630e160a744b5801b0422032200dc09d003647343aa80908037006c0638a2915c100de01b8010807f11b44af40378692001c01b40338022001c0198349006f1e9c01880bf04ca00be1d3802e8067027400c82d9005601040ae810306260c1c7808e931d023adc2b48037020a09343e887b3006e04d40e88efa803300ac008851b008200f400c803302ba0e0401f81a9013a3c040338f0300e6015a033c2fd05fe0b9c7498e811d6e536c9a585a080af3c0401e84ad09523a0476b8efb025204acb1483ea807f00cc015801902ba0e04008803d0a3601040458f01007e02e438583a9073e3c0c4a680bb130d00fe0208011005600cc00c815d0702022c01e800712d6194c1d4839f1e06250405d89568067006401e8011000e02441da81a9006600c401f80e512d6085c3298066807f01e41d280c8806706a40488019007a0044003829d007e01e40908033019100fe0d48091000e25ac4a880338ca627ea00cc01106921e9c69e40118352027401f8019053a030400c81a900ae00fc008829d007a00ac020809d01a23bcc01a80cf02ba13541e683cb06fa00cc74082fb05fe3a4c7819263015e33e2019c37d09aa00e402c84a11d1a37ec70080a08023006402081a9013a00fc01580d12c2e0a740198f01002201ce3878efa806706a404e803f05b20344062807300820064019829d0056585c76480570122043426a867523da0604a6d8a29251a26ea068c019007e015c0d4809d01220a740c781b700f203dcaaf812080e7006401f802b03520274020803500ee01cc77994b901220a740ed807902d5031616c803f005606a404e80410692040c0628ef3006600d2062c019007e06a404e80f501220a740db4033805601047808ef31d26358476b84411cda3bec77680331975006601f802b00ae06a404e8041013e00c40448b69163a00644088ec9106a0e0414c82d91d26358420c408980620f8cb0883491a7a22fc01783a707322bd411f8956807f0034018803b00ae027c0d4809d012200fc0338359007a031439295b701110316018809d013e02440338359007a3d8c044d2db032e5702033c20506a900fe006803100ae06a4b6e803f007a029c033403fadba024400680310076015c0d4808915123eec01f80c5074e1c2c06889ce818b00c456b8d372c210226b6e800d0076015c0cb8a8880cf024401e81010111003603380c500ae06a404e8041001a0f341b4836f01f6045c08e864f021603e208ec03d0d2a2f14a1a8392822f064c006410b8122027411c964502de041a07dc10b1695003602081a9013a024406280572c32003407d8147095a00f45a5911f020308e4329816f13a903ee0d4809d018a010488e806700ae46d40858ad70e1603e2006c0c5008206a404e911d02e200240c880fb00de3d3c0e6800c818b03141a48101236a5864086c0670122015c0d4810b15ae03e4539829d076e291c2f686fd0631042e048809d021a072c51e964527be042c38488b0821b024404e851f044a034443c87250bda230c75f870b02170a74526410181220d2402b81a9013a58640a3803d16960bccb22829d0396024411296450bda048207ec147007903160c880c4810f021c06640c580120d2406280fbac32019c048822700ae06a404e804124660334396864f05ba00f466780f92c8a041c084820f0d163d8a07cc091013a29cc14e868b148e1acc9e29634818b0244004834900ae06a404e9619019a060432796452521015eb7d805703520274062829d01f202440db807901ee055c09040f980560104398936723fe033c4b18efa818b00ac02b81a9013a010406280f502ba1354779803903ba47fc0a58697233e100a07ac0790122050411c80f6818b015c14e81a9013a03060db809080af06a4020809d017e5bec015801902ba0e047808031029e568438596172571003603780710012015c8179507001a444416c91f305d102fe01880a723fe00f2057c0e908990296052844c812b09dc01d4087ac4e02d202dc009000500c6048810100622a2c0438a9b000e2a5410c8239012a00c4352805b1522131c69e4095810e585c54d405b810e2a6c04c809100621a9402d8a8b010e2a6c0038a950202) (ReplayFast.packedGroup 6 0xa01cc24327ba000a006c03b0f4e000c4f79619001a006e0d48aa51bca006c0314037807a0bbc17d806e8023032c0b88002800300bc001819900060004038800f27f2012c5d28011103100be2688002800300040a38002800340740008027899e000a000c0430122000c000844d007200bc0138d1d13de0034b7d829d155601ec0318aa5138a02dc0154027834a000c16c8071048600ec0d98027001e0074993804a805f000c02d829d004b0094a004001800601c400084d1001e007468e96fb0045009e6b68086804b0dbc11392330e5a1cacab48165005d008617d80d2803b00ec007802080230a740164003800600fc0238091002213340d48755001e018c55588eb11da084414e802b153a0ee42f680c30f4e55d454f84c31542028c0ac8689007a5a740818a6b1cb61e943f5847f08ca483c07592550db20142008c019000600fc011801d0021008e0488aa500c62aac19589c4803b00fc048802315ae1d6c00e40238032000c01f80910e9e007401183711695008e00c80910e9e00744e780030eda00940119233074207ac5419385004e2aca012c019007e2d2a00ec01d0006011c02a929c803b000c00c803f0192041c1d080ff0046043c012801d0eda48cc0f59385004f19dc01b8160804b0dc400ec3a9007900660ee814d0025000e00184cd003200740d4804700621e8c01f91ff2c4500760d4804700621e8c4e28047035200c43d1803f1fd1000e01f80470006335c018801d06ae0d741a8803d035205e4018821301221d74012852310ea2a2491b805f004e29e41d389be804f0b0c57c81f5071d009604880310eba19dc66f80db00f2074403089d4803b00c410980912b5e205443e885900620244109875d0396148a001c031007e011c048801d01ee268c67b80032d4e204440787fb246e017cb5e93bd050a06d415582c30e6e093c0358a7304aa0ca2001c1b1270a4f2c1a480031b950076018804729d200741ab803c803b011c01883e3035253a400e8349012a0a1403f81b50076093c0468024803b00fc0bb8031008e0f8c0d4801d042602443ae94e90a4e0d241ab823b10ea00f434c923700ae00ec65580f1004d015e34c826d24aa00ac0788058804f0244142824f1f7a4edc058841b017a2b041cd8a8080075624665802700050076018803f00ae00f455c9477074e29b44e38a7f008e18dc00e405f84da09dc92a802a80b30a4c13c96e3027a393a02bc04700620d5ca3b401d956623c400e40558186014a01fd61700aa00fcb0d8380807f0154023803d00620d5c0038b9100ae273c094803e80af011c01e805500620d5c5c8809100ae04a442c810680af0154023803d00620d5c01f40559906196c003961b0022025a029c29d0055011e02a809101ca014c4b288df11ba011cb0d896b00ae250490283a112ae0a74347802a80af0154023961b12d6024402989650eb65934b72829d007a0d241b58525005625544ab85ed0dba0ab4262896080ab014c4b280e5012200c44ad805503522c1c05f808880ab00c4029896501ca237c46e80912c3625ac1d3894110b20d2471f822b043600ac13b95ab0e6e32ac14d800300fa01fa029c4cd008f003c4ad4045a48e010e01a8988807f004c037403787da15f2017c009262e1534222402dac32004c8da800902364c5c4f792bd019900ae0158a47099a00b2015c02b005b003c520402b80760484048875b148200ac4dd89ef12a24bac0e680da8057586c5268a4102425becb728951069207c2002c06d095615cc0fe804d00561a6c016849d0082585c06c8053000a00ec2688045032a27cc18a8bb4805b12ac02681fd019900ae02684ab03fa498c0664025808e0a0c03e829a80372aac048807b17921c2cb224013802612ac00d80e909561134256871b00d1006e00d8025000e133401e800f007d00960038013099a00f409284cf09860164203846d12ba271c077800f0122156c6168b7724062dc200dc00709564df400d844d28b9006e255844d044614b43a5814326fa13340928a8d12ba25d4109802d071a20440ac87b909862dc4ace80e28033003c0314013895a1c6c009801b004a013425584ad0056006401e92e515cd0096009801b095612b40158019004a00f401187a7158a00da012c03b003612b400c871b09fd006e25580130056006401e84ad00360134972871b007d006e25680130056006401e802500820154b72803b005e006c26c8d90805f2e44555802f18f10096009802b095a006401e8ac5004a00be46396e502b50066923828324c649d40048013003200bc93494db022607a40fc88c70d7e19c2017d24724c649d4004803d1c4e0bcc2d081ab2696056a00cd2470e36498c93a803d005e006401f80ad01be003a01fcaab074a0e7c53e934b006100be009800924ea498c923871b0506010c02c94db04fa07a459d40258e3631e40a48aaa8033498c226801300860064022844b085a116c21492470e364db42a585490a8e0a0c93a8009004a467ca30802f18721bd403a96bc805f1c6c00483b1023231e45554019a4c6113422592470e364db42a48013008600645558c7905320f2c1be829d1d1a11b4017805901520452017c14b26ce53f200ec09111de043c02f8a42802712ac01781430326007401984ad099e13440a28013006f00f48cb871b1bc9004e0098aab18f2))) (q (ReplayFast.packedGroup 5 0x36004815d005247643f2879d26a2445a003c001001200140018443001a0044007800700a6009c00c4011ac3627bc010400d80020024002800308860044017801d001758643d3801a8003000c2688041001e133c002800b00025bec0094001800e0002005c0fd000a03340738005016a0334267800f0056014c113961924662aac3968285001612a40c48025068a007c006844d0046112a005c2272466033405a864111a6002c8da84a701ae058c8c98049002d00ae00280cd03fa133c00e800180ca0002002c04d0009009e16c82870059009614380250079007600e803c80470a1c079402185b2137200fc2870819006616c8ba4802f04e401e400ba56600f2000c001205d001e0538030800b00140058023001d001600c8003000a0b64005801f06d217240108111000e1c6c00b80af00890086005802100470dd40014021800600142678349002b2aac2638014803f0064001801f0016001416c8c83012d007e005837506d200140138aab00020b6459d83a909c601744d7905e802b0b641f283a90ca6023c5058a070432569a005c00b0005003600080351455002eb7d8003000a0b641a4803109a2133c0078083013e02441e480651a66144a002c03d007e007c01e4001800a002c0008243050a000c6b5800d2c3627bc01d82771511003600080031ad6003c00687a70027089c1e78022801b003c00080031ad600ec13b960880170044006800b00790036002800d095e00ca006c00d04860352002c243050a011c0028043053a09dc00196fb2c110016002803d008e002e009800d27f20082002c039007a090c142800d000a0a740f9827b030a15dc0054005807a0054002804701220d240068001005600ec2f68037095e49642b187070006018c0d487d102e246d43c980810ba229ac027868b065d00de01e8243001a00da023c00f008e0dcc0014047801e00e601e800d04861b2c01bc0132aad005600680010486021425780148067090c006803d09520b5a00ac00d00020bec1718e748017003417e800a801b00342548015007a0034255809a802b00cc01f8014806700ec1218015050a09dc00183072df6037200ac00d095600341218b28801b003414e8033002a2e6c0018015001a0a741a4836d001e133c6ba4033802a003414e801f80060d941b9800f06920b146ba4015802a004c01b401580720c34006800100064a1c2218011053a007a008c033000500360238013008e00f400681fd002a49f400793f8801b003401d8175008e00f4121866d00960bec9fc80011f4e004473c404b808e00f4006809b0d96003a023c00d008700ec01fc36f0005003600680010886) (q (ReplayFast.packedGroup 1 0x36020803101560e8c02e800c801700bc007800100120014001844300160042006d11d1e9e00348454011813200bc007800100120014001844319bd) (ReplayFast.packedGroup 0 0x50002002414180070006110c017800f00160034b0c87a70029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37236 : (runProg 6 (evenMask 217) (s37236,get4 s37236 0) p37236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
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
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h40 h70 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3583,Z7160,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z5145,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R Z6002 u40 40),Z1791,Z1791⟩,⟨(R u127 Z2850 127),(R Z6624 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3764,(R Z7397 u118 118),(R Z167 u20 20)⟩,⟨Z1075,(R (R Z5250 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2079 u100 100),Z6124,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3013,Z6745,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4734 u20 20) u84 84),(R Z7665 u118 118),(R u1 Z408 1)⟩,⟨Z1308,Z5540,Z1308,Z1308⟩,⟨(R (R Z2370 u38 38) u42 42),Z6248,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u30 Z3186 30),(R Z6881 u118 118),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R Z589 u44 44),Z4988,(R Z7839 u110 110),(R Z589 u44 44)⟩,⟨(R Z1446 u84 84),(R Z5774 u100 100),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2595 49),Z6460,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z7026 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z7226,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z5171,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z6031 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2904 88),(R Z6652 u40 40),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u1 Z211 1),Z3814,Z7465,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5271 u20 20) u84 84) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6154 u110 110),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),Z6783,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4774 u20 20) u84 84) u100 100),(R Z7687 u118 118),(R u65 Z452 65)⟩,⟨(R Z1340 u94 94),Z5602,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6286 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R Z6909 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5028 u38 38),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u30 Z1510 30),(R Z5813 u38 38),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2652,Z6536,Z2652,Z2652⟩,⟨Z3382,(R Z7051 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7262,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1951,(R Z6066 u70 70),Z1951,Z1951⟩,⟨(R u113 Z2947 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7593 u110 110),(R u15 Z305 15)⟩,⟨Z1260,(R (R Z5291 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2241,Z6176,Z2241,Z2241⟩,⟨(R u108 Z3105 108),Z6821,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z497,(R (R Z4904 u20 20) u84 84),(R Z7766 u118 118),Z497⟩,⟨Z1389,(R Z5679 u38 38),Z1389,Z1389⟩,⟨(R u49 Z2519 49),Z6328,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3259 127),(R Z6968 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R (R Z5061 u20 20) u84 84),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5882,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6562 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z7103 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7288 u110 110) u118 118),(R u65 Z117 65)⟩,⟨Z963,(R (R Z5232 u20 20) u84 84),Z963,Z963⟩,⟨Z2010,(R (R Z6094 u70 70) u118 118),Z2010,Z2010⟩,⟨Z2992,(R Z6718 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4169,(R Z7632 u118 118),Z349⟩,⟨Z1292,Z5442,Z1292,Z1292⟩,⟨Z2318,(R Z6218 u110 110),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6852 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4931 u20 20) u84 84),(R (R Z7813 u110 110) u118 118),(R u79 Z539 79)⟩,⟨(R Z1420 u20 20),Z5728,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2544 49),Z6418,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R (R Z7002 u40 40) u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5110,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6594 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3521,Z7134,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R (R Z7168 u110 110) u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z5152 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),Z6008,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2860,(R Z6631 u40 40),Z2860,Z2860⟩⟩,⟨⟨(R Z189 u100 100),Z3771,(R Z7427 u40 40),(R Z189 u100 100)⟩,⟨Z1141,(R (R Z5257 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6752,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4750,(R Z7670 u40 40),(R u1 Z420 1)⟩,⟨Z1322,(R Z5553 u38 38),Z1322,Z1322⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3194,(R Z6886 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z600 108),(R Z5002 u100 100),(R Z7850 u110 110),(R u108 Z600 108)⟩,⟨Z1491,(R Z5784 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R Z6468 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R Z7034 u70 70) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7231 u40 40),(R u1 Z36 1)⟩,⟨(R u79 Z791 79),Z5184,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1899,(R Z6036 u70 70),Z1899,Z1899⟩,⟨(R u49 Z2914 49),Z6662,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R (R Z7484 u110 110) u118 118),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6159,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3075,(R Z6791 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z471,(R (R Z4781 u20 20) u84 84),Z7740,Z471⟩,⟨Z1362,(R Z5623 u38 38),Z1362,Z1362⟩,⟨(R u108 Z2497 108),Z6292,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3247 63),(R Z6914 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5046,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1519 30),Z5824,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2669 u20 20),(R Z6542 u40 40),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3688,(R Z7268 u110 110),(R Z87 u70 70)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5219 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z6072 u70 70),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6699 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7602,(R u15 Z315 15)⟩,⟨Z1267,(R (R Z5301 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u108 Z2274 108),Z6188,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,Z6826,Z3112,Z3112⟩⟩,⟨⟨Z502,Z4917,(R (R Z7780 u40 40) u118 118),Z502⟩,⟨Z1394,Z5706,Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6340,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R (R Z6975 u40 40) u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z684,(R (R Z5065 u20 20) u84 84),Z684,Z684⟩,⟨(R Z1631 u24 24),Z5915,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),Z6567,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,Z7108,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R Z7292 u118 118),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R (R Z5236 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2028,(R Z6099 u70 70),Z2028,Z2028⟩,⟨Z2998,(R (R Z6724 u40 40) u70 70),Z2998,Z2998⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4211 u20 20) u84 84),(R Z7648 u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1296,(R Z5469 u100 100),Z1296,Z1296⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6857,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4935 u20 20) u84 84),(R (R Z7819 u40 40) u110 110),(R u79 Z555 79)⟩,⟨Z1426,Z5749,Z1426,Z1426⟩,⟨(R u49 Z2548 49),Z6428,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R (R Z7009 u40 40) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5116,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u42 42),Z5972,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2808 63),Z6599,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3536,Z7142,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7172 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z5157 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6639 u40 40) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3794,(R Z7446 u40 40),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R (R Z5262 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z6139,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6760 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4763,Z7675,(R u1 Z426 1)⟩,⟨Z1329,(R Z5558 u38 38),Z1329,Z1329⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6271,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,(R Z6893 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u108 Z606 108),Z5008,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1495 u94 94),(R Z5802 u38 38),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6480 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,Z7041,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7236 u118 118),(R u1 Z40 1)⟩,⟨Z810,Z5188,Z810,Z810⟩,⟨Z1906,(R Z6044 u70 70),Z1906,Z1906⟩,⟨(R u49 Z2926 49),(R Z6667 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3831,Z7568,(R Z244 u70 70)⟩,⟨Z1242,(R (R (R Z5280 u20 20) u38 38) u84 84),Z1242,Z1242⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6164 u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3086,Z6809,Z3086,Z3086⟩⟩,⟨⟨(R Z482 u42 42),Z4855,(R (R Z7750 u40 40) u110 110),(R Z482 u42 42)⟩,⟨Z1369,(R Z5653 u100 100),Z1369,Z1369⟩,⟨(R u49 Z2510 49),Z6304,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R (R Z6925 u40 40) u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5051,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,Z5853,Z1553,Z1553⟩,⟨Z2684,Z6547,Z2684,Z2684⟩,⟨Z3417,Z7079,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z7275 u40 40),(R u1 Z91 1)⟩,⟨(R u86 Z908 86),(R (R Z5223 u20 20) u84 84),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1989,(R Z6079 u70 70),Z1989,Z1989⟩,⟨Z2966,Z6706,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R (R Z7616 u40 40) u118 118),(R u79 Z328 79)⟩,⟨Z1283,(R (R Z5306 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6198,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3117 108),Z6840,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z506,(R (R Z4922 u20 20) u84 84),(R Z7794 u118 118),Z506⟩,⟨Z1400,(R Z5716 u100 100),Z1400,Z1400⟩,⟨(R u113 Z2532 113),Z6347,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z5070 u20 20) u84 84),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5930,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6576 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3749,(R Z7339 u110 110),Z141⟩,⟨Z1038,(R (R Z5241 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2060,Z6106,Z2060,Z2060⟩,⟨Z3004,(R Z6730 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4219 u20 20) u38 38) u84 84),(R Z7653 u40 40),(R u88 Z385 88)⟩,⟨(R u30 Z1300 30),Z5519,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2344 u110 110),Z6230,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z6865 u40 40) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,Z4966,(R (R Z7827 u40 40) u110 110),Z565⟩,⟨Z1433,(R (R Z5755 u38 38) u100 100),Z1433,Z1433⟩,⟨(R u113 Z2569 113),Z6440,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R (R Z7016 u40 40) u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5128 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1761 u100 100),Z5984,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3553,(R Z7150 u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7217,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z5164 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6026,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u88 Z2892 88),(R (R Z6646 u40 40) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,Z7452,(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R (R Z5266 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2116 106),(R Z6144 u40 40),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3051 127),(R Z6772 u40 40),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4770 u20 20) u84 84),(R (R Z7683 u110 110) u118 118),(R u65 Z441 65)⟩,⟨(R Z1336 u94 94),Z5587,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6280 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z6899 u70 70) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u108 Z611 108),(R Z5020 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 Z1503 30),(R Z5807 u38 38),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2635 113),Z6490,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7046 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7254,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5208 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z6056 u70 70),Z1919,Z1919⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3847,Z7577,(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,(R (R (R Z5284 u20 20) u38 38) u84 84),Z1254,Z1254⟩,⟨(R Z2211 u44 44),Z6168,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6816 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z488,(R Z4870 u38 38),Z7756,Z488⟩,⟨Z1376,(R Z5668 u100 100),Z1376,Z1376⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z6961 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5056,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5870,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6556 u110 110),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3434,Z7097,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7280,(R u1 Z103 1)⟩,⟨(R Z941 u20 20),(R (R Z5227 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2004,(R (R Z6087 u70 70) u110 110),Z2004,Z2004⟩,⟨(R Z2988 u42 42),(R Z6711 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R Z7628 u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5310 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2300,(R Z6206 u40 40),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6846 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4926 u20 20) u84 84),(R (R Z7801 u40 40) u118 118),(R u15 Z519 15)⟩,⟨Z1407,(R Z5721 u38 38),Z1407,Z1407⟩,⟨(R u113 Z2540 113),Z6410,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z6997 u70 70) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5103,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6587 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R (R Z7379 u40 40) u110 110),Z159⟩,⟨(R u86 Z1052 86),(R (R Z5246 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2071,Z6112,Z2071,Z2071⟩,⟨(R u106 Z3008 106),Z6738,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4247 u20 20) u84 84),Z7659,(R u88 Z398 88)⟩,⟨Z1304,Z5531,Z1304,Z1304⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨Z3182,(R Z6872 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z579,Z4977,(R Z7831 u40 40),Z579⟩,⟨(R Z1442 u84 84),(R (R Z5760 u38 38) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2576 113),Z6448,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,(R (R Z7021 u40 40) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),Z5137,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,Z5994,Z1786,Z1786⟩,⟨(R u127 Z2841 127),Z6618,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3560,(R Z7155 u40 40),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R Z7161 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z5147,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z6004 u40 40),Z1809,Z1809⟩,⟨(R u127 Z2852 127),Z6626,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z172,Z3765,Z7422,Z172⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5254 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2080,Z6130,Z2080,Z2080⟩,⟨Z3018,(R Z6746 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),Z4740,Z7666,(R u1 Z411 1)⟩,⟨Z1316,(R (R Z5542 u38 38) u100 100),Z1316,Z1316⟩,⟨(R Z2372 u38 38),Z6254,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3188,Z6882,Z3188,Z3188⟩⟩,⟨⟨(R Z590 u44 44),Z4989,Z7841,(R Z590 u44 44)⟩,⟨Z1447,(R Z5779 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2596 49),Z6462,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R (R Z7031 u70 70) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z7228,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z5178,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z6032 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2905 88),(R Z6658 u110 110),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u1 Z212 1),Z3816,(R Z7471 u40 40),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2170 106),(R Z6155 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),Z6784,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R (R Z4775 u20 20) u38 38) u84 84),(R Z7734 u40 40),Z455⟩,⟨Z1341,Z5604,Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R Z6288 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6910 u40 40) u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5031,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 Z1512 30),(R Z5814 u38 38),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2655,Z6538,Z2655,Z2655⟩,⟨Z3392,Z7052,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,Z7264,(R u65 Z69 65)⟩,⟨Z864,(R (R (R Z5213 u20 20) u38 38) u84 84),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6068 u70 70),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,Z7594,(R u15 Z308 15)⟩,⟨Z1262,(R (R Z5298 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6182,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6822 u40 40),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z498 106),Z4907,Z7767,(R u106 Z498 106)⟩,⟨Z1390,Z5683,Z1390,Z1390⟩,⟨(R u49 Z2520 49),(R Z6334 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R Z6970 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,(R (R Z5062 u20 20) u84 84),Z676,Z676⟩,⟨Z1606,Z5887,Z1606,Z1606⟩,⟨(R u49 Z2707 49),(R Z6563 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7104,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7289 u110 110),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R (R Z5233 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2024,(R (R Z6095 u70 70) u118 118),Z2024,Z2024⟩,⟨(R u106 Z2994 106),(R Z6719 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z353,(R (R Z4197 u20 20) u84 84),Z7643,Z353⟩,⟨(R u30 Z1293 30),(R Z5455 u38 38),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2319,(R Z6219 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6854 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4932 u20 20) u84 84),(R Z7814 u110 110),(R u79 Z543 79)⟩,⟨Z1421,Z5731,Z1421,Z1421⟩,⟨(R u49 Z2545 49),Z6420,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7006 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5111,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5966,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6595 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3522,(R Z7135 u118 118),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,(R Z7169 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z5153 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R Z6014 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2870,(R Z6632 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3773,Z7431,(R (R Z190 u84 84) u100 100)⟩,⟨Z1142,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2099,Z6135,Z2099,Z2099⟩,⟨(R u63 Z3025 63),Z6754,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4751 u20 20) u84 84),(R (R Z7671 u40 40) u118 118),(R u1 Z421 1)⟩,⟨Z1323,(R Z5554 u38 38),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6264,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u30 Z3195 30),(R Z6888 u70 70),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u108 Z601 108),(R Z5003 u38 38),(R (R Z7851 u110 110) u118 118),(R u108 Z601 108)⟩,⟨Z1492,(R Z5785 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2621 113),Z6470,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7035 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7232,(R u1 Z37 1)⟩,⟨(R u79 Z792 79),Z5185,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,(R Z6038 u70 70),Z1900,Z1900⟩,⟨(R u49 Z2917 49),Z6663,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R Z7485 u110 110),(R u65 Z237 65)⟩,⟨Z1235,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6160,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3080,Z6792,Z3080,Z3080⟩⟩,⟨⟨Z473,(R (R Z4782 u20 20) u84 84),(R Z7741 u40 40),Z473⟩,⟨Z1363,Z5642,Z1363,Z1363⟩,⟨(R u108 Z2498 108),Z6298,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3248 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z643,Z5047,Z643,Z643⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5827,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R Z2670 u20 20),(R Z6543 u40 40),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3399,Z7070,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7270 u118 118),Z88⟩,⟨(R Z888 u20 20),(R (R Z5220 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R Z6074 u40 40) u70 70),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6700 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,Z7604,(R u15 Z318 15)⟩,⟨Z1268,(R (R Z5303 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u108 Z2278 108),Z6194,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3113 108),(R Z6827 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4918,(R Z7781 u40 40),(R u106 Z503 106)⟩,⟨Z1395,(R (R Z5708 u38 38) u100 100),Z1395,Z1395⟩,⟨(R u113 Z2527 113),(R Z6342 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z6976 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z686,(R (R Z5067 u20 20) u84 84),Z686,Z686⟩,⟨(R u88 Z1649 88),Z5918,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2718 49),Z6568,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3489,Z7109,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R Z7300 u40 40),(R u65 Z129 65)⟩,⟨Z969,(R (R (R Z5237 u20 20) u84 84) u100 100),Z969,Z969⟩,⟨Z2029,(R Z6100 u70 70),Z2029,Z2029⟩,⟨(R u106 Z3001 106),(R (R Z6727 u70 70) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4213 u20 20) u84 84) u100 100),Z7649,(R (R Z377 u24 24) u40 40)⟩,⟨Z1297,Z5509,Z1297,Z1297⟩,⟨Z2341,(R Z6226 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R Z6859 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4936 u20 20) u84 84),(R Z7820 u40 40),(R u79 Z556 79)⟩,⟨Z1427,Z5751,Z1427,Z1427⟩,⟨(R u49 Z2549 49),(R Z6434 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R (R Z7012 u70 70) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5124,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5978,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3539,Z7144,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7184 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z5159 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,Z6020,Z1828,Z1828⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6640 u40 40) u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3795,(R Z7449 u110 110),Z194⟩,⟨(R u88 Z1156 88),(R (R Z5263 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),Z6140,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6761,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4764,(R Z7676 u118 118),(R u65 Z434 65)⟩,⟨Z1330,Z5562,Z1330,Z1330⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6272,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6894 u40 40) u70 70),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u108 Z607 108),Z5009,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1496 u94 94),(R Z5803 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2632 113),Z6482,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7043,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7237,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5189,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z6050 u70 70),Z1911,Z1911⟩,⟨(R u49 Z2927 49),(R Z6668 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3832,Z7569,(R Z269 u38 38)⟩,⟨Z1247,(R (R (R Z5281 u20 20) u38 38) u84 84),Z1247,Z1247⟩,⟨Z2189,Z6165,Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z6811 u40 40),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4859 u38 38) u100 100),(R Z7751 u40 40),(R Z483 u42 42)⟩,⟨Z1370,(R Z5654 u38 38),Z1370,Z1370⟩,⟨(R u49 Z2511 49),Z6310,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z6936 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5052,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5856,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2694 u100 100),Z6548,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3418,(R Z7080 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R (R Z7276 u40 40) u118 118),(R u1 Z92 1)⟩,⟨(R Z914 u84 84),(R (R Z5224 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1990,(R Z6080 u70 70),Z1990,Z1990⟩,⟨Z2978,Z6707,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R Z7617 u40 40),(R u79 Z331 79)⟩,⟨Z1285,(R (R Z5307 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u108 Z2287 108),Z6200,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3119,(R Z6841 u40 40),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4923 u20 20) u84 84),Z7795,(R u15 Z513 15)⟩,⟨Z1401,(R Z5717 u38 38),Z1401,Z1401⟩,⟨(R u113 Z2533 113),Z6348,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z6981 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z5071 u20 20) u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5946 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6579,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R Z7114 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3756,(R Z7355 u40 40),Z146⟩,⟨(R Z1046 u22 22),(R (R Z5243 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2064,Z6107,Z2064,Z2064⟩,⟨(R u106 Z3005 106),Z6731,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z386,(R (R (R Z4220 u20 20) u38 38) u84 84),(R Z7656 u110 110),Z386⟩,⟨(R u30 Z1301 30),Z5520,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2345 u110 110),Z6231,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6866 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4968,(R (R (R Z7828 u40 40) u110 110) u118 118),Z567⟩,⟨Z1436,(R (R Z5756 u38 38) u100 100),Z1436,Z1436⟩,⟨(R u113 Z2570 113),(R Z6442 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7018 u40 40) u70 70) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5129 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z6614 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3555,Z7151,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7218,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z5166,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6027,Z1871,Z1871⟩,⟨(R u88 Z2895 88),(R (R Z6647 u40 40) u118 118),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7454 u40 40),(R u1 Z201 1)⟩,⟨Z1181,(R (R Z5267 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2135,Z6146,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4771 u20 20) u84 84),(R Z7684 u110 110),(R u65 Z446 65)⟩,⟨(R Z1337 u94 94),(R Z5589 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2454,Z6282,Z2454,Z2454⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6900 u70 70),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z612,(R Z5024 u38 38),Z612,Z612⟩,⟨(R u30 Z1504 30),(R Z5808 u38 38),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2636 113),Z6492,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,Z7047,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R Z7255 u118 118),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5209 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,(R Z6062 u70 70),Z1920,Z1920⟩,⟨(R u113 Z2940 113),(R Z6690 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3848,Z7588,(R (R Z273 u22 22) u38 38)⟩,⟨Z1256,(R (R Z5287 u20 20) u84 84),Z1256,Z1256⟩,⟨(R Z2212 u44 44),Z6170,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6817,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),Z4894,(R Z7763 u110 110),(R u106 Z489 106)⟩,⟨Z1381,(R Z5671 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2516 49),Z6316,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3256 127),(R (R Z6964 u40 40) u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5058 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5872,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6558,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3437,Z7098,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7281 u118 118),(R u1 Z104 1)⟩,⟨Z943,(R (R Z5229 u20 20) u84 84),Z943,Z943⟩,⟨Z2006,(R (R Z6088 u70 70) u110 110),Z2006,Z2006⟩,⟨(R Z2989 u42 42),(R Z6712 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R Z7629 u110 110),(R u79 Z343 79)⟩,⟨(R u30 Z1289 30),(R (R Z5311 u20 20) u84 84),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2302,(R Z6208 u40 40),Z2302,Z2302⟩,⟨(R u63 Z3127 63),Z6847,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4927 u20 20) u84 84) u100 100),(R Z7804 u110 110),(R u15 Z524 15)⟩,⟨Z1410,(R Z5722 u38 38),Z1410,Z1410⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R Z6998 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z5104,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5959,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6588 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3505,Z7128,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,(R Z7380 u40 40),(R Z162 u20 20)⟩,⟨(R u86 Z1053 86),(R (R Z5247 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2072,Z6118,Z2072,Z2072⟩,⟨Z3009,Z6739,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4553 u38 38) u100 100),Z7661,(R u88 Z399 88)⟩,⟨(R u30 Z1305 30),(R Z5532 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2358,Z6242,Z2358,Z2358⟩,⟨Z3183,(R Z6878 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z582,Z4978,(R (R Z7832 u40 40) u118 118),Z582⟩,⟨Z1443,(R Z5763 u100 100),Z1443,Z1443⟩,⟨(R u113 Z2577 113),Z6454,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3320,(R (R Z7023 u70 70) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),(R Z5138 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5996,Z1787,Z1787⟩,⟨(R u127 Z2846 127),Z6620,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3575,(R (R Z7156 u40 40) u118 118),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,Z7162,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z5148 u38 38) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),Z6006,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,Z6627,Z2855,Z2855⟩⟩,⟨⟨Z178,Z3767,Z7424,Z178⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R Z5255 u20 20) u84 84),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨(R Z2081 u100 100),Z6131,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3019 63),Z6747,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4741 u100 100),(R Z7667 u40 40),(R u1 Z414 1)⟩,⟨Z1317,(R Z5550 u100 100),Z1317,Z1317⟩,⟨(R (R Z2373 u38 38) u42 42),Z6255,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3189,(R Z6883 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R Z591 u44 44),Z4990,(R Z7842 u118 118),(R Z591 u44 44)⟩,⟨(R u30 Z1452 30),(R Z5781 u100 100),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2597 49),Z6464,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7229,(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z5179,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1894 u38 38),(R Z6034 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2906 u118 118),(R Z6659 u110 110),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R (R Z7472 u40 40) u118 118),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2171 106),(R Z6156 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3071,(R Z6786 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4778 u20 20) u84 84),(R Z7737 u110 110),Z459⟩,⟨Z1343,Z5606,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6290,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),(R Z6911 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5035,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 Z1513 30),(R Z5815 u38 38),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2664,Z6539,Z2664,Z2664⟩,⟨Z3394,Z7056,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7265 u40 40),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5214 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1972 u70 70) u110 110),(R Z6070 u70 70),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u113 Z2953 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R Z7595 u118 118),(R u15 Z309 15)⟩,⟨Z1264,(R (R Z5299 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6184,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3109 108),Z6823,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4910,(R Z7768 u118 118),(R u106 Z500 106)⟩,⟨Z1392,Z5701,Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6336 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6972 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z678,(R (R (R Z5063 u20 20) u84 84) u100 100),Z678,Z678⟩,⟨(R u30 Z1618 30),Z5890,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2712 49),(R Z6564 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,(R Z7105 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7290 u118 118),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R (R Z5234 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2025,(R (R Z6096 u70 70) u118 118),Z2025,Z2025⟩,⟨Z2995,(R Z6721 u70 70),Z2995,Z2995⟩⟩,⟨⟨Z354,(R (R Z4199 u20 20) u84 84),Z7644,Z354⟩,⟨(R u30 Z1294 30),Z5460,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2321,(R Z6220 u110 110),Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z6855,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4933 u20 20) u84 84),(R Z7815 u118 118),(R u79 Z544 79)⟩,⟨Z1423,Z5739,Z1423,Z1423⟩,⟨(R u49 Z2546 49),(R Z6422 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5114,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5968,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6596 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,Z7136,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7170 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z5155 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z6015 u110 110),Z1817,Z1817⟩,⟨(R Z2880 u40 40),(R (R Z6637 u40 40) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3774,Z7433,(R (R Z191 u84 84) u100 100)⟩,⟨Z1148,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1148,Z1148⟩,⟨(R Z2104 u42 42),Z6136,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3030 63),Z6755,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4757,(R Z7672 u40 40),(R u1 Z423 1)⟩,⟨Z1324,(R Z5555 u38 38),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6268 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u30 Z3196 30),(R Z6889 u70 70),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u108 Z604 108),Z5004,(R Z7852 u118 118),(R u108 Z604 108)⟩,⟨Z1493,(R Z5786 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2622 113),Z6472,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R (R Z7036 u70 70) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7234 u110 110),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),Z5186,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,(R Z6040 u70 70),Z1901,Z1901⟩,⟨(R u49 Z2920 49),Z6664,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7486 u118 118),(R u65 Z238 65)⟩,⟨Z1236,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6162 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3082,Z6806,Z3082,Z3082⟩⟩,⟨⟨Z480,(R (R Z4783 u20 20) u84 84),Z7745,Z480⟩,⟨Z1364,Z5646,Z1364,Z1364⟩,⟨(R Z2504 u110 110),Z6300,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6916 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5049,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5828,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R Z2671 u20 20),(R Z6544 u40 40),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3699,(R Z7272 u40 40),(R u1 Z89 1)⟩,⟨(R Z889 u22 22),(R (R Z5221 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R Z6075 u40 40) u70 70),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨Z2961,(R Z6702 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3868,Z7611,(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5304 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6195,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3114 108),Z6828,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4919,(R Z7791 u110 110),(R u106 Z504 106)⟩,⟨Z1397,(R Z5713 u100 100),Z1397,Z1397⟩,⟨(R u113 Z2530 113),(R Z6344 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z6978 u70 70) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z5068 u20 20) u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u88 Z1650 88),Z5922,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),Z6570,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z7110,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,Z7331,(R u65 Z130 65)⟩,⟨Z1023,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1023,Z1023⟩,⟨Z2058,Z6102,Z2058,Z2058⟩,⟨Z3002,(R Z6728 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4215 u20 20) u84 84) u100 100),(R Z7650 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,Z5510,Z1298,Z1298⟩,⟨(R Z2342 u110 110),(R Z6227 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),Z6860,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4955,(R (R Z7821 u40 40) u118 118),(R u79 Z557 79)⟩,⟨Z1430,Z5752,Z1430,Z1430⟩,⟨(R u49 Z2550 49),(R Z6436 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),(R Z7013 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5126,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),Z5980,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2815 63),(R Z6602 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3542,Z7146,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7186 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z5160 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,(R Z6022 u118 118),Z1834,Z1834⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6644 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,Z7450,(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),(R (R Z5264 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R Z6142 u40 40),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),(R Z6762 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4767,Z7677,(R u65 Z437 65)⟩,⟨Z1334,Z5577,Z1334,Z1334⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6278 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6897 u70 70) u110 110),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u108 Z609 108),Z5010,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1497 u94 94),(R Z5805 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6486 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z7248,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5191,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z6052 u70 70),Z1912,Z1912⟩,⟨(R u49 Z2929 49),Z6670,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3842,(R Z7571 u40 40),(R (R Z270 u22 22) u38 38)⟩,⟨Z1248,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1248,Z1248⟩,⟨Z2204,Z6166,Z2204,Z2204⟩,⟨Z3093,Z6812,Z3093,Z3093⟩⟩,⟨⟨(R Z484 u42 42),(R Z4862 u100 100),(R (R Z7752 u40 40) u118 118),(R Z484 u42 42)⟩,⟨Z1371,Z5659,Z1371,Z1371⟩,⟨(R u49 Z2512 49),Z6311,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3253 127),(R (R Z6939 u40 40) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5053,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5863,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2695 u84 84),(R Z6554 u110 110),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3420,Z7081,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R Z7277 u40 40),(R u1 Z100 1)⟩,⟨Z917,(R (R (R Z5225 u20 20) u84 84) u100 100),Z917,Z917⟩,⟨(R Z2001 u40 40),(R (R Z6085 u70 70) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2986 u42 42),Z6708,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7620,(R u79 Z335 79)⟩,⟨Z1286,(R (R Z5308 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6202,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3124,(R Z6844 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4924 u20 20) u84 84),(R Z7796 u118 118),(R u15 Z517 15)⟩,⟨Z1404,(R Z5719 u38 38),Z1404,Z1404⟩,⟨(R u113 Z2534 113),Z6402,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z6992 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5072 u20 20) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5954 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,Z7115,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3758,(R Z7360 u118 118),Z150⟩,⟨(R Z1048 u22 22),(R (R Z5244 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2065,Z6108,Z2065,Z2065⟩,⟨Z3006,Z6735,Z3006,Z3006⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4231 u20 20) u84 84),Z7657,(R u88 Z389 88)⟩,⟨Z1302,(R Z5522 u100 100),Z1302,Z1302⟩,⟨Z2347,Z6232,Z2347,Z2347⟩,⟨Z3175,(R (R Z6867 u40 40) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z573,(R Z4970 u38 38),(R (R Z7829 u40 40) u110 110),Z573⟩,⟨Z1439,(R (R Z5757 u38 38) u100 100),Z1439,Z1439⟩,⟨(R u113 Z2571 113),(R Z6444 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3316,(R (R Z7019 u40 40) u70 70),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z747 79),Z5134,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5991,Z1770,Z1770⟩,⟨(R u127 Z2837 127),(R Z6615 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3557,(R Z7152 u40 40),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7220 u40 40),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z5167,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z6028,Z1885,Z1885⟩,⟨Z2902,(R Z6650 u40 40),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z206 1),Z3811,Z7458,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6147,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6777 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4772 u20 20) u84 84),(R Z7685 u118 118),(R u65 Z449 65)⟩,⟨Z1338,Z5597,Z1338,Z1338⟩,⟨Z2470,Z6284,Z2470,Z2470⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6905 u70 70),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z618,(R Z5025 u38 38),Z618,Z618⟩,⟨(R u30 Z1506 30),(R Z5810 u38 38),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2645,Z6534,Z2645,Z2645⟩,⟨Z3378,(R Z7049 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,Z7256,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5210 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,(R Z6063 u70 70),Z1922,Z1922⟩,⟨(R u113 Z2943 113),(R Z6691 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z3849,Z7589,Z300⟩,⟨Z1257,(R (R Z5288 u20 20) u84 84),Z1257,Z1257⟩,⟨(R Z2214 u44 44),Z6172,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6819,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z491,Z4897,(R (R Z7764 u110 110) u118 118),Z491⟩,⟨Z1382,(R Z5676 u38 38),Z1382,Z1382⟩,⟨(R u49 Z2517 49),Z6318,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3257 127),(R Z6965 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5059 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5874,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6559,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3439,(R Z7100 u40 40),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7282,(R u65 Z115 65)⟩,⟨Z960,(R (R Z5230 u20 20) u84 84),Z960,Z960⟩,⟨Z2007,(R Z6090 u70 70),Z2007,Z2007⟩,⟨(R Z2990 u42 42),(R Z6713 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4053 u20 20) u84 84),(R Z7630 u118 118),(R u79 Z344 79)⟩,⟨Z1290,(R (R Z5312 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2303,Z6210,Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6848,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4928 u20 20) u38 38) u84 84),(R Z7806 u118 118),(R u15 Z525 15)⟩,⟨Z1413,(R Z5723 u38 38),Z1413,Z1413⟩,⟨(R u49 Z2542 49),Z6414,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z5105 u100 100),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),Z6590,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3506,(R Z7130 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,(R (R Z7381 u40 40) u118 118),(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2077 u100 100),Z6120,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u106 Z3010 106),(R Z6741 u40 40),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4617 u38 38),(R Z7663 u110 110),(R Z401 u70 70)⟩,⟨(R u30 Z1306 30),(R Z5533 u38 38),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2364,Z6244,Z2364,Z2364⟩,⟨(R u30 Z3184 30),(R (R Z6879 u110 110) u118 118),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R Z587 u44 44),Z4980,(R Z7837 u110 110),(R Z587 u44 44)⟩,⟨(R Z1444 u84 84),(R Z5764 u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2593 u118 118),Z6456,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3321,(R Z7024 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R Z5139 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨(R u127 Z2847 127),(R Z6622 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3578,(R Z7157 u40 40),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,(R Z7167 u110 110),(R u1 Z6 1)⟩,⟨Z758,(R Z5151 u100 100),Z758,Z758⟩,⟨(R Z1813 u100 100),Z6007,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨(R Z188 u84 84),Z3769,Z7426,(R Z188 u84 84)⟩,⟨Z1129,(R (R Z5256 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z6132,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3023 63),Z6751,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4747,(R (R Z7669 u40 40) u110 110),(R u1 Z415 1)⟩,⟨Z1318,(R Z5551 u38 38),Z1318,Z1318⟩,⟨(R (R Z2374 u38 38) u42 42),Z6256,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3191,(R Z6884 u70 70),Z3191,Z3191⟩⟩,⟨⟨(R u108 Z595 108),Z5000,(R (R Z7849 u110 110) u118 118),(R u108 Z595 108)⟩,⟨Z1490,(R Z5782 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z6466 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R (R Z7033 u70 70) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7230,Z35⟩,⟨(R u79 Z790 79),Z5182,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1896 u38 38),(R Z6035 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,(R Z6660 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7473 u40 40),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5274 u20 20) u84 84) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2172 106),Z6158,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3073,Z6790,Z3073,Z3073⟩⟩,⟨⟨Z462,(R (R Z4780 u20 20) u84 84),(R Z7739 u118 118),Z462⟩,⟨Z1349,Z5607,Z1349,Z1349⟩,⟨(R (R Z2479 u40 40) u44 44),Z6291,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z6913 u70 70) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5044,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u30 Z1516 30),(R Z5816 u38 38),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2668,Z6540,Z2668,Z2668⟩,⟨Z3395,Z7058,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,Z7266,(R u65 Z71 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5218 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z6071 u70 70),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6698 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,Z7596,(R u15 Z314 15)⟩,⟨Z1265,(R (R Z5300 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6186,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6825 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4916,(R Z7779 u40 40),(R u106 Z501 106)⟩,⟨Z1393,Z5704,Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6338,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),(R Z6973 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z682,(R (R (R Z5064 u20 20) u38 38) u84 84),Z682,Z682⟩,⟨(R u30 Z1619 30),Z5914,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2713 49),Z6566,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,Z7106,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7291,(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R (R Z5235 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2027,(R Z6098 u70 70),Z2027,Z2027⟩,⟨(R u106 Z2997 106),(R Z6722 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z364,(R (R Z4209 u20 20) u84 84),(R Z7645 u40 40),Z364⟩,⟨(R u30 Z1295 30),Z5463,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2338,Z6222,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z6856 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4934 u20 20) u84 84),(R Z7817 u118 118),(R u79 Z550 79)⟩,⟨Z1424,Z5742,Z1424,Z1424⟩,⟨(R u49 Z2547 49),Z6426,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z7008 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5115,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),Z5970,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,Z6598,Z2806,Z2806⟩,⟨Z3525,(R Z7138 u40 40),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7171,(R u1 Z15 1)⟩,⟨(R u15 Z762 15),(R Z5156 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z6016 u110 110),Z1821,Z1821⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6638 u40 40) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3793,Z7444,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R (R Z5260 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),Z6138,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),(R Z6757 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4758 u100 100),(R Z7674 u110 110),(R u1 Z424 1)⟩,⟨Z1328,(R Z5556 u38 38),Z1328,Z1328⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6270,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u30 Z3197 30),(R Z6891 u70 70),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z605,Z5006,Z605,Z605⟩,⟨(R Z1494 u94 94),(R Z5788 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2623 113),(R Z6477 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7040,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7235,(R u1 Z39 1)⟩,⟨(R u79 Z794 79),Z5187,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,(R Z6042 u70 70),Z1905,Z1905⟩,⟨(R u49 Z2921 49),(R Z6666 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7488 u118 118),(R u65 Z239 65)⟩,⟨Z1239,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1239,Z1239⟩,⟨(R u106 Z2182 106),(R Z6163 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3084,Z6808,Z3084,Z3084⟩⟩,⟨⟨(R Z481 u42 42),Z4837,(R Z7746 u118 118),(R Z481 u42 42)⟩,⟨Z1366,Z5651,Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6302,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z6920 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5050,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5831,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2678,Z6546,Z2678,Z2678⟩,⟨Z3415,(R Z7075 u40 40),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3701,(R (R Z7274 u40 40) u110 110),(R u1 Z90 1)⟩,⟨(R u86 Z907 86),(R (R Z5222 u20 20) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1977,(R Z6078 u70 70),Z1977,Z1977⟩,⟨Z2965,(R Z6704 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z323,Z3874,(R Z7612 u40 40),Z323⟩,⟨Z1282,(R (R Z5305 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6196,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3116 108),Z6839,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4920,(R Z7793 u110 110),(R u106 Z505 106)⟩,⟨Z1398,(R Z5715 u100 100),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6346,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6979 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R (R Z5069 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1655 u94 94),(R Z5927 u40 40),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R Z7111 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3747,(R Z7336 u40 40),Z139⟩,⟨Z1037,(R (R Z5239 u20 20) u84 84),Z1037,Z1037⟩,⟨Z2059,Z6104,Z2059,Z2059⟩,⟨(R u106 Z3003 106),(R (R Z6729 u70 70) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4217 u20 20) u38 38) u84 84),Z7651,(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 Z1299 30),(R Z5512 u38 38),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2343 u110 110),(R Z6228 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R Z6863 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,Z4965,(R Z7822 u40 40),Z562⟩,⟨Z1432,(R (R Z5753 u38 38) u100 100),Z1432,Z1432⟩,⟨(R u49 Z2551 49),Z6438,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3298 127),(R Z7015 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),Z5982,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2820 63),Z6607,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3543,(R Z7148 u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7215,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z5161 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6024 u118 118),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2891,(R (R Z6645 u40 40) u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z199 1),Z3799,(R Z7451 u118 118),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),(R (R Z5265 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),(R Z6143 u40 40),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),Z6763,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4769 u20 20) u84 84),(R Z7682 u110 110),(R u65 Z440 65)⟩,⟨(R Z1335 u94 94),Z5583,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6279 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6898 u70 70),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z610 108),(R Z5019 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1501 30),(R Z5806 u38 38),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2634 113),(R Z6488 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z7045,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7250 u40 40),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5192,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z6054 u70 70),Z1918,Z1918⟩,⟨(R u49 Z2930 49),Z6671,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3845,Z7575,(R (R Z271 u22 22) u38 38)⟩,⟨Z1251,(R (R (R Z5283 u20 20) u38 38) u84 84),Z1251,Z1251⟩,⟨(R Z2210 u44 44),Z6167,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3094 u44 44),Z6815,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4864 u100 100),(R Z7753 u40 40),(R Z485 u42 42)⟩,⟨Z1375,Z5660,Z1375,Z1375⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R Z6943 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5055,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5867,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6555 u110 110),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3432,Z7095,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7279 u110 110),(R u1 Z102 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5226 u20 20) u38 38) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z6086 u70 70) u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2987,(R Z6710 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7622,(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5309 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2295,Z6204,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6845,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4925 u20 20) u84 84),(R Z7800 u40 40),(R u15 Z518 15)⟩,⟨Z1406,(R Z5720 u38 38),Z1406,Z1406⟩,⟨(R u113 Z2539 113),Z6404,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),(R (R Z6994 u40 40) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5094,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5956 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6586 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R Z7116 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3759,(R Z7363 u40 40),Z152⟩,⟨(R u86 Z1051 86),(R (R Z5245 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2070,Z6110,Z2070,Z2070⟩,⟨(R u106 Z3007 106),Z6736,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4245 u20 20) u84 84),(R Z7658 u118 118),(R u88 Z396 88)⟩,⟨Z1303,(R Z5523 u38 38),Z1303,Z1303⟩,⟨Z2351,Z6234,Z2351,Z2351⟩,⟨Z3177,(R Z6868 u40 40),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4975,(R (R Z7830 u40 40) u118 118),Z576⟩,⟨(R Z1441 u84 84),(R (R Z5759 u38 38) u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2575 113),Z6446,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5992,Z1783,Z1783⟩,⟨(R u127 Z2840 127),(R Z6616 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3559,(R (R Z7154 u40 40) u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7224,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z5168,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1887,(R Z6030 u70 70),Z1887,Z1887⟩,⟨(R u88 Z2903 88),(R Z6651 u40 40),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R Z7459 u118 118),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6148,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3061 127),Z6781,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4773 u20 20) u84 84),Z7686,(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),(R Z5599 u38 38),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6285 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z6907 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5027 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u30 Z1507 30),(R Z5811 u38 38),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2647,Z6535,Z2647,Z2647⟩,⟨Z3380,Z7050,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R Z7258 u40 40),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5211 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z6064 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z6692 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R Z7590 u40 40),(R u15 Z302 15)⟩,⟨Z1259,(R (R Z5289 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u108 Z2217 108),Z6174,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6820,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4900,(R Z7765 u110 110),(R u106 Z492 106)⟩,⟨Z1388,(R Z5677 u38 38),Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R Z6322 u40 40),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z6967 u70 70) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R (R Z5060 u20 20) u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5879 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6560,Z2700,Z2700⟩,⟨Z3445,Z7101,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R Z7287 u110 110),(R u65 Z116 65)⟩,⟨Z962,(R (R Z5231 u20 20) u84 84),Z962,Z962⟩,⟨Z2009,(R Z6092 u70 70),Z2009,Z2009⟩,⟨(R Z2991 u42 42),(R Z6714 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4055 u20 20) u84 84),Z7631,(R u79 Z346 79)⟩,⟨Z1291,(R Z5422 u38 38),Z1291,Z1291⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨(R u63 Z3138 63),(R Z6849 u40 40),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4929 u20 20) u84 84),Z7807,(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),(R Z5724 u38 38),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2543 49),Z6416,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R Z7000 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R Z5106 u38 38),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6592,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3517,(R Z7133 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R (R Z7393 u110 110) u118 118),(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),(R (R (R Z5249 u20 20) u38 38) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2078 u100 100),Z6122,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u106 Z3011 106),(R Z6744 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z406,Z4733,Z7664,Z406⟩,⟨(R u30 Z1307 30),Z5538,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6246,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,(R Z6880 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R Z588 u44 44),(R Z4982 u38 38),(R (R Z7838 u110 110) u118 118),(R Z588 u44 44)⟩,⟨(R Z1445 u84 84),(R Z5767 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2594,Z6458,Z2594,Z2594⟩,⟨Z3322,(R (R Z7025 u70 70) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z752 79),Z5144,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z6000,Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z6623 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3579,(R Z7159 u110 110),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37236 ok37236)
