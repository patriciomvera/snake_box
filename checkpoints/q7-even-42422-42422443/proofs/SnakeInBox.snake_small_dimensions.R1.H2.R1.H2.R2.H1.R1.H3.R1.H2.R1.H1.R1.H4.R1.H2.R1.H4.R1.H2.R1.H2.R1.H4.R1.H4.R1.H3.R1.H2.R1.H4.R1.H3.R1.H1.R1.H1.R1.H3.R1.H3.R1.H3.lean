import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 115455969394770) (lf 57349)) (node (lf 11745452171) (lf 112155286732840) (lf 11745452171) (lf 11745452171)) (node (lf 14698569875) (lf 9298140910026889052236) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 11140382740) (lf 16712114405) (lf 16712114405))) (node (node (lf 13490004103) (lf 107214061076526) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407757334) (lf 1116988373152989230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057741) (lf 860288694903832612) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389566573) (lf 801730899531415588) (lf 8389566573) (lf 8389566573))) (node (node (lf 5570207763) (lf 1116999922857476160) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 1080973869248479284) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 14764728412) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 120957419880486) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 8264925050528321617936) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 7527172407557188288576) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 882782497342128140) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 7453376426261984362564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 1080966172666970152) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 9150593986731289870426) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 101160975794196) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 112163272884276) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 8265042160611307880494) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1004418176765280294) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 7748524313849688014884) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 1117002671837872200) (lf 1499287) (lf 1499287)) (node (lf 13490495621) (lf 1135024762163740724) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 134155384815724) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 11409227818) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 8043600150440423374864) (lf 15101075617) (lf 15101075617)) (node (lf 8634058123378647646346) (lf 8043708263219759530048) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 7453232280287582666764) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 945863681135755332) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 32439284441139) (lf 1117002666804314152) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 105012488142856) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 111056580591636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973579) (lf 864793393975787578) (lf 1140973579) (lf 1140973579)) (node (lf 138001260109979) (lf 9150593962542034059310) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709958095008) (lf 1099000916571226162) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958079) (lf 1044925280483475492) (lf 1958079) (lf 1958079))) (node (node (lf 483355) (lf 1008923977362178134) (lf 483355) (lf 483355)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 91268592222216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 9002920932959310135346) (lf 3227943) (lf 3227943))) (node (node (lf 10773348927598900822020) (lf 9150449830861283524624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 9298167925027583557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 107761535320076) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 134153707094086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 102265520603176) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 1135026961187029032) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 122606686879764) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332443) (lf 127550597431316) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035172900632860393480) (lf 918839882200645667) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1024053) (lf 1008908577555300404) (lf 1024053) (lf 1024053)) (node (lf 1925351) (lf 14966898758) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 801731999043043366) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 900799095143464976) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 7896071256936496496698) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465828) (lf 891787500258377736) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 7453367412465659838520) (lf 3162419) (lf 3162419))) (node (node (lf 22542605918217) (lf 9150666003643397701648) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 8855419050058031251528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 9396125708) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408225) (lf 1044946171472969802) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 90119) (lf 3309933) (lf 1099005860212703320) (lf 90119)) (node (lf 15771984011) (lf 123151745187880) (lf 15771984011) (lf 15771984011)) (node (lf 16443482323) (lf 9150666036628746534988) (lf 16443482323) (lf 16443482323)) (node (lf 8121147495) (lf 801734195516096532) (lf 8121147495) (lf 8121147495))) (node (node (lf 900799099506311300) (lf 963877534318641198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 8855256906177794457646) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861196) (lf 14966620196) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245789) (lf 101166076067876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 963882476215304244) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1564780) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1044926379995103270) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 837748699420852240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 8265042170506912530496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 1044912086343385100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 891820485607211076) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 918839882200645672) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 9298276025712291807322) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393817) (lf 13153894420) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1140957195) (lf 119859854393396) (lf 1140957195) (lf 1140957195)) (node (lf 66524279119913) (lf 7600977388355065577518) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 111061680865316) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 927853686511222860) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1135026961187029044) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 630578721870413832) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 134151828045866) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 7527109330774125920272) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 9298086860234290741312) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791)) (node (lf 3408207) (lf 8560280149878373056580) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074084997) (lf 89619861667856) (lf 11074084997) (lf 11074084997)) (node (lf 133603213598867) (lf 1008918473160097832) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054346977352) (lf 860280996711710732) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141303956283625) (lf 720916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 918841538850160698) (lf 5301985295) (lf 5301985295)) (node (lf 1126004372998078618) (lf 837769590141796404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 1044940129259290680) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1044925280752042020) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 9298059833138968330294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 801715506368626696) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457321) (lf 127555295051826) (lf 3457321) (lf 3457321))) (node (node (lf 30239724199943) (lf 8855337954478412857360) (lf 30239724199943) (lf 30239724199943)) (node (lf 990904631520952460) (lf 7600977402648716738632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 7453376395475658784780) (lf 7852679219) (lf 7852679219)) (node (lf 3277145) (lf 1044943972449714246) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208417415) (lf 107215269134376) (lf 11208417415) (lf 11208417415)) (node (lf 7852204085) (lf 1117024657037197352) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029675210) (lf 107764957872148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 7231871364596804927524) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784712) (lf 927847087293972544) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516151) (lf 900825483422728244) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 13557555274) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 7231952430489609371686) (lf 17248952513) (lf 17248952513))) (node (node (lf 516111) (lf 981863889644093456) (lf 516111) (lf 516111)) (node (lf 12101532535098123517960) (lf 9150449853951027707962) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117024664621449416) (lf 115457848393736) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326259) (lf 108863999754296) (lf 3326259) (lf 3326259))) (node (node (lf 57727112241161) (lf 819750793317302312) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 76973062422540) (lf 66528306044981) (lf 66528306044981)) (node (lf 3514795) (lf 134154512400466) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 1400973) (lf 864791188308672552) (lf 1400973) (lf 1400973)) (node (lf 14765670596) (lf 9298276019115222040654) (lf 14765670596) (lf 14765670596)) (node (lf 7986667575) (lf 882803388063301652) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 102265520603188) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 8264979110216524578862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 90167202013220) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 9002839860469435924516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 945853788618670227) (lf 963880282359513160) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1613893) (lf 1117004865827602484) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 16375513183) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 101166478721066) (lf 3440913) (lf 3440913))) (node (node (lf 794657) (lf 963849490866274320) (lf 794657) (lf 794657)) (node (lf 113813212455051) (lf 7600977398250670227520) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314358860) (lf 7231862344203410636812) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211591) (lf 909834884116725828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 1433745) (lf 1008911876090232872) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 9298276037806919712880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 1098986069003108372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940491) (lf 131952334995508) (lf 9731940491) (lf 9731940491)) (node (lf 136902151184567) (lf 8855355985369596788782) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 891817741525762098) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 11006574628) (lf 2056439) (lf 2056439))) (node (node (lf 12416458889) (lf 1008918479804039244) (lf 12416458889) (lf 12416458889)) (node (lf 98531217821735768226848834) (lf 1117024657037197364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 891787497707831304) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 107764085456946) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 9297996761853464100880) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 9150548936441364922432) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 801717705391882252) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 1098986069003436100) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221798021) (lf 864780748316999696) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376418857106) (lf 963883575726948392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961290) (lf 12818939916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 16375513108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892722831) (lf 981886984287633466) (lf 13892722831) (lf 13892722831)) (node (lf 532539) (lf 963870381587218484) (lf 532539) (lf 532539)) (node (lf 942183) (lf 13154902084) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 7453250308979743342630) (lf 8658034753) (lf 8658034753))) (node (node (lf 981886983751221386) (lf 1135030264486920288) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964805) (lf 9150503894947532996662) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 7453367386077380771848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260715) (lf 945853785531105330) (lf 3260715) (lf 3260715))) (node (node (lf 88859811120685952352403462) (lf 8265060158517142978576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435743043599) (lf 9150503904843137646664) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 891789699281633292) (lf 16443662547) (lf 16443662547)) (node (lf 3473755) (lf 120959835799626) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293831) (lf 123156241842216) (lf 22541129293831) (lf 22541129293831)) (node (lf 3557072917) (lf 837765192095268910) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956382669815962) (lf 778260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 747687704002871332) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 981890282822516800) (lf 9731940489) (lf 9731940489)) (node (lf 1564855) (lf 981890277923356724) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 14093533247) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 1134986279256391696) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 9298059835337991585850) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 9127690248) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 12348751928) (lf 3277113) (lf 3277113))) (node (node (lf 57728185999369) (lf 981880382318559272) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668972421186) (lf 9298276015816687157320) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 747687700647411732) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3228003) (lf 16375513176) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 1135007169977434152) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376365252) (lf 9150593984532266614870) (lf 16376365252) (lf 16376365252)) (node (lf 16712130743) (lf 97862440861716) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 107215269134388) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 9150449847353957941294) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1004410480183771174) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 8560172045895129923620) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 1008916280780783688) (lf 3691175955) (lf 3691175955)) (node (lf 11953940559313576148996) (lf 1135020364117164084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 7248478271) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 882798992701292586) (lf 3178773) (lf 3178773))) (node (node (lf 1319057) (lf 1116971880478572560) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 8855355995265201438784) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 8560027917512914272268) (lf 7584211023) (lf 7584211023)) (node (lf 3424585) (lf 127556503011396) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 918844280247222312) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951382) (lf 1004411577682149384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 108858899480596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13758505101) (lf 138551552344116) (lf 13758505101) (lf 13758505101)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 945860937054306354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 134151425392676) (lf 2023663) (lf 2023663))) (node (node (lf 12349259912) (lf 1008919579315667022) (lf 12349259912) (lf 12349259912)) (node (lf 98531217821735768159698950) (lf 9297996782744185028662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 6567779555349635563528) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260709) (lf 9002893911361545863218) (lf 3260709) (lf 3260709))) (node (node (lf 10773132748219717271556) (lf 7896071233846752313360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124504285601103884) (lf 9150566950839874437184) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200706664) (lf 101164465455116) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277139) (lf 13288276038) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 963877532305375248) (lf 4764803079) (lf 4764803079)) (node (lf 3557187621) (lf 1117010363385823272) (lf 3557187621) (lf 3557187621)) (node (lf 121510733439179) (lf 105012756578316) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 127550328864788) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 1024059) (lf 864793387331960884) (lf 1024059) (lf 1024059)) (node (lf 1925349) (lf 107764958199876) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9002776811174164250662) (lf 17249050873) (lf 17249050873))) (node (node (lf 6241296397) (lf 79168327188496) (lf 6241296397) (lf 6241296397)) (node (lf 48933166964745) (lf 9298276005921082507318) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 882780301003620360) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440943) (lf 1098976173398622258) (lf 3440943) (lf 3440943))) (node (node (lf 1035927981531652258) (lf 9150566924451595370512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 8043744296414825070664) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 115458116829196) (lf 16846315731) (lf 16846315731)) (node (lf 3277149) (lf 945866979670638666) (lf 3277149) (lf 3277149)))) (node (node (node (lf 79791760605864921497911300) (lf 138546786926627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 927837185984856110) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 134153237331988) (lf 6510321755) (lf 6510321755)) (node (lf 9298289549712696230074) (lf 7231925407792333471780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 1008911876090257472) (lf 1204243) (lf 1204243)) (node (lf 12953526433) (lf 1135012667535654964) (lf 12953526433) (lf 12953526433)) (node (lf 7852597349) (lf 1564760) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 111061815083046) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 7527055287578597376016) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 9298077849736501100602) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250187) (lf 8560280116893024223240) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 134152767569976) (lf 3440961) (lf 3440961))) (node (node (lf 10994736881380318601250) (lf 100059182432296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 16712114419) (lf 90165859352596) (lf 16712114419) (lf 16712114419)) (node (lf 3178857) (lf 15570141288) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 1098993765584830546) (lf 90117)) (node (lf 15772016811) (lf 113254932578344) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 8855446073854818779212) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 91265370996756) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731907717) (lf 837765199141748782) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 1135002771930906670) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 1004411579561197604) (lf 6510321741) (lf 6510321741)) (node (lf 8389566557) (lf 8560090981101837107236) (lf 8389566557) (lf 8389566557))) (node (node (lf 5570224147) (lf 1135012667535654947) (lf 5570224147) (lf 5570224147)) (node (lf 581699) (lf 1117002666804314164) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 14967079004) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 8855220860888101011472) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 7600959383852160712768) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 909804095509004300) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 11745452175) (lf 1116994970222805032) (lf 11745452175) (lf 11745452175)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 1044936275599491092) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 113262784528436) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 8855337970971087274030) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 122606687289382) (lf 778331) (lf 778331)) (node (lf 974959) (lf 891802892078989348) (lf 974959) (lf 974959))) (node (node (lf 1761431) (lf 1135017065582231587) (lf 1761431) (lf 1761431)) (node (lf 15369609413) (lf 1008926169741606964) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 120957688315946) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 8265069192104676802624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 91268860657676) (lf 16175194319) (lf 16175194319)) (node (lf 3391821) (lf 990899676335767620) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1135017065582231592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882121) (lf 1098983321566609416) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554793) (lf 111057922768916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140973575) (lf 878307492936286266) (lf 1140973575) (lf 1140973575)) (node (lf 138001260044443) (lf 9298167915131978907694) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 1004411580903374904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 90167201955876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 745499) (lf 1080981571400237142) (lf 745499) (lf 745499)) (node (lf 127008023109831) (lf 9298023804341949300790) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 747672310840082440) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 115460666966066) (lf 3309863) (lf 3309863))) (node (node (lf 125355399856260) (lf 9298023783451228373008) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027460) (lf 9150666030031676768320) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986913395) (lf 7748515293456293724172) (lf 7986913395) (lf 7986913395)) (node (lf 3473751) (lf 945864780647383110) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355786375) (lf 105557411561507) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 1080987063388209192) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 105014769303572) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 1099005860212703252) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035172900632860393480) (lf 918839888039215168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1423205656265441332) (lf 1080966172666970164) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 8117369124431514189862) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 918813493921382416) (lf 221207) (lf 221207)) (node (lf 57730333745161) (lf 8043645209526441345082) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 111059801817096) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 107764488110136) (lf 3227955) (lf 3227955))) (node (node (lf 57727112241189) (lf 9298239956233342550032) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 9150566955237920948296) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159669) (lf 134149814779916) (lf 66528306159669) (lf 66528306159669)) (node (lf 3440993) (lf 14093582418) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3342701) (lf 134148204101720) (lf 155655)) (node (lf 129205167022219) (lf 131948911951912) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443400389) (lf 9150548944137946316878) (lf 16443400389) (lf 16443400389)) (node (lf 8121147479) (lf 11408850964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 1008913530592428078) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 9150404811357684154414) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 990896932388569124) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 828752497295687716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013756563) (lf 918844286085726280) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 981896874993221684) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 884831) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 990883184735125542) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 864770297587728400) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 8855337980866691924032) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 76973061865484) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293509) (lf 111063828348996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 927847081589604392) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151174) (lf 9150666047623862812768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295513) (lf 107758045659156) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140957189) (lf 123151745187875) (lf 1140957189) (lf 1140957189)) (node (lf 66524816023593) (lf 7896125293534955274286) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7748542328248197529636) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 963882483530252364) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 1080987063388209204) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 738665108095533064) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 101167015591986) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 8043618164838932889616) (lf 1351843) (lf 1351843)) (node (lf 59929625469003) (lf 8043744292016778559552) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 93467883945996) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 990899677409542212) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221568645) (lf 89619861766160) (lf 13221568645) (lf 13221568645)) (node (lf 837769598262853778) (lf 1080976068271767592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510664) (lf 860285394758287372) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283577) (lf 14764703764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 927843788759089210) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998013082) (lf 864791188308672564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 105015709368376) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 9003056033251550101540) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 7600977392753112088630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 101164197019656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506473) (lf 11946262578) (lf 3506473) (lf 3506473))) (node (node (lf 88859811120685952419553314) (lf 9150485859658302554128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120960037978252) (lf 7896125307828606435400) (lf 120960037978252) (lf 120960037978252)) (node (lf 7718199347) (lf 108861046964236) (lf 7718199347) (lf 7718199347)) (node (lf 3342681) (lf 1098987168515063878) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13355901063) (lf 109964249595944) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 1135039055815114792) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 122608834625556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 7305658340891777351716) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971768328) (lf 927848738507571264) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516143) (lf 918839882200645684) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 13556768842) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 101166210285606) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 1008885487810969616) (lf 778255) (lf 778255)) (node (lf 128106595147973) (lf 9298023806540972556346) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 9127526408) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 111063023042616) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 864786790262095912) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026216531) (lf 9298167929425630068808) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 1098955282677694476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539297) (lf 14764703832) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351821) (lf 900819985864507432) (lf 1351821) (lf 1351821)) (node (lf 16376365266) (lf 8265123247394833252438) (lf 16376365266) (lf 16376365266)) (node (lf 16712130803) (lf 891810587452260372) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 107214866432052) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 9297996778346138517550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 1098983323445657636) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946140) (lf 7453367401470543560740) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3556941843) (lf 963880284506996808) (lf 3556941843) (lf 3556941843)) (node (lf 11953940561512800755778) (lf 1135019264605519924) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547813) (lf 16376389748) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 7453367404769078444074) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 981863889644191760) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 7896125303430559924288) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 115461874925636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1974447) (lf 1080969471201902632) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 738665112055087112) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 13288128532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 112709673787531) (lf 136350381572148) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622839) (lf 9150503890549486485550) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800609) (lf 1004411580500721714) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056431) (lf 120957285662756) (lf 2056431) (lf 2056431))) (node (node (lf 101165808402568) (lf 1080976073842098252) (lf 101165808402568) (lf 101165808402568)) (node (lf 98530627489893313900199942) (lf 1135039055815114804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 9126969352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 882803389405626418) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 7379562399781945344016) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 9298122889031309770816) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 8560090967907697573900) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 111063962566726) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 1135020364117164072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 9396019212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 1044950569250865172) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 1008908582051905594) (lf 11745222795) (lf 11745222795)) (node (lf 8389140539) (lf 1008906378532012084) (lf 8389140539) (lf 8389140539)) (node (lf 942187) (lf 13154115652) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 93469628776486) (lf 8657969249) (lf 8657969249))) (node (node (lf 6241394709) (lf 1117024662070427760) (lf 6241394709) (lf 6241394709)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 107761266884616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309867) (lf 990889780731117618) (lf 3309867) (lf 3309867))) (node (node (lf 100617059360903) (lf 9150503874056812068880) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322848423038629232654) (lf 9298077857433082495048) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662515) (lf 111060070252556) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 127556905664586) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541129293829) (lf 131952334995496) (lf 22541129293829) (lf 22541129293829)) (node (lf 7852171301) (lf 864786790262145070) (lf 7852171301) (lf 7852171301)) (node (lf 1810525) (lf 1826836) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 747687705345048612) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 981891934036115520) (lf 10805715085) (lf 10805715085)) (node (lf 1564847) (lf 1008911876090232884) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 14094426194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560172046994641551398) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 783705503489703952) (lf 1319055) (lf 1319055)) (node (lf 127556839325892) (lf 7896125300132025040954) (lf 127556839325892) (lf 127556839325892)) (node (lf 7181262891) (lf 134149546344456) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 120958627840056) (lf 3277117) (lf 3277117))) (node (node (lf 10920940896786378440712) (lf 1008901980485435432) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12470404365078690807826) (lf 7896134317226884448332) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 882795691481792532) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3260771) (lf 127558113624156) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 864793387331960872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1044932977064558612) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 109955995041827) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813353) (lf 9298023799943902789678) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 1004411579695415334) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056887) (lf 882795694166409252) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1080973869248479267) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 981902372551442484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 134153237332056) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 108863060230186) (lf 3277077) (lf 3277077))) (node (node (lf 1581217) (lf 1134986279256490000) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 9150503900445091135552) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 738667311950757900) (lf 7584210991) (lf 7584210991)) (node (lf 3457353) (lf 13154222148) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 16174817425) (lf 963880277192015912) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553853078) (lf 12818907144) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 1098987168514752532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13758472325) (lf 837769597188259894) (lf 13758472325) (lf 13758472325)) (node (lf 3959840811) (lf 9298122879135705120814) (lf 3959840811) (lf 3959840811)) (node (lf 12987084341976450695200) (lf 105015306551346) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 945846088949710884) (lf 2023647) (lf 2023647))) (node (node (lf 101165808402568) (lf 1117005970372755534) (lf 101165808402568) (lf 101165808402568)) (node (lf 118211393167559) (lf 7379562420672666271798) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 7305649318299359805448) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927599102173218) (lf 8043645186436697161744) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121509793849541) (lf 9298140903429819285568) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 8560117989505461846028) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 120959567364166) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 4765048839) (lf 4765048839)) (node (lf 3557187605) (lf 1135024762163740712) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139091) (lf 1098983321835044876) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 7248478228) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 900825483422728227) (lf 13892968591) (lf 13892968591)) (node (lf 532533) (lf 900822184887795764) (lf 532533) (lf 532533)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 7231925408891845099558) (lf 17249050865) (lf 17249050865))) (node (node (lf 761877) (lf 819734300642836496) (lf 761877) (lf 761877)) (node (lf 57729259986953) (lf 7379562422871689527354) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 108860778528776) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 8560280139982768406578) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583015338118) (lf 8855446040869469945872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 8855401035659521736776) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 9395961868) (lf 16846315699) (lf 16846315699)) (node (lf 3293533) (lf 9002956974950468698186) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9740205152082650513412) (lf 138549404860456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772796967) (lf 963865983540690990) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 134155384815636) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 7305712384087305895972) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 1008913531800387648) (lf 1543675923) (lf 1543675923)) (node (lf 17248559289) (lf 918844280247222324) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 778328) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 909818391442309158) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 7600842263873569800208) (lf 1269903) (lf 1269903)) (node (lf 127556839325832) (lf 9150593969139103825978) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250155) (lf 738667307118788620) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 1044936275599753272) (lf 3473729) (lf 3473729))) (node (node (lf 10994736874783047434250) (lf 102258474123304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309215443) (lf 8855401037858544992332) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 1044925280483049492) (lf 16980549875) (lf 16980549875)) (node (lf 3211625) (lf 134155988795496) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 1044956066809086040) (lf 155653)) (node (lf 12550758539) (lf 117653515960360) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 9150593979034708475980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1044926379994693652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13490004101) (lf 878307492130979886) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957911) (lf 7527091332868290822190) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 12819136548) (lf 8389402717) (lf 8389402717)) (node (lf 8389501021) (lf 9002812838871671652388) (lf 8389501021) (lf 8389501021))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 1135017065582231604) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 15570108511) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 11140956198) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 9150368766067990708240) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 7896107289032050409536) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722662989) (lf 9395404812) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195205) (lf 891820484265033796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 1135009369000722472) (lf 16040452267) (lf 16040452267)) (node (lf 65426915254295) (lf 9150666044325327929434) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150697582724241866934) (lf 891820483057057812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 117660831105076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953542185) (lf 9150485876150976970798) (lf 35737953542185) (lf 35737953542185)) (node (lf 778327) (lf 1099000915765919782) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 891802893421166628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 1135017065582231619) (lf 12282159251) (lf 12282159251)) (node (lf 13758931077) (lf 1080983764853276724) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 127554758180906) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 8855365002464456196160) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 8560036924712169029644) (lf 16175194287) (lf 16175194287)) (node (lf 3490125) (lf 1044942872669519940) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 109964249595939) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 927853678659469352) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769417) (lf 1099000913752653832) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554745) (lf 1098989367538040852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 900822190994817082) (lf 3154255887) (lf 3154255887)) (node (lf 855786745484361882) (lf 9150666020136072118318) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 12819300408) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 1098968476817227812) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1117010366271782998) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 7527172402059630149686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500509225) (lf 93467615510536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 11946098738) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 7896107262643771342864) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 9298239982621621616704) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255348851) (lf 882782498684698636) (lf 8255348851) (lf 8255348851)) (node (lf 3178841) (lf 108858899628102) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208351879) (lf 105564055535656) (lf 11208351879) (lf 11208351879)) (node (lf 3825639461) (lf 1117015860944044072) (lf 3825639461) (lf 3825639461)) (node (lf 120410684874907) (lf 105015306240020) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 6272640672762163413028) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224988445433233416) (lf 918839882200670272) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 532543) (lf 1116994970222805044) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 122608834773062) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 801732000385220646) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 927820693310341136) (lf 221199) (lf 221199)) (node (lf 12101532526851584983048) (lf 8265006138411358617658) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117020816129425608) (lf 909801897425715208) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277107) (lf 8560172056890246201400) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174537) (lf 9298275985030361579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 9298140907827865796680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 945832894810177548) (lf 68727597867109) (lf 68727597867109)) (node (lf 3473761) (lf 127557442535506) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 1044956067077619804) (lf 155659)) (node (lf 8633913991695749628042) (lf 136347495333928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482309) (lf 9150593980134220103758) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 93464394285076) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 1135002774548742190) (lf 2885787659) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977997) (lf 1044940127917113380) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 8560118002699601379364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161240211) (lf 918844288233209928) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 1008918473160097844) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1826924) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 1044926380263669798) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 900799095143563280) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 9150485886046581620800) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 6125057699778824273932) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 963875879145439272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 9298240000213807661152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926621122649) (lf 1044942872669356052) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5167521805) (lf 123156241842228) (lf 5167521805) (lf 5167521805)) (node (lf 11511308765289750364200) (lf 8043699246124900122670) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827031) (lf 1099000916034355242) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 909817291930681380) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 981896882039767116) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 1117015860944044084) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 747672307484491784) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 8560118010396182773810) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 8264979093723850162192) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 8265105220901695832128) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 7231925394598193938444) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 1044942872938086468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 107212047810576) (lf 11074117765) (lf 11074117765)) (node (lf 1089973376620322978) (lf 1117004865827602472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 15570108436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956871) (lf 963872585778118714) (lf 9731956871) (lf 9731956871)) (node (lf 9224227823600260169882) (lf 900819985864507444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 1098983324787834936) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1098968476817391652) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1117015863829921888) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 8265060179407863906358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487591464) (lf 828737104132898824) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162411) (lf 134152364916786) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 9298059812248247402512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8265060189303468556360) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 891789697939456012) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 115462277578826) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 112161125400616) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 1135043453861691432) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 111063492804628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 91270471270436) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956877) (lf 963875884313002048) (lf 9731956877) (lf 9731956877)) (node (lf 1581247) (lf 927847081589604404) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1044946177043005514) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 828753598149492774) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 1080943082922639376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514274869385) (lf 7527172404258653405242) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 120955406614536) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 909828287046959160) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 900815587817930792) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618214931) (lf 9150666034429723279432) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389300) (lf 8560280119092047478796) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3162467) (lf 15570108504) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 11409850508) (lf 1008906378532012072) (lf 11409850508) (lf 11409850508)) (node (lf 16376283332) (lf 9150566962934502342742) (lf 16376283332) (lf 16376283332)) (node (lf 16712130791) (lf 909824986230177812) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 105557411659811) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 1004400584578973734) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 107763145932836) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1243022085866012676) (lf 981894683016511560) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11953832472922519257092) (lf 1008919572671742004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369543845) (lf 1099000918718709842) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 107763548586026) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 1008885487811067920) (lf 6509830161) (lf 6509830161)) (node (lf 120410282221707) (lf 8043699256020504772672) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 7453223273088327909388) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 13154058308) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 1581201) (lf 1116998268757737512) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951430) (lf 1004393985495842824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66527500640313) (lf 945864778902454292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13758472331) (lf 136352529055796) (lf 13758472331) (lf 13758472331)) (node (lf 16711688377) (lf 9150512897748741242926) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695256) (lf 12819251250) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 127554355527716) (lf 2056415) (lf 2056415))) (node (node (lf 10738647176) (lf 1117004870861127756) (lf 10738647176) (lf 10738647176)) (node (lf 98531217785703672605851654) (lf 1135043453861691444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 74772696432648) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 8560172053591711318066) (lf 3195173) (lf 3195173))) (node (node (lf 29139809902597) (lf 7527136352371890192400) (lf 29139809902597) (lf 29139809902597)) (node (lf 59929625468941) (lf 8265123235300205346880) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723052) (lf 7231952416195958210572) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195219) (lf 909835983628353606) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1543577607) (lf 918823943845543952) (lf 1543577607) (lf 1543577607)) (node (lf 3825639475) (lf 1008923970718318632) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357961242) (lf 14966423564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 1098993765584617492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 1008913531397734458) (lf 13892706443) (lf 13892706443)) (node (lf 483381) (lf 1080963973643681844) (lf 483381) (lf 483381)) (node (lf 106994141370981130044981282) (lf 14966882372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 8117333095634495160358) (lf 8657969217) (lf 8657969217))) (node (node (lf 761889) (lf 1135043458626453624) (lf 761889) (lf 761889)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 882780299661443080) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326251) (lf 1044932977064869938) (lf 3326251) (lf 3326251))) (node (node (lf 127005875364007) (lf 8265069165716397735952) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 8855365006862502707272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 7748542315054057996300) (lf 16577880275) (lf 16577880275)) (node (lf 3539291) (lf 13556875338) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926016521) (lf 136347495235619) (lf 40134926016521) (lf 40134926016521)) (node (lf 7852171285) (lf 900815587817979950) (lf 7852171285) (lf 7852171285)) (node (lf 53332555817037) (lf 127556167467028) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 93469494558756) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805715081) (lf 1008911876090232867) (lf 10805715081) (lf 10805715081)) (node (lf 1581121) (lf 1080969471201902644) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 14093639762) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 882796793678037030) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 7084333429808762830864) (lf 1564833) (lf 1564833)) (node (lf 110514207752328) (lf 8855355991966666555450) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943819) (lf 945830694444744712) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))) (node (node (lf 10920940896786378424328) (lf 1116988373152940072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12470512451469747699730) (lf 8265069198701746569292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 891802890870751252) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3309923) (lf 14764834908) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 900822184887795752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 9150666042126304673878) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 97863783038996) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 109955995164724) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 7527172397661583638574) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353229) (lf 12819152934) (lf 16980353229) (lf 16980353229)) (node (lf 1056879) (lf 9002893903664964468772) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 1080973869248479299) (lf 1237139) (lf 1237139)) (node (lf 13758963909) (lf 1008923970718318644) (lf 13758963909) (lf 13758963909)) (node (lf 7449927751) (lf 127556167499880) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 111062083518506) (lf 3293461) (lf 3293461))) (node (node (lf 1843361) (lf 7084369458605781860368) (lf 1843361) (lf 1843361)) (node (lf 8043708269824413548682) (lf 9298077853035035983936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 6789149493632830849036) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 134153572876356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 131954281660560) (lf 1008916274136809512) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 9127583752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 13556596756) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 918813498284261508) (lf 864791194952532022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816351084699) (lf 9150566940944269787182) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 990896933328093234) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 9002956954059747770404) (lf 2023615) (lf 2023615))) (node (node (lf 12349341832) (lf 981902379597906006) (lf 12349341832) (lf 12349341832)) (node (lf 127007486189767) (lf 7527136373262611120182) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227497) (lf 90169080578056) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326245) (lf 7748542335944778924082) (lf 3326245) (lf 3326245))) (node (node (lf 10773348921001831055364) (lf 8265006115321614434320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 828739304498331660) (lf 17248952553) (lf 17248952553)) (node (lf 3342675) (lf 127556637229126) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 7852171315) (lf 1008926169741606952) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439131) (lf 1099000914021089292) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 134148203937812) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 900825483422752832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389140533) (lf 918836583665713204) (lf 8389140533) (lf 8389140533)) (node (lf 1876163) (lf 13289119814) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 7453286337776762372134) (lf 17249050849) (lf 17249050849))) (node (node (lf 761869) (lf 837748699420753936) (lf 761869) (lf 761869)) (node (lf 57730333745221) (lf 7527136375461634375738) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 891787498916200456) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506479) (lf 1044932977333436466) (lf 3506479) (lf 3506479))) (node (node (lf 1035927981061849222) (lf 9150593946049359642640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 9298122893429356281928) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 120955675049996) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 111057922883658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300036) (lf 138546787147816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93696104730989123407855654) (lf 1008901980485484590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869901) (lf 1004393987374891044) (lf 6241869901) (lf 6241869901)) (node (lf 70926889558125) (lf 97867541135396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1812111379) (lf 1080969474624847936) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231119008) (lf 963880277192015924) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 1826904) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 115459861659686) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 7895990169053459496976) (lf 1564827) (lf 1564827)) (node (lf 127556839309448) (lf 9298167921729048674362) (lf 127556839309448) (lf 127556839309448)) (node (lf 15772246187) (lf 747674506507747340) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 1044936275868319800) (lf 3506497) (lf 3506497))) (node (node (lf 10994736881380117200906) (lf 105557411659816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 801731996492808212) (lf 139104933028069) (lf 139104933028069)) (node (lf 3260777) (lf 16375513196) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 548869) (lf 3260781) (lf 127550597431384) (lf 548869)) (node (lf 15772115115) (lf 119852807651368) (lf 15772115115) (lf 15772115115)) (node (lf 14832787653) (lf 9298167931624653324364) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 91266713174036) (lf 2023543) (lf 2023543))) (node (node (lf 13490069641) (lf 918841538044854318) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669491) (lf 8264961095818015064110) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369933) (lf 11006631972) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 7231952429390097743908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 1135012667535679552) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 927853678659469364) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 15571083368) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 9297942718657935556624) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 8043681241621995257920) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 76971719688204) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 8117459212916736180292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 900825483422728232) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 909834881834975252) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 119857706909748) (lf 1155085) (lf 1155085)) (node (lf 66524816023605) (lf 9298059828740921819182) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 9002902910864219226148) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 1135017070347386952) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 1117012562409111604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 11409391658) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 9150512907644345892928) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 747674511205515276) (lf 16040943823) (lf 16040943823)) (node (lf 3359055) (lf 107759388000324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 112163272884259) (lf 9463472261) (lf 9463472261)) (node (lf 102816619585683) (lf 963882476215304232) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900407449987498056) (lf 860277698176778252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456441) (lf 14093533204) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301739535) (lf 900827140340645946) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078634) (lf 9298276001523035996206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752589668512) (lf 105015709204536) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 8560280132286187012132) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487820872) (lf 97865662087176) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 120958225186866) (lf 3424553) (lf 3424553))) (node (node (lf 30239724216359) (lf 8265042144118633463824) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027404) (lf 9298276011418640646208) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679251) (lf 8560172032700990390284) (lf 7852679251) (lf 7852679251)) (node (lf 3211609) (lf 8560280150977884684358) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 105557613084712) (lf 13355835527) (lf 13355835527)) (node (lf 3825639445) (lf 1135030259721961512) (lf 3825639445) (lf 3825639445)) (node (lf 138003407855771) (lf 122607492284436) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 6567788577942053109796) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784716) (lf 918841539252813888) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516155) (lf 1135009369000722484) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1099000917913403462) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 9002812839971183280166) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 963849490866176016) (lf 188431) (lf 188431)) (node (lf 12101532535098123534344) (lf 8855301948771138011194) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117024664621465800) (lf 909801898767892488) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309875) (lf 882806689282687032) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999399) (lf 95661001654312) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 1044912086343942156) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 14093746258) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 1099005860212736104) (lf 548875)) (node (lf 1400997) (lf 138546787024936) (lf 1400997) (lf 1400997)) (node (lf 134155184259268) (lf 9298167932724164952142) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986896951) (lf 1044928579017981972) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033271307) (lf 100066497314868) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925158) (lf 7600896323561772761134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 105014367191076) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754468946164) (lf 828752498637864996) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161436819) (lf 927851487487967304) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 1080976068271767604) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 16376127604) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 97867943788586) (lf 3375377) (lf 3375377))) (node (node (lf 532513) (lf 918813493921480720) (lf 532513) (lf 532513)) (node (lf 129206509478091) (lf 9298059838636526469184) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788191944845590604) (lf 6789140486433576091660) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 8560199085085080240196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581231) (lf 981890277923356712) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 9298276029010826690656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 107759387836436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887797105876965343236) (lf 123158389325876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953526455) (lf 8265060175009817395246) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 115459727441956) (lf 2105535) (lf 2105535))) (node (node (lf 12416376969) (lf 1008918477656555596) (lf 12416376969) (lf 12416376969)) (node (lf 47834057990151) (lf 1135030259721961524) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 882780298318872584) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 9002839868166017318962) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 8855274904083629555728) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 8855401031261475225664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 97865930522636) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 9003056050843736145988) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 13221601413) (lf 13221601413)) (node (lf 1089971177395601554) (lf 1135019264605519912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 909832137485139980) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 884756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745239183) (lf 963877535123947578) (lf 11745239183) (lf 11745239183)) (node (lf 4362559541) (lf 918834384642424884) (lf 4362559541) (lf 4362559541)) (node (lf 876647) (lf 1004411581708681284) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 7231889380094826070054) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 1117015865977405536) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 8855355989767643299894) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 7305793433487435923464) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244331) (lf 945853784188928050) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 7896125277042280857616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 8855355999663247949896) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 8560181039900245147660) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 13556711498) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 119857706909736) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 819750793317351470) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 1564692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 7748380198661611896868) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956873) (lf 963877535526600768) (lf 9731956873) (lf 9731956873)) (node (lf 1564859) (lf 963875879145439284) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 111063493083210) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 7453367402570055188518) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1116971880478474256) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 115461069619256) (lf 3473719) (lf 3473719))) (node (node (lf 57727112224777) (lf 918829986595848232) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026183699) (lf 9298239987019668127816) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681396) (lf 1044912086612508684) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3195235) (lf 884824) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 134155184259268) (lf 8855446079352376918102) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130775) (lf 11945787412) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 105564055535668) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 7600923345159537033262) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1004403883113906214) (lf 15101305037) (lf 15101305037)) (node (lf 140754468896988) (lf 882795692824231972) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1237015) (lf 1008916278633300040) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1117005965339246644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 127556167467096) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 8560172049193664806954) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 1080943082922737680) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 8265060184905422045248) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 90169349013516) (lf 7584211047) (lf 7584211047)) (node (lf 3342663) (lf 120959433146436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 1974465) (lf 1135012667535654952) (lf 1974465) (lf 1974465)) (node (lf 999917328870719638) (lf 860280996443275272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943320) (lf 1044943972181000212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731940485) (lf 138549404860468) (lf 9731940485) (lf 9731940485)) (node (lf 136352328261814) (lf 8855401021365870575662) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 14966734898) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 11006738468) (lf 2056383) (lf 2056383))) (node (node (lf 12349341846) (lf 1135019269370642508) (lf 12349341846) (lf 12349341846)) (node (lf 98531217821732469624815622) (lf 7527109351664846848054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1044909887320129544) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 882803390747803698) (lf 3227941) (lf 3227941))) (node (node (lf 55528894308389) (lf 7600923328666862616592) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249052438445024641036) (lf 8855419045659984740416) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200723048) (lf 7453313345080875483148) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 115462009143366) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617319431) (lf 918841536031588368) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 1080981565829988392) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 76971720040460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 120952453791764) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 1080966176089964602) (lf 11745222791) (lf 11745222791)) (node (lf 8389091381) (lf 1135007169977434164) (lf 8389091381) (lf 8389091381)) (node (lf 1892581) (lf 107758045659199) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 765703203366191142) (lf 8657838145) (lf 8657838145))) (node (node (lf 172045) (lf 783705503087001616) (lf 172045) (lf 172045)) (node (lf 57730333745223) (lf 9150666024534118629430) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803301) (lf 8117450172732132589576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 97863783350322) (lf 3359023) (lf 3359023))) (node (node (lf 819750800901554310) (lf 8855419019271705673744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 9298086864632337252424) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 8560199054298754662412) (lf 16577880243) (lf 16577880243)) (node (lf 3178845) (lf 134153975529546) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205138888510980100) (lf 136347495456808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 918829986595897390) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 12818677780) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 6789203550022498926628) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 1008911880586788928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11806492703664705568800) (lf 1116998268757737524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 14966997074) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 7379481334988652527632) (lf 1826977) (lf 1826977)) (node (lf 1044945627757707400) (lf 9150503897146556252218) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 74774039166984) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 12348915768) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 1135002771930857512) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 9150512914241415659596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 11006148628) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 134155183489116) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1008908577555300392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254355) (lf 9298276023513268551766) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781975) (lf 12348489748) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 109964249595956) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 7896107279136445759534) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520908) (lf 14966636582) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007735) (lf 108862657576996) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 1117002669690388552) (lf 1237127) (lf 1237127)) (node (lf 15369576645) (lf 1080981565829988404) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 1099005865245966440) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9002920928561263624234) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 7527091316375616405520) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 7896134310629814681664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 7231871351402665394188) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 945863679793578052) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1080973869248479272) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1044940126038065160) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 945866977925742612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 878307492667850806) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 8855446057362144362542) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668572) (lf 1098983324385181746) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 990882084149723172) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 1008923975214694486) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 8265006136212335362102) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 738665111585325064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 909824987169898546) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 8855301925681393827856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 9150593972437638709312) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 7305793435686459179020) (lf 140753663541480) (lf 140753663541480)) (node (lf 3359063) (lf 13288439878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 10939170856) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 1080983764853276712) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 105014366601236) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 1044956066809085972) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 900827140743299136) (lf 1187857) (lf 1187857)) (node (lf 1024065) (lf 963872580610506804) (lf 1024065) (lf 1024065)) (node (lf 1876131) (lf 13288333382) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 97867675353126) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626674442252) (lf 864770297587630096) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 48933166948361) (lf 7600923351756606799930) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063176) (lf 8117459179931387346952) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522863) (lf 9003056040948131495986) (lf 3522863) (lf 3522863))) (node (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 8265123239698251857992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157)) (node (lf 3375457) (lf 1098989367538155594) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9731907719) (lf 95668450787374) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407855638) (lf 1080959575597154350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 860280998322323492) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 7748434241857140441124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 1080971125838446656) (lf 3422724115) (lf 3422724115)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 14765514844) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 11140792358) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 8043564121643404345360) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 801717702841499660) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522881) (lf 1098979471933669432) (lf 3522881) (lf 3522881))) (node (node (lf 12550791339) (lf 109955995041832) (lf 12550791339) (lf 12550791339)) (node (lf 16309248211) (lf 8265123241897275113548) (lf 16309248211) (lf 16309248211)) (node (lf 16980582645) (lf 882796790993436692) (lf 16980582645) (lf 16980582645)) (node (lf 3309929) (lf 1044950569250914386) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p30709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40450b514b8a1615848a4c4e30c091d1e4168746a22b048c88a81348edb20b43b65147a062090a8a2c1ff0589450e0eb81d9002a135c0e151418be244fe18c913d8f16208a89dc0ff142d44e638e8822a26f01840368378a26b01b4298834c81af035c069802e86330c0418c513389ca0094850513185e218640908290a25f128436b84b8898712642614e8582963a12896c123222d44ae0a680cb03111c963c08724a25319b416344bd894212f2893c5270ac944962d0859f09e5448e1788121051944863f1882b905a20aa88fc5270ac1447635486b10d19285e1808043022a285c18c511b861e0c2420a51198db61a3a88bc4ad0c3e0d0421d5115895a1d3c885861f0875444e36d9079221213ca888c30d0afa13ca887c4e5004a0772164c2ef05911d563ba8754a21b4424885c06103b94426297852b0d85441e0ff82c6848706a412151058cda0b22881cb9b05a22dda83cc6db20f10bf636f82fca20301ec87fc7ff0e0f1f7438350fd82420a4a87dc1ad0a4e076287cc2ed03360bf2817c0c505d2166c369908f0b6e1d5e8178756a1ef031410f42cb85de0b2a87ac2ef0cda0b2a879c4fb0a953e462b785731f2143c62d685a909e543be20e844aa1db069c04681fc898f1b9c26350eb86c213ec18c50e98d621a9c32b50e7824610e237dc3050ae61bec86f50e5807e0c6a871c16f02f204d2870c2ef0b9e174c16350df834e02440fe50dd8ba2104218dc50106351bbe1d985010ade0c040d3808d007e1bba3c5c7dd0f15436e0b781790275436628a80510385435e2898604a1ab04040208277208e434e81f81148e3b1f7438e50d18b7a16ec3614a178f1a1c7e3ba871e8fe3138427186788e9f14c450b43e3895203441f1474185da1bac0d082fc8e271b7c349460f832a1b4c250859b05d6031415c87df0fca20f440b87270eae20ec3898815219e087c07380e90b6a16dc0fb851b00ae0234019856f09ee07f43a9874f0fba209c37c87f10e82004c26a81cf0232183c0b686a5027e196c16550cf8b360bac062821ca19b128436984baa0cf13fc83350cb8a0615bc0d3808d20c207ec864d02d0e65431e2e480ff022a090c862c7610e31430e85186d90d85430618584af095a0d3285dc6eb217542fe323864f0d8542f604881fa8ec320cc3b050bb8952068426350b9a172141c2818fb0a1733a6c27f8e9c827b04f47cd85051ff904f627f85011f3904e609c8171027942de087840484ff0ba413f50b58e061e1283fc2e520fd42ce01c8316a163069c0d48f0ea15f0a0c50b50ad9f2a0ecc6ed50ab907a1d5a854c175030e03da853c4a10976057c3f0872190721c8283ec60d20f9429636984a10b320f5c2db902f0f4d428e334866709e542860d681daa12702641cf4a17835a285a7c5d09f1f36424c7c5509fa13e0ea41d38de0a13f3f541d98dd2a13b15e41cf839b005219bc279509b83c23ada84cc2ed05f9425e285864d0ac142560a18456a1270eb41d38dc0a123166c2db508f8b36071c10f5027895e036c813508d81320e82845c66f07fe11b2844d0891f360ec46f05089875e0ed46e050879bba3fd41d98f96a10b12840cb907f0976420e3be87e78fd21f9a840c2e9053e41fe0cb82f6a0fb0ba40e3859b043e059c140507b8242066c157813aa0f3167c361507789560bbc33b86c28d2317fc34850758bba043c127506389aa418c2c7507389fa06fa838c51f00b60cda837c09f09ce1394270820d028e00ba836c7350e0720d438146598cda1b0a32ac6590d521952835c8050e6d41a60f781bc86270c0418950678d02163a832c4d520c7200441987ec8377068c0dd5061834600f40e0505f8ada162a82ec2730381416e180831aa0b315bc2c550578d02132a82ac31720a7163c828c787100b209c402504f84e6413634085f28e9b20042c546f78dee20842f946ef83fa1d3437787830635412e2828043063541262ed867704a1411e283827703814116311812d0871410e0c8816d09721c9c41e87dea0830c1c2e3810107ed40fe39c871b901a1c6a394c16d0f9e20e4394503d8c861924361503b809e0c9a81bc66b08d9164625484c68b1b0c3481b44cb8b22132c2c650398ada0eac2c750378afa028c1cf50358cea0b1a819c4cf0a9140c63b088331039409e2d783e28d2f12bc2d783e68d2b1a543538696800f001c00190268e8b12bc1f146ff8dfe1d123a1c7430f2b1f743ca501da03a1d32817c83d101d1e76419879c8f1f1bbc3c7502d90661d32815c12303113c4e2b7856d1e251ee637b87b88ff7146419a46f38de61fea814c54b09a217aa3b2c6f70ec91e463798790a04f15b41c45025842239d2811c79f104e1eda37dc3890df61d4a810c58f203f1e7480ec83310011e8628785151f591bee37d87a08e7f20cc39f501b8ec64066413874ea02f03ac80ac7e52027205c389412b824e04ac0175011825204940174f6d823e04740174b41818a03a250bc06d03b92846255838d07c50a6650882a705320a9450b4a1194222d0414d8a3494230a741548a109ec340447b683b31ec140461d683a91ecd095612a8f2b04ba3de212ac26904aa3d320dec1a303793cbe808825504ca39f2742c6af0d4e08141654e779cee09a412a82651d0939de797825d04e639da797ce9104b23cba808cf2b04b23a2218ac3010629) (ReplayFast.packedGroup 6 0x455c3f2901301ce031487251e59502404c8f1c0c501cd478624d84c4a3bf121436584baa3bb1f9440a90130fbe42ac062859b212220ec0f480e8a3b711cc23c86930cd62c9a815c4ad205547663cd87e4a3af0c741be51d58f8210c28e9c70d0e6147461fc90e6a39f1b7424d9172a39b1cf43c651cba02a12f28e4d0ab0e1d471e332838108ad4716101857ea387100481b51c181920f5a05bc67708e102c605b80b1005d46fe1fc8470a37b10fc8ddc32b2373184408d8430a36f0484148517d8b3245f28dac5fb0d1946ce0a28456a2ff45fc09a51b1863a0f128d7c173030204d28d6c061214146ae29390a0a353126c25f51a78b320f528d2c07501d1468e298834aa343125c0cf84c0a33f050c23f865d08ad46760f78d70a337140c89a906b0b1d46661c69026a32f0ca41ba5195892e13128c9c38d2323053c33b846e8b73125c25f45b38b721a742d9518f832212ea8c6c1a10951462e0cf8590a3130c741e551878e2a1df28c2c0490385460e301868ca3031f9c3ae517f82420ada8bec0c707a945ee2858564a2f320542db51778b320cac1eb481b8efe206a8bac6ed0f0545ce0cf84c4a2e30124889516f833e12a28b6d10d011145ae2cc85b6a2d312ec8b3c7e71031459687b80e8a2c71e9c38751618a4e442a8afc0e921ee16da8aec7b90f11456e32e8454a28b455c8a0d01501d144ae0ce8590a22b1e2c39751138a1e070a886c05d00be062237cc6f90e5d405e80b9156a20f05b43fb50fd81ce16d487bc717103543ae2d183e4a1cb08bc54050d58a0a450226ac80d09a9431e2d185bea17b0cec21d50b38cba20b2853c0c701d1427608785dd04a1183e177860ea12b06b488950438942410a82ac30120a940a627c902883b706b40ed5089835a4452843c2f121f942160d6910ca10306a4863507d8322429a83cc2a320f941ce01a8114a09f141c827504785ca42125a0d089210d130e1779144895312a42614843895644aa420c3b321c920fe01c90ea907b19a483c46fb81221bea41dc2eb21ed20e61799106906f068c86a431b86020c6a41ac301216520ce2b990bc905b128c84a47fb86061fea413c041208d205e0d190728fd31b5c84047dd861a4272348c6d90d2106e60d181b885ef0b9417b421d85d608720fcc1a703f107f60d381fc83f7069c0fd47d383262d0225dc4a109750cc61818330866f0c0c19b428185d20a020e7c1a5039d072e0d281ca839b06940e641d1834a074210fc2eb043d0866175821887130c141c4427d85d209f210dc2eb043506fe0d181be8383068c0e042458352091218bc301062d1e06021831487eb0c1c1fa433386060cca19ac30306690ce6181833887e30c1c1f843f3860e0fca229c4a308a5115e251845687ab129c1ea445189461142395c7810e551dfe3c0877e8ebf1e043af47178f021c5a0b6c7e902d91c8e3f487228f4b1fa43d247af8fd21eba3bac7e90fa51c563f4871480271dd4009473d8eea1cf2386c7750e191c263ba87088ed31dd43b446f98fba1be23edc7dd0fb51eee3ee87ba902b205c40a47ad902e1eb23cdc8170f351d6e40b875a8e93205c3a447c1905a1f023ccc82d0f31208641c88368f9f20e43e747a390721e8a3f9c83d0fe51bf641e86fc8f9b20f43e647bf907a1efa3d3c83d0f4d1dae41e876a901b203441047d9901a1f623e4c80d0f911dce40687728ee320343b8479f904e1e7a385c8270e151f1e41a87c68fdb20cc3f646ed90661bb23d9c8330f651a9642186a48fef210435247f5907e1a923f9c83b0d4913563f984d48fdf1fbc26a47ed8fda1352398c7f709a91cbe3fa84d482db1cbc0b6472d8e5a05b2395c73102d91c9e395816c8dfb1c9c0b640138dfa004a37cc6f900251bd637a80128de31bc400946ed8dda004a8acc3cb074141760d184ff20b91156251845488571294215442f894a10ba216c4a5085910c6252843087a7129c1e943d7894e0f5a1c5c30507150e1e182838687ef0c1c1fb44b9894212e225ac4a1096912de25084b6a25f065c897512985de44a281bc4ab206d131e25484c685fb0bb417e510b835a442a873c4ad21cd44460d79110a20b0bbc88250af8a6242ba8abc195219941fe36b907ea1bf15cc86f50b78bba42da846c30d2119412e180904aa26b140c830504983624122849c30d212541c61819070a0770c2481d508b8956422a81ac2ef206908b6179822c838706ac0e143e7895e0f9a193c309064d11a6255846887470c341d1439d861a0e721cdc30d07350f8625783e087bf12bc1ef43e5895e0f92147c2f1051d0a4e1788292852b0bc414a42cd85de0b32163c2ef058d0b1617782c483bb06b40ee41d9835a0762125c1b10495093e0d8824e880b0c3c20241d7835a075a1a5c30b069510f6256843c887712b421d4439895a10e2146c2f105190a46178829084a706c4129424d83620932128c1b104a108360d7820c869b0c2c1a6434986160d221a2c30b06890d1e1858346873f0c341cf43a1861a0e8221ac4ad086910de256843688e312ac238446d895611b2235c4ab08d511be255846e898312a426044bf895212fa262c4a9098944c61859134a21f0acc89844f189e2443a86cc1ab21b141162569044a0eb06c483a51558a1618128a9c1210269454605f80f683b7135c287913703b5453e0218318a29b)) (q (ReplayFast.packedGroup 6 0x4b362b787eca59733fc0ac8c6ea59344e48394d1789f2098c68b51fb8f721e4a40bc4fd23f6205a95dc07b1a371c0c39a81bc9a2f172495d47bb8f761cea666c6b702fa102c206846c998f331c6668d1b0c62345a666c6350c66347a663ccc7199218bc66652c785e20bcc87d50398a0607048359038a58b007c05e5287a0b64a1c3c652c38a320cc2960c45921194afe031834aa57b02442b9838aa57718bc2f852b985de0bc495bc10f0bba094a95ac3712567012c19352b1900a1622957c003000a07f480d82448d4b1d7c352467d8cfa441a954c5c901fe4aa4956c2430ece4aae38e8114a5530a8c953c115227217c2952c5d304992b9e1688ae6a5470aec950c56f21d91c2e3858736a53f0d7c18c529d8c5e04ca81fc041022a40fc0df5251808a494294dc52506954a662e5810507e94a5e2f89295901a1ce2949c01903854a4694182b6a51f045438d873903814a362e485f0a517141c2e492898be22094943c73d03814a160c1817502694a0e35786bd0ca14a06024927f8a26070a93ec2f105e649ee03081d6a4f3166c2da465f85ce197c3f95277a4ee2ba41698adaa4ef0b5c16e8b5aa4eb2c1416c8adaa4e7011418991ffa39a06f214ec5db23fd09f63068241053a09f2938ce1f1ef209dc74441b9808206e2937c511207549b62fd860321e149ae0ce8123098a1aa421d52318dce44aa901c0c924051f0e09181348f7f0654063923109791eb606387c30f7e1eb43ef83d70d3a4952879c35d21e549a603d906d037d499e29a8376a4cb053c33b846c819b1b642ff86528197032c066802ea4c7020c03f802ea3c31b748f05261a30e0bda92fc49b24bd484e0d09212a4bf1b74349525d8c420a5292dc6cb08ee12ea7e8c47507023f4292cc6e30b21495e0ca91e4a4ab065425e52538c22046c14052518a120c62927c60d05013dfe7bf8f7d0c66403a7bfc62f0c6a3dfa926c53f14c5361e0ad815d1b0d45ae2a0916aa497492c926844117c611dc5f8524d890a2f72925c445087e305423b8c1ea49304b421e463b8c1618ea923c10d02120622922c54306cd490e2d780db07c9487608d921ca36719948d95241863a127490fc38d078515a60c686c9015a487a2b3c56709ae15a28efc0ad23bd48fe06391df831a477c91ed01501cd48ee0ff82ca8e5b1cb4073523987f210e2919d2330292092a91bc057039d48ce83a9233049948d60c891dea467176c2364125824a0a32918c3d5245f1eb43f2522d825a10ea913c1230875486e90d83f90d6211b2912c30f061a11aa90ec61104fd486e1fc846b08720e5409551d5872a053423747aba3aa1eaa900c251052147b60a48188a39f458c07451958922464a59ac12321792cc60bd846e965b0fe48224b27838a07ca386c0af0e1a1e32588c6f30f092c0e1779200833f067c2634af7871a130425f816f0d4e11ba572c775028619740b6842108a92a063a7837a941b068437591948fa7048409b4133a39e2c4459a87d3046a08e457b8b3105a21b545728a0d042203c407990f502f2053c593847d165a411c14b8132941b1f4c11a8af704722cc450682311502473c5888b03165b2cb459a916f0fa52c0e0c78483160545be36e916ea39f1f4c59a91cf165a064405c8235046208e457b8a81141a2cc4581915182ba056c6c24b038b361b5c3e984bb208e1f7c3f290ab102a42440cc854303ce2c0c10f808722a1476e102921a966b2cd416f8af7046a1f4a8c6c7c10fc543966b78d3d03c635024ccc49d0e2522d640a85b291671f3c3f047d3933206348c68af7244a2cd43e980a711662cc436d82331502478c80987e5116a2cb458bc499097d22d636b91db097522ce9128b35231a2bdc872918d244a1f4c1089229166a2bdc05d80b51166489c59648b39332063445a88b3162e1a541688ae50cda43d489490e10d2605ec0a3824f0d5648741164b17814e266423983bf22ae409c3f28b172026479606380e68fa7463457b9225166a1f4c872cb1121ca2cb436e82d115ca19b48f650e5933202b48c68af7031a1b5c872848323ca2cc23e9d225166a463457b82d115ca1f4c0ff821521b248ae24e83ca8fa7489459a918d15ee26640c69227165a0b44572866d0dae0e9454080c524522cc436d91db0d26283425d9047092a1f7c3f28b2721561f3480981430fa6079441d82190d42167437d8456a45316c411e52278dba46a2912d18d05be2bda911c6e7097d463611b822f166228345409223166a1b7c912918d165948964cc818d0da647748ed9156a44726641178a81141a08dc598818d0d9247748ef90bb165948868e68318a43f161c8f3521d83a6486e123802e8baf175c312521983fe43d290bc54300ea16cc87b80ea8e5b404c39652158f9e1ea2909c6eb098948462a1807522bd483e35486b10d2548362c7870d1015482e1068214a4131b743368692a40f186c36152058702480e2ce83d4a40319c416491ff8bae1b0a8fec59d043947ee2a591f98de61cd28fbc77d0fce12f28fac57b041947ce33a82caa3e30fe423686b1087147be335848f0d2547b624c8692a3d71bb48f4c733038112a636e84a8a3cf03142cd90fca3cb12ec3f2823323c9439624180ad031a1b4c8ab90170fca01bc80980e7018a2a048728af705be411c1688b35052e2b940ff90db21e943960c680ad0906) (ReplayFast.packedGroup 6 0x384c130825f1c75384e70982771e75398e7318f5f04ee386a731c26104be398a9bcc36106aa3ef29bbcd6f06a6356a664cc9d03c6077c664537582fe05f49b9c29d04a1432622090c8a6e334fc6a4c2591a914dbe56080c513b94db67258eb304ee3fda2d3c5a709e52bde2468af6a6d7031491e9156a08f1b5c8235369818e16641eb5367814211841d05287808a4a1a9b2c6ab0d661a329aac6d90ca147b60cc884324c612ae25591eca28f166499850c98d9e18ea834c5c90485345e2068d0299c7107494c4cc381fe097c50b4cb3855e04da2e8c5d10809328e2e98604837f09ac0df4c9f8a26326e02681c2992f000418c4c9581fe17248a38d1698fb068c41390c91065318601b9068986b0a0c15b476799c212b42579131193d134602380f10111061628b851b0a32325461a90c118e6146c28c8c95186a061428b8c9b09a231f48c2928109b64d541378263192e31843b344d184be09ac3b384d1192d32662028414992b01bc99a4c61993630e6141824f004249223b3c4ad095e32520c2c5190a36328c28c851b030a330c9aa44d180c249220c2c5190a36132425684ab030a30e420585d118c23264202835d01f2285a0c2c1850a2213443b38c7d00a2070a3b3c51b0a3230d41b184c9006e07bc0df873b0e3a1c1c03d800b19c513460bb85190a36134428b93471936442c030924904f243646598c7d020a090c3b3871d19c731cc650c041022906162648c9906ba45346304177830a05dc09b4c95996644c464a4c39895a12bc650913119c530d625684af187244c461a4cc38bbe146428d86ad0d7614d4328929d1945325e25684af198644c464b52bb80ae4aea63ec4ad095e31f2934c05724d14d8e141824ca02f065480b52cd834e13dc9665361820a172c398535f8b02151a879c35d21e64d765888316a6b70a0c0eb4c27984e11e461653598366029c10a5357820a09128e5cb11063144be3ce8388a0d313f4834508389fa06f263ec51b0a3231f48988c8298d7065c36b82f7210644ba1f7c6ed07de1fb2630c4ad095e146c28c8c61226231aa197c3ed065e1bb2672c0c7032a333e8e580e8993312b4257851b0a3232648988cce994712b42578ca3226233929aac4ad095e32948988ce6a0c313f483053538f1e1ecc1fa83f309a20e04198535180b6147c19a534f8f721bd29a6d1210c7d1c9e3e08726a183018c860534b8ada0eac2278386a68f12b425793468def1bdc3c45349961a11e4585534780c60db41a353458752416a9a1c4e9080932ee65d878ca683028c2be83a2a20f174c12844278852109c1e883cf220d4cfe25684ab216d47fe02291ff20b544e608a91390be547f606491fca67b064499dd17909754ce622493378f8e1e1299ac18502ee04d2999c6d50b32064c68dcd1b05ed4cc6369915722f3459c2db4d1ba2f21dea03ecd1b00f94cbe221844514a942de18790b6a65b09dc0df532b80c60d1a994c677029e0b2a97fc50125fd468e03691a2a64f1b8432b46598db61962992cb110a914c8e1ae84fb0c6a079c2a551738dc645ca990c52724914c7e11090a0a63b14941a4531b8dc2194498cc6b90b7d4c5e3358468a62b17ac2c38546a62715f41d0530fa3f206f2983c08f075a02ba1c4c08f0ada0e22924c28303b9434e336868ea043146c91b4389875a0e2265fc283049d32f63de8cbb8e3e045265cd0d3226931e61d9831698d3028405182ca98cb188c9244c63811e15b41d6902107112b26102814b05891d960828259048a4c340e0475180820aec07f81fd0ea240b43b28733048a13340e04a71990a4ae46348a7115920964022850903821cec38e8ac918de03fc08a4ac98a120114632827103821cec38e815b197a10249798cb894e314240228c7914e232fc0e0873b0e721e2c4068319260e2b2463282ed02b60b641688cbd0bea2be424c8cbb088a2bca564cc9d05de4c3a538cc9d05de0bc41799313159229c463153138a12011466cc0ff251d32be2848045038131e663c8c6504ee32fa634cc85257232bc634825f00824c4c0e0850319b14c4e6578c6901fe097c988c04121a54c363b08732a5f70e9c62c4c7984c2097c63c43f7820a172c1fb4c77874e15b42c74c6d801a0912564c509008a4b4c6368c7703820e9c97d48318efe20c2538c2bb14e24c34564530f85e629c4986c1c713f54b0640688068ed30efc9604731848a1da4398530b90621dfc17b53098da20bda983c2ef05e20bb456482d115954ab607f804325591bfe37f878ca60b1bb438c41cd8e7e0732981c4e309b61592980c019004e02f297fd05b20a2162a97ec2ed056d4bee39d878b20b54ae695c841505de0bc495252f98ade163c16c90dea09b171c82652f788620ca41f252f58472158a87ec58721f94bce0808114a5e31cf40dd52ef837641ae835858aa5db02e411e4ced8ade15b465492d319d94abe15d92aea5d714642a450a985e60bb4854823ca5d31a1481c52e789d208323cac039063242d403c472f8f2a1cba972c78f0f060c6264ecc9d24fa4a12971c4e90c094b8617882ed25214b7e02292dea5bb0bbc17882f325ba075a96fd221037d4b76010825309c6076296dc05900f5424e270851721260f3419a52d9811a02ba96bc045244206f296ac35b00b200dc95d52d385de0bcc968c57d01460832967c70700f5))) (q (q (ReplayFast.packedGroup 6 0x51ee02c80571ded51e60488750a8ef1b4c8bc5475a45e480aa2bc6d128ae0bdaa39d3c50a7e45e2a38c53f0b6d51be36a82f6a4e71424939546d8daa16d29e1d3c322cf459c2d9546ba3ee41faa34c171030203daa33c30b06120dd25bec2df05a22df2a32c0b90789518e0878414a8c319740a1847f08a948e691c849ea8bf0b7c1688b7ea7270b2c9c982c6a7d70fec9f54471827e11c2a2ec6cf08823a4c864545b934e270aa2cc4930d19515e418863ca8ab0e046e9545393860b844c549a785be0b644d354518916484aa27c04701794fde9fb8b9ca89b09c4728544b9eea18bc7bc54499ee2511e7f886311fd951160cb84bc81c7038c25d534d8d9e182c220934ca8873e747e083551ae54ef69de8590a8831b2c9bd543f832a4e6aa1ec2df05b6266a262c16f098950ee35986ab0d1d32662488c98a8733e547f783a71f9d50de84e8410a86b006c01480bca58b00549625433807e15bc82a53578b924d5a8dac6b30d5646d28fcd1f903751a6e01e869aa8630b545b44f5b85aa2d6a72fce5f1d8e097c7ad542fa20e50b684e8414a3b347641b3542b89164232a14cb6505b22f02a13c47917290d36294834ca84b0ea471754238ba6093aa10c0d107c1507e36786d11779507623c8bb8a83735ac7dc835b1fd94b6696c8ec0a8330b845e354178aee0832a0acd6b1f2a0d547dc54139ad63e541b08feca82311e4612540f8a520d12a06c479177504ae9f4812aa7cf174c9f3407d8a0601f2a05c6b30d56124c34949219242246648c940b0882244a490c921129d502e2228918953f11142208a9e9243251c21f8920923325042218918a8130b241065407888a11045c24bff890e11fc5ff53658c064d92568c60b15a1501616f8a82a80715d41cf4fc79f8e0d547d4540185b6227a9ffc095012606229cfc06706910906120921c94b3299421f8a58983b4e5c9cf4beda2ce4f0a5edcbdb183a10fc5f64bdb888a11045ed53fd861e0c2420753e7a7ce10529fdc49108d105b60a1816ca7f3053c9fc504388f2050c82153f98922422a9fbc47f17294fd6241907ca7e71ebc3be50958656425425e53f18a42158a84ad22f23810a3e36086b30d7e1ae48929095035e06c49f8412985220a3c09490a0a7e34fc414a52ef83524bba9f8c17905994fbe0d681b1051d4fb629085608b4f16ac2d353eb89e64fa6187830b08694f9e0d8830f0bba13ca9f2c31107891a6e28181bc8c83177420a412b825610ea1fdc3fb21cd18f6320869b0c794f8e06e818888e30fa423853e19fda3e541a98fb8828b05149efd215238d1eae064811b0f554f7619483768f570cac30887aaa7b73dd47b483531ec54f6636784bca7af009c01080dca7ab3c941b08f14a7a704b414a53d1823610ba9e4c6ab0d721942731c6cf14d1384e7318e1327923b2a9e7ce3b1d7237dc1318e7ca79b377c3188de2a797349c6ef83611b814f2613182771d051eae3d583d6a78f05e414a46f18e061bc29e2c6d309794f0e36984b49c27398c6fd4df59c2637d29e0c48f08dd4efe69e8e9506c23ad2876c519102d3d86022905a80fb00dc03e4dbd86ae3e223cdc79b06d136de81690ec9b6b3d846de8db5074e36da0e6c1cd0e654ac6958873681c7405407153bd82e210ea9ddc3591f794ee67f08def07523eb296cce5904be3d527d3d0071bce0ecc7d24d778c021942385c03d25b21c2c0de4d619f4e35dc6b083511ab13e9e9dc8f8906b23e9a9dcc35506be3f129dbc04103794ed62049044a76709dc94352ad8b924ab29d8c06903b939ee15a85669beb3a9c6fa82631cf53ab684e82949b373a6c6cd83a91d594e6e367939aa75f125434653ad9d623a541af8d3c97f730242208bfaa757053c16653a980da42829d3c49107f2103a9d2d05106354e8e1a88e9ea7430eb41ea539f825e10ea8ecd1d909791e6e3cd882ea73b491c202539b888a4d369a684bc80f300e403c531da22a412a85ac36f00c64c7203cc079216a20d2749d1210979365641588129b23365474983ad1b2136561d983a71b294e66083824ea72f018c1a453958b9203fc12253938216093a992d325062d41a607f9068a6c3136c26b82832492008412952ef860e4d82879c4fb21e54aa628192ee8ecb172c3b24cb9807a32e23a8c25b0ea149f613792a8a0ab140482a504d84ea41320edc51503b5421693e9084a103098c840537582164dd29b5c19526d54d1601e81bc837f01040df5323807e4d1264ac263192919661778658a40b146c9914c778a0231da8e3c0c9240905160a291c6a30712748c151e38326478a8a1c1ab2285423e175908ea71f14249c7502183d2408292fc66d24bd4e4624b84c090830c04420483f860220fa419c1a71065209e0d18826a71f011418b538d8a32146c77b48d9a71a0b7c16888d8a71b230416c8904a50f1424943538b811a4e262b781faa70f141494f538588b20e82916c62324594e0e29085230d854c7e293931ea56b143495a53818a1a40ea9bfc60d04fd4df60ff9328a6f712ec91783d6a6f3139426e855ea6ef15d41d14e8180ce06221e9c0c707a537e67408e1904b237e2740c27104b63a026a7cd4f26ee4de41ad8f98a6ef4ddc6a94d4fa6f64ddc6a7537ba6f23e0a7afc3531d3d3cee6a28d271ae2432c69e4e3b9c76097c13b8f4c9c7739441308e169c27) (ReplayFast.packedGroup 6 0x55ce7f78fcf075a376aab8c4e109b21582ab7c4e509ba15822e8c1af0ba155b6822874eaad71434292836b0ac955a60288515064d559e281906b0d35559628d8548a6eb048417886c3052a0b049ba47ab8b3a1eaa41ac56f0b1d1be60d286f88e1b1c3441a5563877a558602780bcaabf40b40fd41cd839a06f2aaec6010bf213caaadc2f30b5a1b0aaa3c14d2a8d54be023952eaab3125c2605557829e19dc1645555856a43e2aa9c525257d554630b90bcaa9f20c431c554d877e4232a80c6ab0d525402aa5c2b50479552619d8b350d720f7aaa3c149005d4fee1c993faaa8b1b84361801b2a8553ce2d193f0a75353cc2794b178dba2c5a2d5c33d0b560f92598c3df07c21acc59840b7829e02da262c6dd091e13149d455438cde19cc27955418b461d12a9fc0d107c954f6291861b09e51f5e1108ae4870f0e1c3eb8488aa771b842df553989161302a9bc04b06da26aaa9ac56f03f11d362b6874caa67171c25184a507e1122625184a1091154c63de873d104d54be04c802ea2bb128c25285c722ba0c6a244c67f091145768ae83f0aa5b112402c87c50f1e0ccaa95c4a509421124a9087b30f8954a63e48792aa4f024c04c8744870f129c251856d070d4b0e25384a5258554963e48448aa4707b40df5023a046548625184a502020fca3ebc79d0fad547e30b90e6aa3b016419942438b96090a8c6c56d071510c69e2918d0861546e34084ff0b115466024806101114c4e17886190d8537ce05193128a6301b429844c1833a13026f3c5570aa213ca6e6cdf304ee09847084dc59b8a37341a98de68a6314c41a44e798c3e10ea6f9cdf304c639e2a8bc4e109b21592a8ac29d04994a2628392888bab17642ea86c2887b186c36185d90879544e29381dc8b9b173c2e686c2aa2315742df51a583264692a35c6d728d5543e36a946b832e51aaa86c6150c2613caa85c329248554262cc85b4a9ff064ca7f55078326031c36a859922bd54161599086aa07185c3285501867642f40c083e4a9ff498407454fb8aaa53eaa7ec6d324a94c2e36782a726164322a7dc55b214553e636c868ca11f0cec92147578a821b3406290910eae423aa7bc6cd24aa1f8c3f2882b102a18dca7ac6a30b6d53ce01483a0a9e3185c21d44bf8dc612faa77c59b018a4842a76c52d0d85539e29f8a0a8ba306b4116401b8036008c044434788321744208406780ce0d1aa39c59b28e31b34a3846a5894e0bac2ce86a5043d515e93080e69d5b174c12949d98112017403183e493af01d44cd4345868a0d2c03387449357018c04449a18556515a3fac579073505ae335816b13b21fd42ff897f8d4e1ac432947f58cd6539c4dd816b056a27620b5c66b29ce26ec11b816a8edf154c2ac90a282d719aca7389bb02d6275a3adc6cd28e509f6096922d208a2b94756416b8d9a19ac4bf859b0cda26ac173865b132653ac15789691342071c306827d0ede1db43ad87f502d6423aa75c19b05f953a62ff9354a3ef1b440cb907f088a47daa73c66b0cda0b444d554e58aae154485154e382420a52a70c19d24b1537e292836f0ac54cf6369933ca9bb28741688a26a9b72d7c16c8ba8a85328dc16c8a1a96fb2df4a14422b845652caa6cc6d30d962f125dacbc108fe2ed2a4ac5430b6551de7b691eca53f00d494f504d89fe4132a0fc50929294f06366941ea75319ac9e051c18b3a47029c3c039270d4aae371918a87f7186c1fd4ae58a624ea21f7c30707dd109e25384268e63128c572432f86060cba0d4c1a90e61489608092aaa437489490d4b3ba8ee4f12509ca1329b20a8c1558b3aa65f296499754d9968e0a7c5c654d78a821514a6acbe708f22f82a69d4d303da079c73854d39d82077c78454d19eea3bac0f18e88a99f3ddc6dc83b31ec5533636784b8a997414418954c98a4214342b154c783e61d1c3bc54c58aea0e6aa61c1e31bbd52f6a5e8f8306ae3e62a60ceb11dfe078c7f654bf825e0622a5ec35106ba3ef2a5dcddb1f9e0ea47ca470b9d623bfc6ed8f211fda13f40f1870aa9730cec916529583764a542fa54b788f22e1aa5ac52907b24e5aa59c06129211196050846502a152c66f98dff03c638b2a57c043008a37da0e8c05b03a152b674a8ef103c63e6289fc505008644fc2fa4b3f967e52ae14f82ab16a52eb65d68443177d52a60cc94690269480e5d39203153114ae29581d8a2d31b4c8b485b4a94f150472c4a13944e29041508a12a8db51b4a375489a91228caa52c5210a1e158aa51ca27208e28f2a50c50f27d9527e1d99054a93b0ecc057509b9e0a426c6b8549b9452411c5244b3f977e0a8c59f5499946228541508a64a8db206ca3646f980b61be2910ccaf0a12011491051cd8a0a285a836ccaf239a4e3a03bc03700ee41b40e054978d1e103434954958a0213ec764549389fa140c2848faca92314ac850548f9d6e0e9c754548d892a0542a45c5c90be5515e2a09456a9130b4451054879ad607bc758533b8da64ceaa42cd6b1d62078477f532f948228f42208a3a94b34cbc52c5481a90a521ca408d3ca90f07940f58e6ca90b3bac74481e11a95520e7ba8eeb03d2352a872d47f21c952060ef8d40981315142a18c08a8ff51fc0f481ef1cd951fe75a81e11e054f569ea8d44a41b00ec057c56f011a48340575039808240e2a3ec5012171)) (q (ReplayFast.packedGroup 6 0x239e01c80451a7d237e26e801d0385230e28481bc910b166c2cc87a9910e572449447298d621a3a0a2c475028913162628729121200b4012802b0612007418687cf0f52214cac047cf86160c34a1047a98e5224243d488f3092648523d4c8c311d623ec434888508ea0e048e387a90f4e1f3c3ef882d0d325652461c4c50e5245bc48444c590d208f43948909004a0074016802b098a5604184830d10a712741e144c591ce214c46f88fb032a1314239872912121b6c43488851fa223cc8e381450f4e230c3ef866d09761a3c36785ff12013f4639493fc91bf13143948499121113161d287291212485447995d311be23ac26288fa91ff0314477c19501cd239eae988ea91bf0c34ae98fd111d522fe2ae83729133065491e84ba8e53239c394955911f51ca645f872912021b1ca2a8869110a0bac186830f09420644242889909721f7c3f387f70cbe572a45fc869110a0c2c18685930b3a0f7c47548998882499c4774729aba221a444282eb27be23ec25086cb032212148f088ef113223cc0a1865d117e4fa439888df103223fc475859d084b1fdc20f84250e52115247fc30906160c341b983df0a6a15742c985b711fd22fe8f088ef10d222141759043023622fca82c61922665412ae8c869110a0c2c18680c5019257444294899861a0c3c05b88c305ae22629efc8e70dc71b8c2dc48e791ce21a4442830b061a0c3c16c88c3016e4f7c47595d311fe15a4a108852a7bf23cc473848710d222141c093df2165574e185830d2b8d5746a1088ea90d308c4434515f8d9a457a98bd0130fca12ea8afc0c70b3215048af51698516077248ac19522d1231e186830f118e02dc48a4869845e21a28b2d49500ea459290ac30d061e4c5a8d3d1a7242a20b2a2ac30b061e183430588bf18ca23ba9fec493121121a61198868a7d30c3c222843f1202547c47744c591ce214c015801d061a131405e88f3015a51523adc4450eb5499e185830f237b048c21b4869a37a21a28f0c61727d146f6ae488eb11fe166442980c706120c2c8de91e112121b249fe818d01d2484438a88df1032499c2db53fda37a4ff442951e1a37a23fc42991e111e657449fec07528ce237a8f0d1bd11fe214cae488eb06120c2c8f0807511be2c5c47d83790a6a55bc8a3847327f9478647f95c911d6166406391e0a37b23fc42995c911d616640638025003a01bc04491bd1212574447991e1aba623ec0ce91e111ce06341c080e922c6469aae9c1950da603a480987150fca20648ab85b708e6150448093fd8bfe4ff2ae8c30d061e19ac2348473092a123c47388fb2b9f02b480b51bda37a5736184830b2ade0dca8ded5c9237a23aaae4c5af2b9146f603791bd29c223eaae5c8c30cba02dc47951bd818e065407490130fca48d23d6c32b237a10fc3d655c986160c3406d83e6ab8f168c1ef4f8786b63e1a34bc0db0d2d571615987d29b37161c8b44d919b22366aae1c3a5250d2b9e16d8ae6ab83003408a55bfa50e3d8aadec52d0c464afaaddc2af224556e6369853f088a4762adbc4450a8a4762a3bc08328ed33be1d983a919dd3a7623184169b9b373474e521b8922486a9f1d3ff27c54b5e28492d6ab6b186406655b3a04e55b2971c4d925c556c61d38f6aab5f09ac96f55ad813602742bf54938d721aac32b4e9ba926507c74d84f71d3156ae2fb85fd09e53b1676086311d8956163729584ab530b845b555a78dbe434aad2c6f32ac9568eabd8ddeab43127c22c8414ab3f37ec12d8e82ab3b2e5c2208b92ab3713ec28d9324862714041894e919d1a18bc748559992be0a844ad4c6d857631b40fe52df8a124b7aa19c681286510e630b8438ab2f07fc116559182865642acac19108f212ea565c2a3159549169e287e30f3249129ecc19527b14f4e8d19242a76304849d84f398c464f4a74ecf391d394d7e02b935eaadb55b48985525841e08b29afc1e500f532e61d98cb91e614c5600f801701111fd62bc845f07411e4ea9287928bd7117c3fa4011883a1464181862f0b8e4c54008800b066e1e4c3c78791101a1fe43f7935f0bd532e665c8e16a667101c7a153158b8e146427f841d0c5e0fd43da87b30de6207498a4cb9876a32e42038f4699730ed47a38cb91e851ef600987bd07e901de13b80ad00ed32e665c90d91cf932e620681011c7632e21eac277197105b6063818f05ca129ca3793330efa05b41ea55938c3254121eac77b102a1df43d787150daa064ca848599018e13dc1ea80e70ada02a42c7901f2319461e8c380e4a3cf063405691e6a03b163c80e90deaaab1b94aaa5591832211e486688b308a9437686e8604a40f12b4903558f853a094a87ec6c921f94a9e20c9385082905862e38101254d05260a4840108d503ae11390a081cb03940b080eaa9eb1b343bc877b10562054a7a863e8d0f17942c18686a39f031c8e7936888af12ec4598456ab1b031c8524b11962220faac5c66d0e251e5627d83610f2956268b39156ab0f0aac83f51c9838e03142cd883b239203a235fc6b30d7e1aac9c19096ab0b0ac430c8656ab07166c8bcc6d322f253f2abed57d1bc5560647388e3005d55fe2a081f284870414121557d9f3a0ecc7fe557b9f320ecc7fc55798d7252cc1495577835e06ac10a4f398366373479c825f1c61403e28084fb0a0a403aabac3b31d6d) (ReplayFast.packedGroup 6 0x103e1c786790bb2103a42ec18102e6216e8b88134881f036c9688215077a0efc20746f180724152337c3970b46036406a8187095e216c85f855d0aa20d2c1ef857907410e5e00e86f1072e19cc3378de710b7168ca9d485985b22be21cbc3970b461b840c384af0d8618542f248458322063c0c689bc8de30e5c0bd82cd0de219ac249846e859b06c40d7867705991ea61fc951e8e63063c0c688508de30ad446c45e58b461b8406c83df2a220d2a1cbc5a30dc2061c2578397217e16fa1cbc397071a168c37080d10cde16fc00e8de70b3b50d4abb44e58daa346a26ec5050631131628f81010df100ae0cd802a896b17942f0931c89331b3c25a44178cda4462187c6f100f50c3629d90628617355c6af83531af10c2624e841685fb1514151943e85cb065c985419f815a099c83e40b7832a4502012c59d2129007600e802480570abc17e401d908a067c933801d1242555426288a1033e499c00e8921061a10fca0084dc803b0b94184830b003a0dccab79555098a1274272401d816e21ac015801d01790b96184830b117e12644359267061a02dc053830f0f5221a41728441126a12744aa95d3247e24ea172c19f24ce0c34252847312620b944a7888b0c160314ae98939093a12442ce895112961b1c32e818d0e621fda3d4c19f0f5224c424e82df12a11ea6933830d088224d424e87a8861f067c933830f0619126643580b700560074197c3a501790c3e42d844110b9067e05b830f033e00ac00e849701790c3e933830d06160c3c197885926f21264443844312a625542c388f311d622261a88fc8910f216424c892705be22ba42cc32f2b990c3e187832f892e02dc015801d255602f2187c30f092e24d2187d267061a02dc22184970056007405e886b12190c3644384c5061a02dc015801d093a228a186c8a5016e0cbc05c8949061a0c3c45c432f910e1314452894110d2222405b80a708e621649b5832e914b221c45748a3846a02f2443c2db1149221615995b48657172c195485782f204da3d4c2df12a910a699b8314816f237c45488a3016d0b9617282eb10d2222a212c1f7042902de463842511520c241878931088224d42148937093e0c3418780b705b22322212c8a9118e228c44384991152233c4639231114624dc435885712662214364848b125a19743d484a508e606340a1873108491ea606380c50f51228e184830b061e235447388a3075a23ec6e148d586160c3c47988d50752379420e8dd0919f22a446789010886125ca7089349203125c48648fb883a36fa451c30906160c3418788a291cf0ecc1d388e691e70c24185830f1f4210747c448eb86120c2c1ae8dbc910f0b941758869110d239e185830d061e372420e8dd49153499c47388a9128d239e184830f2aaa131416f842912912356185830d061e3f6420e8fb4919f0c241868f8a915f42ec26248a9915224644a086cf115e24ac463c309061a0f12457c941061a0c3c1d288af129222e624f80b705b2233a457c8af10d62162457c493127a050c2398309061a02b483e88a504e23642454c309061a125c7c5892a91473e3420e8f8091430b7c168895111aa17fc44fc6d921a521ae0439466908f02b49b544e585be0b6c45c44ddaaaa1312214c5ff08290fb61c090b287171864329432f846e250a016c17f0d8500961f6802d061a00940ab8e4086570414122c2bb048a406c86f402d805a14047f7402d804a029c184830d078a00b47f7802506560e243ce878326450cae1858fb90ada00941d484dd06121394187832f069e4f84195892b2a3e1592197c3a9108e023c01f83170f061e741c5832f24ce24aa016c30f1fc5009601282131bb50096214830906164f84214834f005a009426e84e5003a21aa449c265195d22060d1803d011e47aa435d2f5011113b628491fe885310a42768309061a52ea426c2df15cd13b61d2802d0056007405e808709d91f3e824846888533ac4422842904e221ac93987cf093a0b6c2629555046e24d4ab794a712651f3e1388265004a13742728df92236388465192490c9a380c0f18e588853228424e830906160c3418788b905b20b7c4498869098a02dc44088a905d61f3c85d88af109a4a1c7c284291f3d213636590428f9f0314064884d0f9e228a214c30b061e045c2148437114921ae1848e2a908b0c24187841089e3477430744ed861a3f3c186830b2842243c1c08235118e0b4426243ed86123e5217fc0370a0641ac0de405b8ada0e9c2c5402d86120c2ca0a94670612237c02d8d551d2e00b4435830903de13c47d2402d8612227c276802d049e3ccc12f8e2a80b7519c46f889f09da00b402d824f1bf1016ea3388df05fe016c44f83ed108a0a944354845a0f613121f6c8df1d1621aca0084dd09ca21a42629133056239c42b281e91d810bfea3388df00b6227c17f825907d90bfea3388df00b60bfc96b81ef03d607842788f7b05063c22278c4dd09ca158c2b282332a090fb626e84e525ae07bc0f08f551dc2158c119913285ff13b4016824f05fe21ac0f084f11dc10bfe12c889e80b7519c44f84ed005a34fc02d824f1a91016e69f88eb1a9a14244739467113e4dc4a33830b061e3194489830d1aca35d46ae884509da00b417f828304a2350c15c805b118e0fb418c87830f1e1bb41c2935091d7519c44f826b1a69)))) (q (q (q (ReplayFast.packedGroup 6 0x2442445c54129e9220e4418445087e2512441c94d088624fa43dc485266121ce07f85c9035121c604392b290df00fc18a4865993a32340f38c8090c336740f18dba805b05f401645e589b61792428c19305ed11ee15588a287db11ec1f642fd8c1a0bf235fc6c10d7d213e33594589097031c8d247ab887e1eaa424c04511851f5636b94448ecb13f4a9147318132558a37dc6d729b1035e00e8217022e035a337cc990831038e0ca80e28bcb138c9f34025887e00922b9ced303c23512048c1930e1e404c855877b10761a7417b40298ae602448b780288ae7024401486dd035606bc10a91a9286913ae36e91ee805306c40d78091225221bc2758029036206bc04891290fa913ae2b98235036206bc0489129022e06ac10a80a709d64dac42782d5109513ae2b981af0362024489484730e2619ac2f282d511150b3614f904680530b3439881b1035e024489481ab046e08e410a8851014e50d4014888303260e9408b80c505a221840e3829f0fd21de43be87770eda1c543ba90ab24a6038492b883b119a19bc46586fb0d4255244248870805308e40d581af01220854a1a83a5046e16c41668731036244a433d8117005206b447b88c110ca0aec16a81c71dca399c265880110161e7439e8caf1db6558c1e08edd1dc611e495e42cd836206bc048912909d621cc16682370eca2302439c1b1035e0244894886f91a60b5445642cd836206bc0489129059a1f5646b82d511610b362758731036206bc0489129022e166c3ea88c105762194166886f267a14d447447d5836206bc048912912161f5445d44eb835e02440d8912905a213aa438c38d11a121be24188e2909311e441647318ae608dc2b98091022e1cc44388873046a1b4c42490cf0eba1f9c8ab959508e621bc42fc66b0e251cc639885728fab0b5444747318356137c0d684e7035e39d476981e312123c922b9c5730e621d9616a88968e630b442b9472584c24a2a2b9c1b1035e024489488c1036206bc048912909d70b6c44840918122217c46c42cd822e085c0d581af25da0852048c09110be241416d88b6827f36340ab8df08123045c42f81af121a21ec45e81c7059a06ac16f88f108fe04fc10a82cd036206ac0d681af1ce63b9476b8f0b09d63bec2b980910ea2381a09fc2cd10be0b7c478847f05c206bc0d58681042a1c9409f8731047202e447e858711c51c9616681ab035a06bc7328ed51db210342758ecf1da20e9c943413f835606b409f8e6c89d7007427784df09d6139c392413f803a15bc0d581af042a029c16682b909de06c426f84eb035a139c281813f1dc63b9c2068edb195e1ccc81690df1dba1c961df93a8827f0b3442f88f1036206bc162813f058e196c15c85cb08aa1f54392815f008233622e5c5cb255e1d9245ec2df1179243616f886490bf08d442f487b836206b40d782c7058a1ac49e3485f846e5554485890d10f60b8442f490d89be13bc302890f121a212a487c1b103564f3a486c117116204cc3ab888e921706c40d695ba921355542b049018a8216da47dc12329e121fe2ff86548ba30c741e441178ba2045c43f822f10c91746168887f022e1744430411790fe08cc08b48ed9b46530c6cb48e9836206ac0d68edf1cfa078c7a448d5818e53fa464c483208d045e43f822f022d167618e8372822f21fc08b88fd0ba20b4446b411791f6167443f88d50ba255dc0538851022e23dc441c2d111a5045e46c84a1032a220c47488c1018e495c0a082e70e1e404c39687a70fca045c9b4915729fa0ca4211847311da483c21d488385a206c40d688cb24ae404c3bd907f11062322428c85105a2213a47dc23110fd23ce7768f7d03c63a3a473c19328dd22d645a882e8b3b239c0d781ad10fe1aac116817327221672475c2ab0a821392473c5b90b3917460d881af058a0b1c0bd86b30ba116762ce887e91930a7c464459d8462167246fc0751add235606d85af0ba1233e1c091a6911b19ac3494883852e448a43fc87f111a0b54441488d836206bc43f912905c22232166c14f0599232616888ba918f16a411642dd8c2e53a460082dd0dca0b7c5ca42dd9616185ca748c010cae0ad416e8b94918b048c0cd82b5026d228e2a088a2917f0074a7290d0917316bca0148af92de259c220896a9153010c282927c914f00742ff86b129f64d52451c19710db1664272486b97d611fc5ef4869a34656f4843485d8a3613f40f1854a90ab2bfc8238ae8872f012c04440d1a82a21ac43483511ab5006e2d186e101a2061c0c08173095e0e5c30b951f2aa2175442a801b10ba02ec4ec87c28037006c3e1485583020e5c25785a30dc2061ca8f85d52aa2185ca7082b5052e034406a8173017e2294451885d125e2154471886d121601d436b94fe90bb007437084af030e168c36185bf10ba379c2bd8214914705cc06a80d1072e22942d1818129e2228c1ed8f8a914b02f402387c291471b842df92b50f85103e00e86710cea379a1cbc3970b461b8406c80d5030e12bc20785bf0c8e19342ae8551107a0d2c1ef83a11143127434a466f90c2213c03a88c48bcb234c23c88d0881f168c37085bf003a19bc1cb85a3030e05ec25790bf0c9a15442ab85e5071e217420786711bce44440d882c48df3147c37c488b915a11e445348879ada0d647dd486b9aa621a61ac835f1f05) (ReplayFast.packedGroup 6 0xdc40978521072e06642b38eef05e23b647764eef84760ada776c04b1dc30bc47704ee39dce3b5c27384e306e20e5c02590b5256a3b8c0cc88fb021325fc2098137021210140bc88b1072a11ba773ced70a4e148427384e306e20e5c0258199256a102c20682390ace564c32685ff026e05e40c1811d11621aec1278ee715921fc212bceed04d6095c70b4eed9c3e097c7954ee7872a11aa772cda303be36e2771c2390acd2eb6a558bac9dc3148c273819901de320c0c488d10fe23b760a58edb828e00ba76cd2b50db63a5c49e841301de1ab276bc371072e143497a4ed5a0ea104a768d3cf16fa2134767c43f15dd3886286837129e6012c7104e9d9cf253c46ea4e97893a4ad2747c0a107413a06a5e93e09cef51d491a4091853e071c0484e7185e204840c44e658d9e065403a95b69c57066406781889c4354fc4ec401d81de028c00e93409c0f44441e24e0387f24fea6f3c3f9092249926eac50d06e215926e8c40501ae23c40c44727894e0ba4221811b0e4e46ea6e7c19d1b93048c09b4dc38a123d826dec0d7045936ee03480650311367698f82149b37043c2ee8cbe998714246614d758a0a453a690c09f0311344e06385992421343613b9220837f141c12f8041251a49f4412873d037d01ae14c89f902660a844fe4011802201aa294c0110a51251e0088946915b004445648bf802222fa683c0112a29340e00893e299fb0044ac74cf78022556a673c01126e923f600888fc887b004421e4ce180224dca66ac01127fd175600885d48b9b00442e64cb7802245b2652c0112625322600893829907004486846598022196214ec011053931ce0089246960700445814c658022443241ec011107931560089108917b00448424767802242fa361c01111791aee008903c8d6b0044361418980220622356c0110baa4e72257c01100d60d220bbc4fb0631004667e86b5095e341c3b3801106ba4cd40bb86ad2182135c8c28c888d5b341c008835d0ece05dc3568c8282ef00440bb81e325bd1ab6683933502ee1ab435d92810ca24a7467344afa66a12bc85a8ce08d6b00441a88c73196e140468644ad80c246aa008ccd5002233f42568ca519ed12b635a8cd51a26171c6328d030782315499a934719c210746398101007634841fa401199aa4cd49a386b50d5a12b435d92b51a0e194467e8d1319c234346ba8cf706ae18bc27c841d00222ff26bacca519a91d363f6874c9aaf138c26d856295fb2bfc2208afc8d6b1ad466a4cb782ee3194681914d19ee102499f8d1318ce32da6aac7350de64baa690c10102ee32f268bc3750a4a158268ac2210429336e26d856099830f049c04cad888204ca652cc65080e340a63dc03703c249a2633c5051aa9317688f8294989b46ac119911e988b00dc0f092ba82ef05dc1388c7292230d7496b46b598ca345a0c2c35f25ad05fe030932082ef32246ba8c651a06366c0bb8409267e33020bbcd9b1aea05dc66085131aea319c0e1804d02ae31320bbcd9b0d6a05fc10782cb02ee143c0e18019009a441c63d815718b905de0bb815718e505de6cd81772502355a0bbc6b502fe083c1658d9b21b2341c0c281771af2345462e8cad188a336c183804d107e24446908783194a1cfc96681e9246e170413c824c9af3144c6bc4d9b84ea31ca6bcd293220d35d612d8c729a870d5c6a14d6599b254a48774d5fa26e07726aecaf115e611dc57c4d57842631726aac263227524fe242893e9a9b09b49434cbb808632ec3c04d498f66338a6a1c41d19b247ec94c4d358a4e158a2e5c2bb0b953326834903119912f7e5ef83a29a3708b411e4cd9883a41c2664c50704c2522a64cc44508822f72640c5b10acd31960ad8c72980317cc269906697bf009c2024b0ba096010c65d4ae7972a11dc5ce495588f212146004953927e2cba4a8ca670bce29924a7c49d0bfe44724a6c2510529252e22f8e9c90cb332443249498c224f424a3c09f026252fa4a2c31d17d5250e2e484ff0d0215bc2f9881d205a1d846364115822a049c21b49418a161934651493f88fe2c8a49ec66b275d24ee364858724f124e630b8652926f1b4c2db4935818a186a499c1730b211d7e0ca80c50da6166c3d887a70ebe1c5c3ef880f219e087c07480e729fa12ec93c85b700ae00cc1da856f09ee0d8c0f4858f259e2022423c483108d24c61fc8436925f067409a492d86a2373a495c8b1026901ae0358e809253156c2aa84f2924f1b4c8c7492184a239da48fc0d9005d246657290270a61245e0a1819108ad186e0ca9144822b10d4916861b049d0006000800b0229244e11992d08e5f1cbc19a4911a6c2070a2a7c4811b3515362a784c90a99243e01a807a8a5314a4a7644038806174c088401d803a51da486c01d2b55242e00e955c92130074a974905803a550a47ec01d2a8923de00e953c91e30074aa348e9803a53ea471c01d29c9236600e950c8edf00743b748d7803a379a469c01d23b5169e00e85a6851f007414748d1803a47b2466c01d24d9232e00e92628197007406548c3803a43c2058c01d0161230600e9124917b007486148bb803a428a45bc01d202122c600e8f6c805f007401744f3803a13ca2ecc5d908b61012456c01d207a15ecaae48a380824a3a44bc0410e4922461d683b31ddd223e0f18ff89107220c48f89170882)) (q (ReplayFast.packedGroup 6 0x9ee0d181a5034e39b41078ed284ab42d400e8025256a0eec203840d074a0bb41798c9d034a01fc11e85b11a1e33746848cf319d2147c3a64025803a01fc01240cf8b764fc2046c5790745009600e805f00ba42d401285bd0b7602340988e9d04aa104c2318647019e05f419586ac819f0dc423180250b7a143400e805d00c216ec046813104f6095476a91710046191c20792b5216a017c74e80cf056a13040258cb719f24f3c71d44638a1a0dc400e805d00c200942de85bb011a04c413d8255082642d402f8e9d0042012c2b293030a46101419592fd196d0cae233802c84f7564c73885650a46339a12ac01d06e2023409880250b7616f4030805d0a1a19342b2852304aa339c73842558c9a02420e7c6850995024611b82b6811b02341b8801d00c2012c28680910aca148c8439517004a16ec2de84c100be007c85a92b5074a08cc0e78c8904aa0ae433b865907460f1c109821104f60b0465b818b1d3a0cac2318c9918462d546078c1b128a277c0a180c70e4d118e7f78eb11e423f3c28183f78ade4072195cbf1183e30445ac8c2f0f562b1a13dc2c502de04da12ac01d003e0dc40489517004a08cc106930300c214342b28523210e0084129808d0982017c85a825508163a741b89171042a3cbc398813302123f8c7a28f2106563f3a12ac4c104aa1a54099899b165e283c56b82fd1609073e1b8801d00c214342b28523210e145c98185b10042014c95a83a505de32746848cc504a6132c65a880104f61cfc0e781df21b23212046c08d1a121a1467f408d804a08dc11980250b7a0dc428680910aca322400e80610a46421ca8b801f256a02341fb83c704260734309846303be01aa231cf050d0a3c021fbc3a308c6104a046d0b5003a017c74e837100c2143404885650a46421ca8b9303004a16ec2de84c10042007c02992b5081604dc0b788fd089a41dc2358253041a0dfc1de90b1129e0fdc5098f691c3e36e47958f6f1e220c0c01d808d01fe4d3c6714a1394262eb421f8445181639dc55c43f7a1623f8c6ed8e491e8a3c84183810107ee023401d934e929f4cbc6c38fea91fb19ec1d183c7042607343098a1311fa4cbc7f586851fdd23f60ef8eff1e02492c5d646139ee61a147bb41cd9d6e1a147594091804a16ec2de837109820074030805f0042008c85a92b50a1a23ecac98551026e05d40cd8233129e073447e8c83081e194c04885cf04a645c479787ad127e3c047b981df1d6507362dd86b10c86184c46c8413039a10141c9857e812342d447d85bb0b7a320c20786530b9e094c8b88f2f0f5a266c5828b1915062be40488ad6929f253c361484ba98e0bda048c091109507362be8211078d00961b884c1003a018402f805d004242d4286804b0ace158ca6488fb2b26138c01281cd15fa08f411681ff041e08441298f2f163a1eb477289f903be2f7e0ab8e1e93f3055c70047ad940a280c4fc89ff14121eb44ac41bf9e5e06fa58ec15b1bed073629184e30ace193415a81310c9e104c11e8cf7080a0bcc2338cb6804b14341b885630a2e138c2b390b511f6532400e806100be01740108053009633fc0e6864d026200943b341cd9e023dcc57e823d042e08b410782111d663fd46ee803d0a06077c0e64afd833604da012ccb7004a104a161c2c304191d362b6830509fe171c3a646f98cd60542262c40f040e2362207c2ef081e1ad2012c4670809007676b852300960dc485a86f9244e131401292b5072e139c773917109c600723f8d075279d007607880df074a0f1c00e8c93188e322c64792d318fe317c33f84ff24190076077819918e6007476c46f9898a3b9c20944c5804a4ad41b883971dae3b9c8b885270a2e037c85a840707820eec6fb84c51d51148608083050ada3ae46cb8e6d011e00ec2e384ff0df113161ea83051d4e364c7528ea11cd6171c27f803b260e15b40d291d287ab0c1475c8d971d6e3abc73685c709fe023c01d856d098904260848afc847704041ea402586e20e5c11c8024821311142218b1c804b08ec2908024819f1b6449e868d0d6e1ab4209402580960dc476b8ee70ace42d447d92b5072e138c27080250db2104c05c8bde804b148c2b38ed10a4e564c85a88fb09ce138c0cc8109025e104c76a802505e6033c6398dd0804b159c8b990b511f61fc457a8af30da600923f8c4e70ace04bc85a88fb09c613840cc8ee120de1fc4065802f080a062435b91d48fe3009c3f8820c9dc3139c2718ed9021a0b144264ed9819600bc20280b311e20e54052410983320422012caf315de2ba45768a7303220092768c2b50dca194a290c04b06e23b5c29385672b2608ec95a83971dce45c429184e3216a3a5c24b84911da2159c15a812f0a4e564c85a88fb09c60664290824f049a051c3f8c2ef1dc514868b884e701de14841778edd0311148629087f10ece38ec67c4ed191f6189c0cc813712fe194c0bc811d0dca093c16481bf837e38ee7689274837f3d147248ff1037e3dc211dc04b06e20e5c76b8ee70a46149c27181991db23a5c11d9087026e04741278e3a84773bb42b3823b0ace04bc77082b69ddb04bc29185270a42138cac9864f1dda1ad4177824d1c753bb627181990d6e38ec127810b1dc703bc0c44ed99dc63b9c76b85230a4e42d491384131db2564c83a8e3a97bf24f45ef83c69db3) (ReplayFast.packedGroup 6 0x19ac35a4dd58d661a4a4a2c6b1128937460a388ca8b3f16fc2cf85a1121536fe73880a1119536c628094cb0b15364e95881c09b174d946c54d8f838a076462acc9d18a9362e8da88c09b0f39247588fef1fd640e47e7494b8a521ef233cc6e10b76191c20745d58d6a17544a586789b071a9c35985be90d721ac242847917c93526850801f060934c6160810b04a533fe165814703160b1a67bc2f1116e00bc0c4810b05291a964788e8e81930324352454789f64d742a34ce388fa29720a2ca0113f6280c50489e7028a281a5a2ca39168a2a725e5cbcb19c62f4221ec43d1cf213ca5d6c0431af5049e0938bac8683187c1a04cf19dd23a1c0f18f6499cf079c0f68e6890c321846c74ce388822f3266ec8d9081d0a66177818880d70a64035490d805224343474cc58db616fc3599496996b1abc36085be99271aa498c4c8b98e6105263fc3bd270120a6414863898d73bc41d38ef8968b071c5a246798af219e2632c8b1026d317e9d18e94988f00a40174c2d803a55ac7104c27961a31ac5754c1f8b923ae2608cd7103d63ada607ca2728d628f2565cf390a6248b2035c06b02660aac56545d98bb21052216c5230c4909b62418afe837f10b40df826d1ca1302e30e91b682e706040b98136975b0ff421b43ff87fe127a338c6750ce224a25acc31d08292d566449096963b449c92e463f8d9a18fa588c6cf0d8e30b2509c5050a1251f4766494f890a309a4a2c57f11ed24b67f78d7106be3e6a47ec6b10afe1872440c6772755201e29984f28fdb0e443a247bd80220d2a3ddcdbb03ad1eae51382df14851e7636c8ca48e9b31540ee4727832206344b546f585161ad208ad07502291bb6903861f09e51a7e7098dcd06ba008a346c68d1b7e0d5c6e3468d86ba24b21a0c3410a651a0e7fe86311ff10f2624e83c88cfb5094721464b9b02362c1d38d828c8b19147168d3706aa38da322c64506c20d4c69846459a5e0d6c712461d8c4218742794613842e045c2d685a912164f222e2c5790d69170e20686548a5f191432586b48a434f346dc44c58b1a3e2a236c0290db61dbc347446b8a5e45a2233c6d90d1d113e51a8441145910b60df8df684930924279442b91b21b0a1fac4fd16224baa1eac4fb26490f46098812f19a90f3e098812f03110e2607980ed0311058e3f187df0f821f34215842d0d3e058c22a432b82f60604088430791761a32182c9050119082e123820b005d09ee98881b884c323c42364255840e15fa0dfc26b04de3ae20d1c6850d063ff2082c50700824cb207ec41d089e1e743d9918d001a0fca07dc5c7252d03d6a948446811f15b4ab34053821204ca012d08b0745008e7588ff104c23d1200ec01d00c2008400f8053256a0e941b88025081a101c1e084910776008c0a890d9057242d412a80fd01ea041407d81a31f8a023c7da41a39c66140c08088a2820b3a847e181051c6903d615c830301ea068c6fb8ebb1cde3af47558e7f0a3e13fc2b688728347391c0828fd9200637947a8850701fe2202082c0410a06070439987390e6e1d844068805020a3f6c9ca8f3c820b140c82f85b10ace189c7f4928d1e8503d607a8e4901f6068c18182b9011e385c7288e010ada140c2e481050a3e06a20d1ce411c86360c70a91350f76338a07ac0fb0202010407a81a3083a3f5428181c10e661ecc67183f50b8e3d020d1c2b91e7e3f7c9ab930d104d03d607d804102020c0c15c81a301ea140c0e088810e6637ac6d8876126ad068e07d804102020c0c0478503038222043998d491b5d03ee6fb8ea901f6023c76140fd837e37d407e81a284ab0af410a41bf9d5209cc1388e44834709540d181bf04e637da12ace5504e23af20dfc27707a9068e71f82771d5503f60d1944d01f9068e13980fc811f3784183808f1f9638e4752850702022202047c08f060e107407e8e4f1ffa068c01e81010b8e1ef207ace5b201637a47ee90011d860404182850704ee2202011c255216a007401292b50776101c206837100c201740108c6501ea066c01181be84773fc47248fe31bb63fbc11d8eb0837f0e942868ff11fc63ee47e78fef1dfe147c1954023803a09546328131004a4ad41dd83c1080e10340118dd31faa3f5c7e68f6b1c7a13fc319826f00760582011c01d04aa008c632418b853a093a07eceb71bee03ee2908e9e80470c142868371003a01840988463256a00941e08407081a008402990b504f6008c7e08fe91ca2378c20e8101011e00ec37a87b919c60fd47a685c1049d008e00e8061256a0dc40128e97092e062c07a819b0a1a04c4231827b060a42d402f8e9d0782101c206805d0042014c1d2802319e233d477e8e471ede3f9c7db8dd904de18cc2b684ff0a3e023c01d81bf047a16c42c58801100e1e743f686ed101a0e242e185c501f603f42fa83d1079e19f20dfc0cf046608b40ff8563041e138c7578253037d118e84395930a461592011c5c706e203d4098819b04aa4ad401283bb0782103428680cf003a018402e80210046014c1d2827b08c615b427f832b0a2e37542b186272b2625fc2d885bd1906162c46c88070afe203410784c50be233f49e74463860a393c6f08f7704de0404047803b260a4bca195c27b0b8e0c14067856d09fe1d343f685b1103a159c2b1823d0c4e564c271822d03fe17c4129820f279d))) (q (q (ReplayFast.packedGroup 6 0x411415b51f38a8216ca848c541212134c696e8d30a3df19b468351ed849e047409a51eb832a4772698c1d90f7634c462a4465821a11928f0c0ad01c943f6a7082b6a007166487e4b3996260b6456e481b903616ca549d0031d2928965498a25038e2ce23f8c7f108291af635886b90d7a1bb214cc299049d476e921874f1d45474e59982d915c5471e8008eb904ea37da8ddd1610e9e0dca7f0c3a907663f828a7d14f0b151be60ec8c550cda071464e81d903ae1eec62a801f00421be28dac9fb05a227f28d4c4931be5440602b851b2201469e056895e9baf375c1d38dc6a34b12144e14bf9980a110c5fc51238cca245a749c6cf1d2636ee367863696072c0c8918dbaa31f22ec34744af8022062425780d5005d463630e90869a434e94265409b813634826ddcb031b75167e014859e99c31b84014840f19c145ce3408d0e9887310c3408c40a2df15bc835516da87a514a71fcebf1c7d45ae2b792fea2d302741d0514fa0a20c5a8a4c47f184145161198ae4a2830a844f45101a202152289dc5fb0c0613ca899c83b03ca03a2898ccd5017944963718326a0d7140c83581c0a183430405e5123840e13ca860c099041215fa026c04d222539fe2808e7f063129068608a2713fe0a9c520511d8ade0bfa805d00b10d6411a88dcfef1bb60ed47f55119876a36e2886d2b103793af675e8f629e9f517c7a7444b8042112a884c40d242543c6713824ea1a3066c37490989cf3048c9168e7903b922b60d788aca18756644b74a05940a04cc2208a08a18337a45c682a915d103661f280d9235542fe78890cb1b7142ce64484f29d4716bc8594d3f9a7e0d6c75150b381b608b26ddd1f309e5189635a85290c49112e00f81511b7510a6214844a825304a487d50b18a161582856c9290aee15ec35d4ee99dd20dea851c17b0459425e71382528beb2b941ba45ef8bea13342f750959eea352c0f78e88a11711dc92d861b0fbe05943e6915a86f344c41bc5085863a48aa834cdbb235541262928562a087389c1284b7f85aa0b845bf503d8b4e0f7a81cd06d1d6940c620a845908313d4e33882c69e9f2da416c8bc69d7f0b6c1708b8e9caf03fc0808f4e84bf3d4c72b825f1d7d3eee3378fba88bf0f2c1e2845f011940767409220a0372e342a08b8aa0234934532500b85be2faa801c35d1d690a5614a8cf6911f223c782500184e65132403c8c3045a080c30e88069fd33fcc78081e31d653f7e645866e9fbb14d42ce4fdb9e0e078c7fd4c1f983e39f27ecce011c9a078c6fb4fcb9f962bac16f8b129fa32bcc16f8b2e9f9b1f347e24295804e0a540c44fcb85b60b845ce434d8b5e0d327e4cdf3204d3f160a184529f870cf41c784f29f6b244c10a4f6d88323ed420a4f2d84e232ba774d5b315c923f635c88fc9cdf135c8a44e27820e39ba1a0c3411175388e7748f6c8cfb388c746825f1e59192e325867d075a0ecc7134295852a052c8834fc1a32242727ddc41508324a9c22c93429f6f508c2e982998216041c14c824c9ddb04cc77689ff0a822c02776c54529cd30267768c09149614fc5264fb588ba10127d2c6d511a915d62ba85790ece55c27d1ce952aea365a12bcea70ba6095a289c0492226461428986549bcb1b7c6f245c58aea17127cfc08d26ee32927c6ce891d4e56fa42ec85d09fa4c3a7c4c8c32af11d36652874c87ff0ffc20a4f81891605426c0c0451b013ba62a28ee917853db67748a329ecb37740ab8e4a9ec32b941b94f51857a4b9c12946218c4246b27a1c4e109b2158a320c6410cdd2eb601f8bac9b0300f40208d809e831a040574f3f8d621a9c3284f3d9be6555c9684f339c92055c6ed4cdb89c6336a795c1af021e4adc102802e9e173e8c8368ebe9e133e548368eb09ddf169c1f24eed94722f442a08bce9dd3150c29f8a349dcf106420a848b0809380e13882591c35253e258894e881f1b84207420b835e082a48bc479122d2536090894c928709744a14955890625522f2c4e90bc92c463668b108ce719cc7014e219c420072698c5db1a613b961b795529dc300a42794c55838a3152386c0390e19067e241819e9db31b3cadb4ed78d9a45aa343c6cd0d0d3b36241933c84fb188c13e48d38362234a262c3a509893b0e8568fee9d7b56c47bb4249828e092275dd329216d3aaeace8b9a928f026c4a34ea7837e49c21d1c3c507463a5e24883ca98bf317c7584e8f9d1e0b7c74b4ea5890a2e7245bc29127de22da58ecb1d0ac93a867508ea5054e37a45264ea594520aa45cd4ea1940237a45754e9da582162274bc2e115e53a3e5e082db165d3a1e24f845d082939fe82885889cef1a045074249805209241654e6f821606225b2c3511ed110f609192270d7a10f2570cae115e60b545b24ae185a20b6c5704b6d95f62db416b8bd28d8f50a416f82d11449179e36385e70c7139ae50482e114cd39a6a1881328493081c12482c890b3216456c4e5585aa56a2723c4e90af610b435a4e4585a22dc26b3c84f02a134a647191189a4b359c69283a71a51359e1d983a91acd390e04f820c9c83104463983468bb3176420c4e3f95d20b7c582445b88b61052376c6ed0d6938ee47187669c732364a744e2ba76206646dd8e2b214138d636d86929c4b02841ce4df58ab213ca012c02509e537ae0c782f69bd30a9415581329bcb) (ReplayFast.packedGroup 6 0x3dc14a82b502a600a4097819901de499c4268189064b052c6e8424392a621ac49f8d5d129e10fca8740f780524d740cc91af048603da14ac1530a2218141fd935d081a066414a91a122124acc8bf4295a1b208e42888e6f0abe181427792e319460a5c2ef8311033208d415b861d05e20484715813502f601bc468829500a64cbc1928e5f13422f6c2a18541248d0c964358c292496110c60d847f18250a5612f886b18520a544a992d929ae493214ac79b129d090e0cc926f009e02cc4954153864a090c0cc84a90bfe4d74206840b0472159c86c8153046a0adc8fd8121026a01fc0418a3b1106014c4d082951cbd28ee15b82391476097a4d0d32f0e161504273425f8ace097c776900482a743642ff935d064a090c0cc84a9081a102c2888235056e47ec0908135256601fc0418153056e220c09082f1033202e40778189078e36fc0a38ae082a70adc2ef823902a628ec6fc41538ace3bb40998b2b14122bcc72c815313411c2e5f38c17088630aa273c54317d10c960cc84a90bfe4d74206840b0a22037c666866b206e11a40bc817b21c623449599185185a06bc27381ad074a0e341de9397237a220c3854243833212a42ff935d081a102c9a78325046a090a172cbd917c5090e288819904724d44097918500fe30b415b91fb04f230541728eed00a639647ff8ec11eaa395c65090c504850b9614b82e504be397c997936197b615042a190471719305615b8a3b83620a56141828701de0bc414a479b8a7e1e6c31e42e58bbe305414b936517b24b649b082e529ae14fc51d4bd9888a11045ec5365a83a2f8ca874c15a9aa504422292d929ae11e452f4be388f22f8c21f8c1497b311e45ec5361a80e159c96c853f296d4d3e2888199256646bc871934e964711f4591535d810e4d5e8d7819926ab04d408e811f005202c407b534f9ce24d3a9a8d1af0332438c73882b6a69f08d415b53478906509a982c1810222035252ec47f090a29722fac4ad0be9309e6138f35a60a04ca78bc5bd0b893566242940c9aa337840ab8e4e9a473ebc79a8f1712863eb2573cd591aa20eb46914115a45a045223acae7090211d29a1cd9717a3378c13b8d8483172f440c55319893a1062930d34702652746040892a939f274422089ce88eb2b9c23a8bba9db74c645794ac9890e4d0a070c19324c20382162c2c515923b6a9a3c995088226429a1c48314cd4cfe0f38eb4a12b425499f8d6f03da34f299fc1f103d63ad2195c22d065636f299bc33d1ddd4cd604e8eeea5bb1c1c005807aa56f091c96e51f989fa47e42a54cdd8aae337259fc4e9167d0fd61a983f4a1e31af49f54f51a1e2511a4d8d2c5256d25564aa89b09c8f027c7a8491f8962247a6f2c2ed1bc913c636984f08e5f0c0c39744b5860212d24a2c6b91289381e2bb8e4699bb1b8466e4dbf833236fa6a4c1ad1a912cfe2708e0687eb07bc1fa487384c621ca2e5c2590b95243636c890c8fdb2cfca4c433f8fda0cfc95d51499a4e07bc6ef4c29a292121423c8c289ecb45447b2532d9d1241b47b14fc99f923a8a992c24f049a042c87a5323985651ac5e1532196262bac1698adca63b0214040802e8d7b1aa435e5319832a262a989cea7261e04ca988ceb924423e72987d44921e2512a986c4832b9d4c2e0ff90a321e943c631986351ff5345e68b837c980f43c4564884c933b0aac151899c97ff389c12549b197fe301a4d3d45b134e0b444d8525da4ba04ca49fc93f16414c1e2419348a60b2c342208b08872f01841cb52ff804e044420083a0a5fb05ec35283e0a5eb3fdc3178ff2a5db169c3a252e788fa121c5dd52dd9d0a00ba01dd2dd007601046cb52dd9bee00f46c24adf95be0b4457752d3941e4b3e16f89fc8c83518c320461d8c3a0ada948c2f125214b3600c92c1997e138c92452bda6520e8295dc0d507c92f46177824a979b06bc9a087ed805e03543f645d78a5a175a5e4cbcd179e2f445c08a3908f62f2295bc02926022422568c60d15a1112e22590a0a56338a47268c2386c234ca547c2d1151d23de47b9226980f301c23e8c228bb7092c2ed82caa53319c4164528f88822c7a601c01522252fee5fd8c029eb309c412c8e169cbb4a3c72e825b1eb145268a48c2ea52f064425e529394da1214532528f84ea097470c46ed86821bb2946c01703852b6e56d82d115d13a962418ea48c3b1874733528ba4ee385c93ec2751e9949de12d825d1ca11bfe37f9020a20741d420a4b7395c2440c755844105a22dca93ad32915920e82938c0ad12b149b6a09926d06ba0d8c6a9526d9f320d7c6b742c1850a0a1c160802d031149a693a82e105aa2dc2722d2771c89499e17682ef109922d63668541116a18e2931cb8b05be2fba92ec2db2831491e1708bf09a5b078c696523f84b637da72ac2b30e9d213642c884d1ca948f682389fc90b3213442c5237a0ea104289bc1d721f644da5bcd1c71dda014c7f64b1185c20b545bc491f96221b2c3698c3081ab035448f521595d60b545ae52139ae60784783520d8c5e17ba75dcebb2139338e2418ce29d07055c6fd4e67a9c60ada61fccd119f20d7c1ae8c3e959b2b343ab89fe9a733a0c73381e91a7138c613882731c610b060c482c120850d063598340a40f3a8c11e51ff9b7a08f2722ce45171d317630e8c5c9037206ca3751fbaa3e)) (q (ReplayFast.packedGroup 6 0x46aa004c07900121c32731d2eb21fe4b6a710d5371c41397e1de903a9caf406440292a105b220d2723c56f0ada3c7a721c2e1259d38ae8c388e69c272b648d98af09bf319a48e24dd7a302433a6eac233041937466998dbf82ae349a6dacb0d1b6a2c3a68dc2111a3523a601488e89b6b451c4c74d67841e47fa6aec68b0d1217348594d3f8da218e269dc6db0b7d3496281910c99df143469a4c15982a416a46bc8d71e7d0a66157819b05312ad62cc859b1569333674886350c663b2a160c2c1053130e626d84d7187133260118cbd809226aa616d07524ca48ca499cc2d1265322e2c385b287030e048be49338676540449983e4989f51b43be87150f5e4e840734c2d86761aac35c93bc985330a43698e629853298c3668a648e531aa43944c1b92fe119a474c8e908cd305e2b781fc982b36045d64a6799de4bec6274a5d8d56375252acc1514ce29541fc8a5c982b121423c8a5b07f22982609d01501c9303e1319394980f0064010808897eb017406e4343868610ea5f4c17b26092f8e97393f697b30d0c8784b79851607620afc18d015a057a1d4c3a91de92dce351939a967f14341934b398db250ec8f78466964739347fd82771d692c4697a8fea95cf2c4459c44af960a2c042c38afa87fb12bc1fe8c0e8c43047409b428d851a18848db4adb95b62b2e16d8f5a947b523c74a42c39a4a2b9a04fd1210c7d00b604f802d0af60b0a51dc6930af619b472143fd9c4612bc1fe4a138ade06624d0c50120a621024a9ca132171253e65e9040927f06b4036802e91971a54894948c9163569c6b346f584521bd2441c5d32649008e01180f126ad1f4e13892208def403c37b8faf09fe3eb237bc4f709f23ec233ec2bd17fd0d561aa8e32882709c481f4325874e0fda0ccc4ff0b1e4144825417d9ae61c946a340b3a4da4a6c06840878bfe2282041c083090e220a041cb13090a2c3203fd28f0265008e03f81990fa608d403f81991b9201fc0cc80232952021c0418513250201ac8c284db1ee245c426b92bf27b604dc20a811d080a19bc77390311b6a2f2a041c2152952021c041802900fe008c0cc8239026e047445882050146092ca328f8b02fa02cc426417d8ace01ac604867d0ace3bb47ba40f7805222c2077ca3d08262fa2065c1df1de501fea54812f00fe03bc940819922e208d407b407fa952008c0779281082a06ac041807f02fa23c408680cb06490f8e7fd8f251ff2250c7a440cb80464a0420a81ab230a136c2028235019643f2192d4a901de06ac0119281082a0434192846500fe020c478817d02f610640cc918522e2136c20282350196519415b849f0db21bda077d4a9010e020c03f812f0046066411c8029042a03bc11a823111964684254918b29c2130435586af0ace122c0c48df3064a41bc1f193971d023912465c023295203bc097819914e2232c0c448d184e24a1a465c023046208d4a5480ef042a00a40cc817d013e0c9472188cb282e4b4426c8b3f0af6322c639852f1f1647ec5b98f328f43380cacf46f7882a4a449e495030d5911862308e24827704ec6eb8fe1075a3e3a2afc8a708cd137e8d1822d1d46503a1d8d03108090c8e28286f68297052c6e38def075e37b20a5c14b1f5a0ec4806414b876a0ecc7d4413b8f423f846f740b38bfe176423340b182fa05ec7139422804702c404383232566137c26d84d7010601fc011819901de08d411890a1016612a42c886a90d5e421c6038c648167021cab482390296008c05981990caa04dc091812102750c8e0588323230a008c0cc81370242048c05982390162021c0a58655234208d409dc06b1d4e157a058c8d10332008c09d811f023a00a405848d18332008ca34813a9107120c5974871980a3b5c5fa4843a60e2c8c9a445cb8ade172a3cdd0470bb73b3c57444af895e51ac27344ef8a7e53d2273ce23203512be20984e72645104e2a2854117cd008e0cc8023235e4d52200c32111610ff6a35901087f7176c8f6427d947e161c521425f9a7e0d8c1ab8d3a8047436401142438312389c7234023846a08e4043814b0046101c059819923f6090c254849d2566135c26c8b791e7e2432121c0290332090c15b80ef1ce20c944264243816608e4043814b2522008c014812f048603bc46892ab093d090e1e08029033208540778189013e232c0a3884c829714341fd40f7a5223b8a011c235005203dc61680b3082604bc14b82b7252209e406580230485032e043808303320ff406588cb205636fc0a5909d04fa409c56542438166104c014840121b2021c25793cf098208e4121825e80470664254867b185a43640598413010e08e4257825f00463bb402990091cb23b046648f54804712bc04382390046384c44189a108020b9212fcc2d21b208e412f8053265e397c9b089a0895f06c420090b681ef43640598413010e020c0978199056a0acc01484ef09ae143434a928301ee0ff4a7888cb095e025404f821489df02cc20982b3025e0ad401480870106066411c83fb25063cfc34880f707fa232c065902b0296213207bc0f7109910060cc84011086232a07bd075033203bcaab8c73031210140a584ef119502ce28880f7027221c40cc81370106103401488b101663d922afceed00a63dea23fc2c910990fee8248e20852b3d6491f8e7c82a7392c1388eb281ef) (q (ReplayFast.packedGroup 6 0x3b8a17fc22923550bce23e88ce85db33347628e8a834b013c0c3c0230179060e01185a30b5e08f20bac029042202ec16240af8c623942004c009015d02e69149564803b141c13b8ec6801337ac6848c9d017230ec0f0801d18a21a6c0048c6f02ea10342038d0f1f5e33ca0bad2cb18a102e626f8008803b084c64280b90012061c360817518fe1d1400e9381074a32740e282ed1876342467481e10ada346c2d882fe817300240ba80b9270105d6004818302ea06941b88134834b069465a8c9d038a1b040c382ed05e3008c68d42ef8a0631ea0d2c1a500de42a40d286c10d5e16fc684834f193a216c7798c84834b002461d8371015f32d480d4009a50a00249408a708013002495c8a710d5e1adc3478c9d05de0bc41798213041e312c62c8c5b18921a0415d8a248013334405382f305de00249688a67041e32b405792e119a2029c17982ef25a2299c6568ea7034a33b46468d1f0d02466a0d2ccd1195a00fc05382f305de4b445338865193a146c67c8cc721e502be64e8d1d191e078c2764009814e32b4668900f0d5e1adc3478c9d05de0bb410a8009015e34749708ccb03ce1b1a057c049076602bc6548d1f0d02284c63a40af876600fc17982ed015e32ac3408023047a16c426588090f160c5c1a783531356329a057c3b3007e069406f9173015d06962b78c9d0a360ecc01f8301034a0bbc17882f305da08f42d8858b1fc2453c40085c1069e0d4c8168c07135632c2004c0a7042a334401f8cad0d5e1adc34780090f2a0ecc26e8c37188615bc61f905489bb0ecc01f82ef05da31046768d1f0d02137482a4c41876600fc64e81c50d82061c17691ff0b6247323cac6af0d6e1a3c64e82ef05da347462081e90d8d00268078c9d01be3aec02b80091a3a07a43ca4009807e32741d9800919523d0468f400983d20022658c253254632c275dc03f186e31046218501293932b66568deb990a216e0c1817510b532b60d98a70981f078456fc509008a06f439d878b108121ce96390688ec71a243458c548253149c09446bf8daa37aa2f6c1151d7506ae28781ab0c9a452c35f95711ab901360268d50871732b456f428f8716174c4a09423220e1a2c34486b5051e2d52007c68109fe172415d856f181e1d843b1881d203217b460b8627001e158428b88728b131a0427f85c9057615bc60787610ec6200440e90190b1217b460b8537001e21ca919c44129990c962808324875b0eb482f4dad82ae36b2912d43b1a75485601a8fbca3ff0d840f4959aa3f740b440292f8929f04044a751ef9fe23c847a289431fdd4736a92823ca38b247c25d51b382ae3702600c68109fe300289ed13d09a606628d0c1571bc51646098859089bb1b1c03a89a686470c8c26e435586aa34ca89ec4ff0be644f44204c6d8d0213fc2b7883510021d86816876118d90fde15d83f698db17246364e9d89fe3a742f9513980c60db404447bb85121eea83cc2950289157e2ff855e86ef2b948d58376806f00dc6fb80351a791dae855876b20f1087e2cd821e92031b34480462385e2188c41e5065809641922a5c51906ae152a827c8bb0d253f96406904e80ef0d6403b4ded8506508a2e5c5030b95035604e80d5073d371e7e983a71f3237b42068ffb1b8e101c72688371fc93b1e0208105207e4b7439d4ded9fa60eac7f94dc79b8e3f4c1d58ded1d8d3ef607f85c9227137b61d583ad042637b26e3cfd3075a0e9c7de8e990426371a122c27501fe17241224fbd9fa63ad420684071ff63f947268fbd1ade463e0808275259241327dec3a51c9a101c7f281011fda55a41a7840d1ff60db47de841d26a6207482648a582463354452518b8d0217ba8c3d02d057207f2820d53120813ebe39d804104ee4892765c0291f5d016e280805a8c3f00e4765438b8d720e2a075c06501d50d0e30f8342816305bc0584cc986de3322278c19509e1201e0148806979b2f346f9514f8a02453a581c029160533fe1778cfe914b008c452518180524a6281ad03524e93d4e014918e916700a47a942578366095a228c19524b622cc32e847708a145fe13791cc8937126c34a510d87424cd41cd51098d9a1b245f8425f84be3ad287fce43146e0b6c50750fd81d243dc49b50c58c02156c32a4037806e010469950b99c9209c475840cb81963a6285bd0e9292615fa859c1ed25ad425e2878d3480130d8427d80089e2f3c5c2ba506580c20222710c04b0111137e0118e20890f121c2418bea80cf468c751806709bd37e615d81f880072004404902d0f16305c001905a8b5316a46fc505191fa46da825c78b069e494281bc34f25ad406e17982ed2023008c11e50058046552a7ffc0850ac5339e1ee83728583339c678429d853a0b027f0c56f20ca41627d8d1071d4d2f7e5ef8db89f5f3b7487a4bb59ab22ed27d4c1dd09c6425a7c7d17102712de635886a918aa2de21c5c6a9050e062a158c6e505620e2a7bdd21505a20b6c56e4f5b84662a527aac029114d3d260628ccf8d9e111403a8cce884b029c2124f1fa1d2524c3a649c79d024e5c93649c59396271422089c69de7140c6224b0b84de2c2a771c52506d6158a767c02306de26aa765c35f26bd355603084d098c313f40f78c6106b63552760c4fd1aaa4eda748c4fd03de4b52601c2af04791c362dd92ba8113008c04440799806) (ReplayFast.packedGroup 6 0x144889481d903a2094816873d03823aa44198e749827056c7594bfd832a43f2501c9fd14162564a838a0291532ff40ef8e7d1d2a3ae44548df697fb3b7c7788e0111523c1a4d2c96f13820a7c4d24bf99b0a38a41d98e4e97db008c2878049011234d42b393f100ba55548e64bcb845252ca50dc50f21b22a3a4a4c2310e6123067fa86811fed215e77f81df1d6120de28680d0903f00a469447f78d121a2c35a47f3888253f23ecc53506f51f1e03781348f7305bc42b47b7805243c429288f68f6b089c641451f8336048465941d18a3e07423cfcc4308091e4e5f689368f23304c9ec472d8ade37e21accd2706b2372a1a4d2c50691100e20186048e572f2c5fc843f088a2ff237eceb921b23e7232fd1b505b60b5450d45638b4e2fd2279c027048e0832266c50b1896158a264cc552141129e0108c5a836306c495b44a5a02a53f2251d2b104e24efa250c0291181122610b811711850016002865e88e300143964449800a1bf21f9c0050e550fc600287f6870f00143f942e9800a046c17487e30fbe1f0437e847112910cce14a89fe86630a749e7400b8a161734279400599f6002c6388043000a0d7c25284a108921f243c483190a020cc440f82131921001619880050912207a198c005187a002c1af8330800b00146828c710016010c25284a106ba4ce40bb4005800a207c0238ece800b001466f400b8016334a07ac19b0f85002e63880f500160d3c3ec400b81ea207c2068d010a22129c72f800b1a1633ac811934a86631294250933924a100160028cd319f6342c280838680171f1c07a400581ea1f1c67d800519a603d4288800b0f6a1e443db879f103e1e4c61e8331077a397c95a834f25863412198c0f5081a34042538ceb2696342a005d52118e1001625384a3094a33ec1a8833107e60fc4002800a8663129c25287b50f721e443c483310666132464b400b801613349728332903f31c441b8cf518a6207c20480f4906f314c41b95210f721e244208d0a906f334c62980f5081a335240fc1591a011f6e62585648fb354ac3e3c40b19e91ece27b8c6282ef0d740bb4793894a12841ac8793094e1294a8e4489842630ca1c3c4a7094a12841a884490f8a1f243c7878919a103d66858d1101ea33d4a9987b3103a413463840f581ea0e1c2038cd2870f344468584ff106e314c1c38c87008a122482d878d0e7a4172244cc711a1a122461e835f19f512261d283a719d6111e07889b0870f20dc1098c5281eb3444685883718a6340407a8cd3075e12243ec87891b86207a07acd011a16344441b8c5318e20e1c33f84a30f8e135c26c850d0a2a0c7c6828c8704ee1f6c1d5904119d633d484683f919f603d42238cdf257e30f23edc67f09121f6c411920d19f50e1e1d283bd070d1f1e81d87c71a0a33841b68cfb01ea337a670cc3d1a0a19fc67d8447103f084c64347c7869e129c25284a1256a0dac67d8c3d2a5a337a1c3c38719d5111e31784a509420d8c0f784470f921f1c3fe881f205120de41b8cd59a02056463848379a22342c41b8cd30d5e31c241bc837080e33d241bccd519a631c441b90d9190d335601f83b322b903d625284a106ae18bc07a92c299a3325c1994c79807e140463c4ccd845e450a160c2c11de10f6e1a583db189d332e6e38ff88e8b1acc3fa874493a3005400f89d0998f239c9f9936883cf064ca2b40cb83ce032a65bc047027132d686c864d0a1a32c401485bb2a2e159464783c70a4619647da4cb18c9a159a656c669241514ce9078533209d23ce43094d08197032c67842c19b460ecc78240cb8582032a430c86103be07b47814861a67e39b20f3c861195a23cc1d98ec903ce39ca479cd9903ce3632430c8f307662182656c1df03da36941d98f0c99573a0c6cc48a59afa35ec0f18d8880130024452428f80120a3a3ddc0090f7506ae00481aa879f00241e74ca980123ea2653c0091e2d32760048fde87a300241e8409b8012026a647c0091ab932360048f1e9673002459c429d80120a7233ec0090cf91bd600486f497ff00245ff42438012090a644c0092261112e004844a8ddb00243764b5580122d52312c0090c4932160049042915b00244564c838012389a2bac0090ae9171600485c48e9b00243a64c7f801238ea63dc0091c8131d60048e06929700244a545d5801217523dec0090f7914be004852e88570024215438980120e22356c0090d59004600480108a53002429449478012251a45fc009117d31ce0048d0698df00246814c5b801233f262cc00919a9173600485cc98a3002465b44ab801212aa627c0092055312e0048c88989300246414c43801231ca41ec00910791d9e00487668d87002436146bb80121aea35ac0090d690626004818898830d8c9dd4c3f80121b6c3358c889877018c26841af801206bc8564c37a64a44a25b9c1930b32031c62788e6951f49b482480d089cf139c7118a2694e300241e8944e94cf00242dd8ce0944b1d6c29f8b72831f06340c78a13804626d2489cea7254a3cba467cea5172d22de2ef95a690cb006412388b690b7012c89c4809a80a29ca400c0c7018a2a3ca6d4795871a0f9a360cfc325d91ade5758b0f160e3e944c746af84ea0ecc340913c89bb30e40e1447d8b7a16ec014870d2b8e0f94023817b042a2c0c48940d98b46490c06c43538a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80462c8214949b55c462e459f8dc2167c98d463b888218ec890923293a300a44e84a478a82383a51fc271296128d656b899b15061d5c5994a23a5164a0414a425d9446394412e8e1a9447096c93e4197832e06544e049f584ba31b24e9c39107891a0e7bf86831ee1273e0ca8cce84ab19d412a49c78a0641623ddc6cd212103c60788a70807300e48ff417982f21eea2afc0290abd1c1e26b87068ea3005c3a8401b8aba006a4d2c5ff13492196013886492df143c88f467d82f619f2458c6df1161254e02190808a2b0c4460a413b8a2a04ea489c3bf136121de2858c8e90eb0d3c4e3428d82420a32059c34f01651c2e5ed870a858b00a4162470789c64cda33ec16f0cf91bae6fb81ed1c99183e00d91268b733de47b193b31d1116960d684e303ba13a42e98c0a8b4328fc13e8961147244248f389ec898f1c1c2d089f5098e16922d0c22f0e0d131e3078a6d0b42299438381a10dd616e42638a4d0ad229a2307c5a1162e29922d0c60f14da168416c8a228b4b08d44b745a18c1e29b42d285a113ea12c4307929310ee21d411a896f0af608dc53445a18c1e08bc2d0460f8e0e008c4b789530cda244c534887710ea08bc4fa860f22ae11cc389499da2c6495a4a9ca2305aa04ca489c2370e0f1c1c51a490f98c6436a383c2db0265169616f8a348b4328d416f8a6c863f483c2048728849348c440b85a10e0e09246498d3b063e2934524930f244e103452387ff08823faa18fc7071926436484a823911e60e5c913831f0b4216fc3748d3b04923a847b88f351e5e328c75345a18e0e16ec48785a106f655a484a45a1921e16ec2d285a1235a23cc28a9184921f16ec1248a4d261e33b486c8f2f14011ffe5248485149d1c1e124956b047208dc8a295370b623a847b88f751eee3bac6a5948309ee146c1b180570a921ffc383890f1c3d18566c58d3a8493436440b89530dca195c32a90e92b0a1854288822f1b1e23cc50089131e5e0924a114953902e254c874840d0d223f2a4a9c13909be195240bd2b502711f7615b819d22a51dc64e789d28ea3009c04b8dbc8bbb141c2818ffc84f703c4a2789b114e24c540dd837104f617747b58f77036626747b9840d0e33195498945dd84f609ac07889b114e2513c04b9315069e06ec1b885dd0082216c38c8f2519963fe47e9850303821ccc8fd87368e3309ac020876503da18d439990ed102e40b478d8fb30a2e4e34419821723591776020885b03663dc41358fed1fde3ee40f690ed1ea210346c386851fd509ee72480f114e2387c13280f1289e4c540dd8a7106e20c7c70f89b1012e00a413d85dd0caa42dca708e39081a020c72545dd82663a8431a87dc84f7555409986351c9906ee078944f262a0d3c538858f244203c4962944f011606ec98089b114e2163c7b380971e323e4413d8e2f00821d4479b85dd0e3210240ad8faa8e3306cc4a981c104a2461c399427b9c5e01047d092f302021c6413d902d03be07b40fd8ef51f5a085c8d5458f84ca0ab61388e1e837703c4538944f0376387c0208503262a0d3c04b808b13623af4138906d055a07020ddc0f1289e4c5404b808b136206ec1328503069e41b415681c1008238a2156cf130e661cdc81688050b1e3c5416c8c16837703c4a279315069e025c04589b10376299c1329220837703c4a2793151362371ca1c863504ca07b4281834f037647e439c851b0ee20ab413c91bb18d5299e7898503008e3b3c7148f1504ca01043a881c11e621cec38e92f30bda3e4a346c68d1b8915ee30791568aef15dc2bd8766835f17e40d748ad8aa637d22eac98b15ea2bc457c908b15e51546426847d83fe0852182cfd10976411c3ef8af115f21f34a30401b80464c5460384df0aae154401488ad230a191c32682b5019e19e462488bf14ce4f3c1828647005222fc33c864d0aae461426f85510dc211f400d8ee50baa547a182c30508be3e2c990401b80365502456c0230f724c542ab85510dc2555467a80cf04662c0c45691f50d1e213267ad171042933ce34795a099e316ec0054bad9b022eb474a4ced8a22174c2504ceba35652442df4c4b8a1e312c2b04ce9a47607fc851427d84fa28e2670cae50a560f923e7c2830f9d32a688582b3026522761e08c888f9f020409881d7044e0f3c6318ca881f703ec082461f8c3e4e1a3a0c0232a3113c60cd90d10e8255542788ce10f9e04e40cd8023113933860cd8cdf9136334e0118139113b1ee4628489b809204e23e7c7cf027205cc3dc85670096313c9978e81234623ca3e7c1390046066c3dc8c51008e3cca278d55529d61f3c0cd90d10e8253ac01184f11b92334a278d269131a226c44e8b0515fe2c0491a84f1045e29d266ac2a32699334e1708a4317d60aa464c8f708f9f491c099414982921f3a668d1191eed32ce20682131ec9325e61c911e8c3f1e34384861e8dff1bfc41f4c9182424e62643c19b0a3e05cc7db4c71845e482a631c081010a3b7262dc5b321ee4782461cfc90442476a2b1c0291186158a62ac02918ca066c11e4c53a79e04ca3eecdc71cc106263ee8e25073a5314ad68188987b048c8f84c3393162bd4539958315e5269636c884e88d31cc423440ed81da024c05e433186623a9a122cf4b1e4e393c7fe82451fa92676020827125d1247e48f84bc904b430c4ce89a480a3) (ReplayFast.packedGroup 6 0x10ac98148a9833a0022442c67121d121c6241889890af048caa847bd86760e34598479d8d321a842db4771847a46aca488d3a8e9b0acc8ed900488b7116c74395a1237d1d1657c9047165d19d676e82ca8ca70a0c69845b985f208bc0bcc179026916961578d31279e014a266c96b090a25c2256d4871fd911862de8cf088b307fc75143ff801619248bd43db9bee38cc7268e911a650b062a288de802300441ed4111823a0442032c1d700ca33820dfc0b5078d063e95f90db0f7903564a288fd0859034e06a80d3031e42ec011912b01e21aac0b98d1a831f011c0118527033a4ec464440d381aa42ec011823d031e080406994e122561aac116896f18d5063e0c781bf01aa00a40428257833a31920c7c1bf06de035485d8023047a490c95a806f0a6a0a5c2c894e10d8a1a9c3559571073e3e2c0c782c104ae212c0e28ce91ef50b06522896311aa28a212bcb9b17222e648af89b4837f0354a70856681ab035401192b5037e084c0dcc9b1037628f206ac1bf00464ad47c58b410372035401387f504ae55c41cf9243058208f417d8b5519e50b0695a81bf1f162d040dc80d5004e095cab8839f2486336c0118029058256842858856858353ac11e425780464ad40df8f8b168206e406a80270fea008400c806f0a6a095c92188b90ece1aeca6795a10db245c43a68ea71f460b040ef94eb1405095e8028c548373008c1b78ee51e86159c98a93852a3d03560df8023256a3e2c5a080d51aae3d0c2b393150fea0e7c47d9243047a1b942668fba81ab45c40dc92b5037e2d047c584e926ce336c26d8fa30052020406a94cf04ae077c16091610b4a22141ff425784ae4ad40df8bf90046533c1a795af24e237020dcd2b522e206fc7c5845922c20b040dc855b0aaa444410a41b9837e4ad48b88ec32ae22d047c593671f460d3c01480d5299e077c5fc84c72b5e09ac0dc86331f3a3e0c39984090f1e33647c94459a56a45c45d681bf1f460d3c5a08f8b0b72149c256924308c217ac5e582270ca655c4858839b2afa113422c83cf1d4e2fe44a78d0d1f25194e95a8b411f161e7435d95a08b73564c0df92b516823e2c014957126ce16e406ac08501aa0f3a2dcd571256a06fc1608ec30052533c0ef84c70c664634285957c88c736bc65c8f4a853b0be414e41bf88c616e40df90b10a46142c9f6911f2ae200a40908293229621dc0788f64837f118c2dc90b10a46159c040850b27da55c466d81bf1d9e008c014865324863bbc81e885725764bf411e818122d24bfc17d90772549194e231850b004600a40df8ecf0b7255c447b8567069e177c95a806f0a6a194c45e867522261d1233acbfb0ee222a415186cd0c1a18e441788151dae21c40ca86749153301421e8bf68ceb2fcc66a8bf68b73118c28581bf1d9e008c01492b500de14d4313864d0bf245c42dc88570cea22a445eca491496258c21e8a448ceb17e42ff86430c9219342858029256a443c09082931f12149c030874d121619d4482849f286d22a6329829b1ec63dc47b48e89008a0d44214841d1ede41d479746538ca6267a42bc1731ddd194e5a78b4d087a2d2a323c59520a9118e0df8ecf004601bc29a91710c8e194c92191c7161a2c3c4c78a770b36118a329cb0722e2471a323d171256a008c29a841908e6471c6da45b980de2c34587898f087a2c1c921817307ca29dc2c98463818a2ff221ec0c70b322ff20dfc0850b72159c02492b50ca610f40df8a01161a2bec42b843f1612185c0919239083110f60148647010a3d0c28593f10ace1924a6f843d1a6a118c2dc8d57009200641278f2f14022c345848afb087e215a329c647010a16e42b38d570092006495a85ff0db206fc329897f0c3222f412788a914011d1685c8f088c8f0a5c04285b992da159cac986271aae012401880190b72387c6fb8cb1049e39443928e168b73159cac98049256a191c3a28f631dd616e42858a0b1ee2537c5b28b448e8b191c2b38a0b2009191e2b395931aae01240238019002e4ad4011806f144240146588e7b0c9e191c1118225049e1ad49e78f650e8a1ada510cf6311a23a22505c5672b26355c26f91db141632c4285817327e208b2505c0490032008c03785b91cf6093c9e786b692db159c02484df22c234d4159850b1f19215e4b68bed10ae3ac400a804703be39246ed8eff04d64c7c2568f21042e432c7f7496d810a137c7ca834f22263ac49c7878d0e7a224a42bc08900c22fb442b419f833e29ac1708a0a913f0c74533419f833e17fcaaa889f2911067e5058a33144228cc0118cfb1852131c4b68a63032a11cc24e84931496297c05684bb02861f8c3f2819f27ea20ac80982752192295c60a91e094670b6c5194a21ab160b545104cfd8a6a0df267dcb17217628cc16f8a6a99f342ac212821c8f7f166436987be99eb35544794461968211847c540d995ca0362646d16119190a36146927a99c7084c8d08e50999f03fc4514c8f94d22802636c49d241d31ae68a823c914713f445144dd89ba005496646c18d823bba62ed31723c1305603780f49817177c3948b3497b707c40f48280959315bc73f4a719d6e41b47cd4a6d8556150447582f70d46553a534ca6d14d22b22536cb17090629b451882db141129b658b847310be338a534c4730981299e248921e914f1274453869094cb)) (q (ReplayFast.packedGroup 6 0x29a4a51400b8166142c005889b0385002e01180290166142c005808f027205cc3dc84df008e35544d58c0718a2033c0cd8d1b0b7a173405e951711ee142c2b295170052455443b8c3f068d02f60148643117e103c426408f801602cc285808f0a4a159409c85251d9e006c7ff408f801602cc2858139011e183c69a408f816604e426f808f1de23bfc6d18ef71dd639b4700850906a209ac0ac914d1e02102477e408f816604e400580230166142c26f80cf262a02f4047801b0d76117c069408f8166002c28580cf017a008c98a84df0052545c2b388f72462023a05ec17307c9023e28585650a4631242d895170166117c1cf8f8b0e563dc46ed8eb11f9e3fbc0ef808e805f181442685cf0591002e01480b30a1604e4040800b0aaa1924321802f191a0bfcaaa8ca50d862214426402f816604e4005855d01a6190c3248555010a0dc40b98023005206bc48588c70b8a0f1405a8c54801702cc09c808506de0dc404081730a1602f42a990eb189a08dc2dd80290b7a002c2e680b30a1603548888209005e084409383c5098a31d4092820b1ef5035601180b3051605c42dd80290b7a002c2e687b90272142c10a81530d620354860890918da100a145c5bb005216f400585cd01661ee40b98c4f1ce210b40a9c83d22a902f6059813906e205cc01180290a16447c0698cdb2ae24fb436080bd0166066c09b811d02720204042802918ca142c9f680d306e202d474b83c5179a085205ec23d1a3608b410083a2816702f4326850b27da193405e914b0166193405e80292ae221da059c64d017a159c32680bd2296193405e850b27da447c01180b30e2608f4985864d017a142c88f8023005255c405987130c3a0a2c88393011ec902ce28580bd0c9a336c9f6828b162e034c88f80b30cd60d3c8d7828f02a63fd47808d6d05de3aca147c02310860a5414c8d1b1ec90a2e326850b017a15848968525069e02cc0118029052e177c29a83a509820c7468b83cb025e029c10884110bda29340378a2302663c24568926101ca1c4441586390d9a1b3c59541aba36638a20c4c6cf0c72448425d41299a7e20c498440bd846e00a4326850b056e02f42e98941050e1284046883d0cb222b456d40bd8a1608dc32682b702422c749188553016600a414b81290b7a11842dd876f1c6a1ad49da8473093a124c145840d081202f41b78131010a03c40d581891f160a5461341ab97d243aa05ed0e3220a02f45708295071502f6a42865e816700a4326850b21b249fc64d9281003200c487181ab056e04841728309051e2c741a780bd21ae22b433d849d220a15ac7bd85b1016502f6172850b0c9a06ac15b812124fe0064184828f163a154c01480bc86134364285864d21ba0b940d582b70612188c3db43098c9a142c17290d921ba1b6c93f8019111a0d1a172d281235e19340d5850b0046447ca5091cc83574a048d790d90c9a03d411b907b033606aca508cdb229610b46f28c7a835b140c6c941298c9a4b8c7378128825b3d147908fe31fde172c758412980521182036c59900d902f6274846081672fe46a88e7f236501b636685b680d302cc03680688167136c096850d0166094484e80bc8167143c09684db1d4e50ec39483450a1a13640d68129046608c411080b3042a0d3c49491b72a2601ac96283a5265901b61108233042e30e428782150a1a136427a867b00da228406993cf006e0b9404c92a685cb207498885f30b92307c9108f30817b0c2405e406989b604b428784d92356007c010820d04a20854034887311960a4601192c480d31ca487d84db025a46ac010825100d20a4414b850f09b2007c106821528760d1434a847300da03cc172823d279e126c2ac8854868b149c1178de5235643ec225802100d20be490042e58ee2007c962920a817b143c00c8027004246ac98f8231017a0852096c4d9082e569c29390d30cda2434096821121ea0b1c08585671d0a14342fa823105ca02ec765893f00c20dd2172d2c5017a492465b412d8ace14342878c6b046217d2036c34f011a33bc293808d069e159c36c806d00464c540698d55235a4584159893d078a24e49e98f9e80db0d3c04680d123461d3c0368919025a3d0c2b390970d2a10e43b48d9c8167306c2b3408d869e0234293823315ca46b42158837224d02362dd808d02720b9434a82370db610d435a866b0cb202341a7842b2a2e02cc66080d10a4a25acaa68344886b1ca4172c08d01661b6c109834f0856545c014850b08c221dc3ed8c3f0a46149433680d1081610d491182370cbe2b84a42834f05ca221a046c0b30db6084c1a7842b2a2e08e4014931509be011c61d89d918be155c285846110ee1f6c61f808d078609ea2abc239262a2284a27442b88560d3c2ab80ce885700a447186db08561a3a059c34f005216ec0598905085700a447186ba816722841a7881f2a2e105c39486db109e02cc11c80290b7610ac40b81391f1e4c5460389210742421c9188f8b14022b3c4c78b0d05fa04ca47ec4df027102ce1a780290b7631fca8b88fd128a105c0598b3f2ad2005c6ea82148167251420b87290db6213c2dd802918fe0d3c21580b3046e25ae45e90e6816708e41a78415080a008460380b2928b0d3c2dd802918fe2416a8b88771ec923f61a7922b196a228245ed09d1ccd10ae27184e909b6) (ReplayFast.packedGroup 6 0xa0c253924881c73c940f18ed2819f425400580f2819344d48308ff881373c940f78d44805b00b4699402f880e3aca016cdf703c2380200fc0290172038c064820f006e04e4017801f21ca426c29a800b0a1a0dac8e39485063a00b417c9555217608dcab88cdb042208d415788f723da08040bc926108c613fc34080ad1f7a3612016c50d0016026c80885bb0b7a11b42a9802d1099026e2ae9004805b081c58182bd0c39007e01787d7003e002c1bd401f82721f5c017801f06f60bec17c8b790a1a5554439911f0b7600b200fc02f0272026c28690e321f60a0c98f801f0a4e033c88f85bb0b7a11b4581884c819f15dc8c0820c81371f5c1bd802f8272083c06790e5005e135c28881d9050641ec011823d244a4c6c629916d058238fa017c139041e033c8728211005e0054a48935b03ae0a54126907b013654ec808409ba6b652446298023047a1dc42df86e71d1e45b44048e3f03223d22017c139041e033c8728211064e026c205840d078e4b44932934100ca0a0c87182b3055e4414017409b864e026c1dd8f6481370c9c09c88a1041e471c04d80cf21ca2de43eb8029078e12b40958473092e05c417c82fb0ca216920b8c29702e1026e09c820f019e43943eb8297002e007c04b80a3064e4d6c0eb83c7093a0a549168289095a11cc24b809b05f205c63cd8e8e819f04e4107802900161434067909b051a005c04b80a3064e0f1c20381711ba207841158eb8851b00a409c80cf0a1a0a342b295170ace083411b861d0a460afc624428d827200a42bb820d0cf24012067c50d019e4c7c5bc912719de007c624857719ba47d2064c0e3019204e2122cc111eed08ae6fb918f1d5d03ce75c8d7303d63de2064c0e3005202e486c80f30016032484d822b048a1a049098eb8848b4364079800b238e4364005828d080611b4122440380161a5486c8215198223a40118cdb047a0abc992428da1b20a5c5418215014e013c14683450266008c6018a34868b5554808428d8a1a08e411b899b15f203140f386d10dae04cc597855d2249091634a8cc1042908ae05c90d92136002c8e381790d0213fc115824503c23b4c76f856f021509166fb92151cf908ae6a289431a8d05e690986fc819302e486c800b238e14340e28527235643ec5728b79002a00841418179223e449c0998c490e1a11b432d8d49048a03241158e5081931a040648d87080e04b2115c6fd1e9a3ca472394791fad032631686290d022a0c0648b1882f3002c87d82830a4e143432795551ea6213433c88b31a6903ce86c90e502f20a0c9ad81d90042138c129821501e61a9c87182ca81e706c4141852b0ca616fc079823c83630a0c17c82fb1a6105e60118179047a360c662828c82f3436487282f902f1038e05c90d909be08ac07181b103563f641a282ffa1b20a5426f813113a2100c11b82fe8807137c86c9005042a03c477683c10747056c7f94345a1b2137c02580e303620d14044438b8096022486c8345842a0c7407842ff9926167c73341ab89be2f2c0d58d3b046e360c146c2c7109906c614688f281c7137c86c81b101c60b94a6041b189be436401480e305ca3f6402990052a7633b498d405383620adc86c82e510b642ec10a8115068a09c413d831d00a506c6172834504e2216c916828521b2008c09882af047a08549188c5900a60c74ab040e381c6137c86c88f31c3e3a2478881ab008209c42d882151eee09ec1d2916e81c7012c26f90d900de00a414b88610dd62f2c93d91ad00c206ac0448239246243440b982150e0e33ac69d80a70d8a06c44d38b7d1002056c071422b8172012c26f90d904560a5c430927b235a018427084e3051a13cc4698250849b10347b2422b8172137c42d90d9005209347448e9f1d6a3ac41ab822b1cda0bfc1a283898c4e0acc83a8d651d5d0d1686c84df1d6a216c18485111946103430a802314ba08f417d853286133ae48e3929c85ff43641268e89045639b46fb829521b2137c75a885b1d3e3ac473e8d431d5e0bbc2058eb11d6e3ad475c8f3f08ce1a0464a81c715050bbe099840b0c5e3ae2115c04b09be08ac93d91ad00c206ac6758d3b050641bc6c186e908fd0b96141927a849b012c26f90d9049a0b948d6806109c241bc1088d8317be49ec4a3828328110b967ec821102ae23b2126c4df21b206ac7ec824d0422055c6ef424d83c608440ab8da283fb103478341aba4f6008c28f823c817302e478a8211035502e605c8f9a83970b642f7410b8b924abc3b091e881730b9474a8e29008202e42b7850304e20704399873b205a1c740fe800d1941041e7b08d54817338a405c8f9d05fe0ae4083909d1f25041e1728e95104e1ce4406904c81730bfc1778dc105720b9474a85030016174c7cc8e2900820c247b1936304a2093477894ad020e042c13c851b037a0e2439987350e7e1bcc81081cb1aa6085c603834f055e02e2184c2e51d2a38a4020800b1f3209ac3b2873b0e3a056c7cb840925e63e4a17fc2bb1e610bbe21282e5842606aa164d17d245e455a158c64b1ef50a3e0ff88808517002c1584209a4ee0822105ca7f038e2b52104cf4d04ea3842100cacf14ee2c3c4c78a01205e2c320efc22f05f231ba0d7c57d118d05c64fc8da282a7161c2409588824b08046de40d5816a274a05ec0c510a2079c67c8776811f))) (q (q (ReplayFast.packedGroup 6 0x44fa1acc20d003a36e46c28da304de0dac6938cc91b96376c319835106b244fa1b5c01d1b72187c6ed43598d02378219bc7d31b0900761b58d971bb6361419b8de3000237041b886270c5e377c26f956b1a4e0d6400e43719bc2361419b8de300020dac6cb810526861ce44068faf1bb237042f7867f080e377219bcdc11966365c6c283371b2e0d4e1388d84866f0cdc1a9436ba1b2370219bc3371b810d4e000903f09fa0d360058dde866f04042058dd8865f0c44000432785b62c02185cb1717dd0c2605691e48343068418484a917dd0c261708b00860f182c0ca80ad0906478407381f1017e05940b38e9307ce057c217837f020245fc1db426186163f1c1b08f86837f31046ad83571add04ae53487fe81db18d47f940a3814603b442d88fb200a490c09540ed81da028c80282b521c6130c18881be825704ac86c80ed221e0c0c25f83110046000414a87ac8257028c15a80ed062200a44e8812b009640140df8edd098506fe000865e8257028c86c82b5052e03b418184bf0622008c014812b009e1cc449581bf00020a546478308825704d44e887c3014603b48878029025602cc1bd874f200a0d34092840082570c0c05190d9056a008c01482610c9e14342aa83070255098618180a321b20ad40118f3f29f204ae2a8823c8147028c193813900962744181837121d200a432a840b04c2319486c80ed097e06fc79788430255028e09c804b004600a463290d90e62028c10a412b82563aca193ccd3009604e207dc50701f503b601195c5064e14442e9832f284643647db92a523da00640138c070ac614bc15f831d01da0852197c3270ba6324409b4327ab8a3b54181c31108e60c0c14b82b521b21034a7091c700020c2691e8a0880cb490c0324125804e005c092430391fa170a177cf751ed20d5c7b842c3874a09ea160c6810359001e80f8006857b0d8c758428da9ba48643d5428990b63a7a142ca931d61093674087d284633adc73a8eb90d022b22115cfbf15ca3c12114c311027a140427d800b1ff108360058de283f72b9447941f9850a3eda0ecc39b073a136494640ef835203ba0ebcea509764cec3f28599102a2ea46458b90838307a416141a98a7e150c26341a39b8e4ee2045c1c3011505f627b90331a4905c63408ff081173a9c507407784e64a52017c1a31181007e4aa831d10d5003e27b8eb6800302e486c801f042e045c05c800f005e022c0b88221044e39d4030885b00960224758834f09be3ad474f85191bee01dc744863502fa3abc20e90ef0f8a1f2c3c7871f00020cda0bec40b0e3101de030885b009639e401184df1d6a3a7c28c830300ee04c41e78eb71cfa23c427b856f01fe0aec0d492ef0b821e7c75741718172007c007808b09be00bc6fb88f31cda05c426f88f31d6a216c74f8eb11cda39f46a18eaf10c20bbca7082b51d623ad41778eb708163ae479f84670d02056c3a24171805e022c26f8eb510b63a7c7588357022a0e2475a830905de04cc28885d31d5e15042448605083a34ec58f408b89be00bc04588f31d62022c02584df10b6471c14a85110ba63ad474f83571cda04c40b880d7100e508a0b8ceb7042e043c6418eaf0446336473a87970ade1d5416a81f8811737dc10b811700460a5413380771d1100be26f8217022e00bc011808b02e205f403b829482fb3f647f48277038105c626f802f011605c47ec817d1fd107062068fda82fb137c0ab88ed02f30f0407841718046012c26f8217022e088403b8131025e04ac0b88e4f1c16432c44e8d8482e3085c08b802300ee137c0b880ff02024cca0b8c0411942228c38d8ff90e72140c0e0412b9fe6392c6678f46811700bc011804b09be085c08b815b1fb23934727822100ee13f47058131025e385c14a90cb1b0a32244a483a51c7a1a141fb40778f9e0e5a017c4df042e23cc110802f04e2010403b81ed1ff23c94281856f03821ccc39d902d0e3a57040fd407780823c447bb8f750ade140c0e088a30e660034aaf402f8dd6387a007c01f042e02e401b802f29024254067822100160914753800f00ee022c78881eb1a89022e27f82170ade0704399873b205a1c7441981fb001a022c0f589491ac5022e70f90731a9501de1228f3b03d642fa007d481044239d46fb909500163a9c122850d019e022c1198353001e17b473e402f817201dc017408b9d7208ac69e402f9bee00bc2068c12805f34f46fb8eb71d7208ac0ad802e80ef00dc00f80b900ee026c8728221042e08c4045409b9a6607bc726408b8136042c2b7850321ca022c0958d7304e20704399902d03f20aec15c8d4705064a92095c1ef1ff607bc20683a2821746747fc408b904e1cdc4028733205a09dc2b790cb03f64524045804f065e419a03bc01f042e02e400585dd021600b484d823306a6521492180770ae605c40f08d7304ee31f479d812b1ac505c6783827718fa432c77c8da3025702642ba812a80ef00b401b8211238e070439c8737101a20146df81e128f63c1c77b8da300ee3002095c3bd073d042e29382290442143410b81170466447c69a864f0ece19c4095800b0a1a447c313803702fa4f3c08585dd006e070439d871d0e6640b40b88f4b1e1e41cc2b7800d03f505c69e785dd006e0704399902d0e4a3ca43968ffc821717747058e4f1ca215bc0858e168257) (ReplayFast.packedGroup 6 0x5407684df244202e207fc015001600348e340ed802a137c05c800b001a16c40018eb71d723e8c63c8787100a415a00ac00d00060054064c1571bed00ee7588285003b0d5c1444015801a01e4007801d007608cc2d880c91c9e3fbc07690830e6a1bcc00a835d06ae02e442d8fbe802b3b0400a40ed8002223c1ae927b0506330c7a540c98192003403c800f003a48c4098803b192608cc11c85b100060e941d980b90002012c42d90830e6a1bcc07f8549069e03b49598c512ae6446c26c936681ff145c8d6938c81db216c913834f14b24acc3708d768193003403c800f003a08dc918803b052e08cc2d88003009a392407f80c920d61cdc39a84cf0ada20143798e3d039e392c08b80ed0001045e2a4949b06ba0eec05c40ff852a0b947ec90830e6e201472184ca81db0d7483640799c9a01360ab800280733fcc2068ffa801f13f4007401d803a00e402682ef0472324c00e834f007202e41cb93270466000403c804b00524c5412b4079992601bc11c8237098e421c41287ed0d9e065422284bd0fca404c07480c5228227aa026c85b017100e6119800d003a0c4474081fb003a003401c804d09da3ad2026c01d001a0d74758801d09da00e61888003076655ec1ae8fee803b003411985b1000600e40268311283e55d41d9957b299e07b442487350de60072026c039001a16c400180b9000201347ba8e8919a200f48418f730e6a1034379930f0a99013601c80010172324c5349327098e4c3c20680ed223500e60068233000616c401c803f283e0c5c3c687870e7a201402680791d6e3a248a784cb099e19ec1ea854711e6189c31891ad1cde3ae203cd27320da23cc7538bcb235a34eca9d8e6e809b3ad44498f74807316c405c8001049200e475a8ff92ace1a6c2b687371fa620141dd81cf1fe500e601c84fd007a420c39b8735100a1bccab28549099e145c2c591ad1e0900e675b84f70072200c37992eb051100e675b84cb20be3aa41dd81cc803b4bac00ad565045500366a8801d21b202e4001803f046608e42d883b3001a49fc9408237041e005401c856f229e055c958403981723c949ea8d4500723b4c1bb87711c7d003600190d901720ecc01f85b1001900c69c58e74803b002c2d88003009a436405c83b3222600c4006c20f22d6382c3578f288007000c6cb801d001a376c6ef835d066d0036106800d1bc216c400e831100062eb46cb8273002f4174160873909a63f92006c079001a378c00b801d0006365c1888bad1bc2417434087390e6e1dcc4028c771ba6008c11e82f505c60ae4968821480f3000c6cb8bd1001b000c6cb801d001a0d4c943400d8006007418883a5213e2d0400691a90429003600e80ff074a034c6ef80031b2e045c1a7800d022e03fc1d280d3003a0c446ed837300f2058208bc01d213e03fc1d28023002e000c08b8db9047a301c10a82af28463cf208bc01d062203fc1d280d31bbe000c6cb8509175a07b40de87350de6045c6d192051bb5045e00e83111bc203fc1d280d3002e2b94740827c81ff349c6ed811701fd005e00e831100062eb46cb8ddb002e372c1a892510f1a1c240c281991a4e045c96d4199803a000c6cb8d851bb6005c6e58351198636bc0c285d324a21e3439e850906222eb40cc8db9016606f41b988ed197e069e0118c06833306146c28ddb003a005c6e583510006365cad781ed0699061600e80031b2e376c00b8dcb06a236146868de2822f000c6cb806f03d645240598db8802f005c08b8db9003a376c0018d971a4e07ac0c24117802e36e46ed80031b2e007408b8ddf03da244208bc0171b72085c08b80031b2e007429290b501a60dbc81385af074a0e3c1ff8d4d1bc5005e00b8ddb02c3000c6cb801d1b0a09c4910834f06ba159c6ef40ff803a0d7c00192d71b2d005e6ed801700f300740598ddf06ba189c1888003175a365c159874f1b4623b442e40178c4e00740018d970a120c445d68de3056636149a18161112e376483a8dae801b42cc6dc40038006083c6c2802301fe36ac6f08db9003a005c6ef84fb0086099c03c8319229a285c3c187891bb20034816880d0812305c6f18521039503fe00b801d06220d3c9e58cbd1d0101e68a88ddc8007005c6ef801d041e36ac03c82b90332374c001903501fe137426c84e90af2368c8c293931a4e09e437f400380f20ae46f0856f003a005c6ef84fb074a069c6f1800320cd069e00e831107960e946f080171bbe13ec9408d272796361437884091bb20b848a641999bc2005c6ef801d064a437c34087531bc61e2c940883f1a4d03fe1079329004640d426e81d9074245a47518e8518d2431c359829d047901e600e80171bbe13ec18880791bc64a046bc93cb1b0a36bc07f825b142d01e66f0856f034e007400b8ddf09f60c044a18daf09ba42746d18dd91b0a146c2e384d52099005e00e831100f2444c059804d1b0a005c00c8de304de083c6d589430d0215bc6d78199049e092c1d28f8b09d24af2137c0790166378c6c2827504f2007403c8d850166378c8898017009a0c449568daf050e09bc26985c71bb20acc09985e103320e945a08f8b194e4e12137c01d00f202cc6f1911300620134159820f1b561a042b783231d3a0d3c640407986b201e46dc8d850016378c13783590a1e00741198de1223e425c3408627069e)) (q (ReplayFast.packedGroup 6 0x3a9c1599074805b4a1c75c8c011d6d005601180b9074a556432085e508324c642488115197a005438c8c3b004632f460380b9001a0a5c1e294b5003e08f401682b307fa139c1ae900a805b11f4129401f85f60abc0c540159c9a3fec9d98eb4801b00f400f800d002a37dc1088078803f003400a807d0136005e0008311036606ec8e395c2801b026c000831100fa16c401e8017175a00b4006808a802f0844119803d00fa026c0008311011a005c7278ffd02c2343200bc09b000201f401e91c7042202346578737100a52bc2d8805b002e08cc01e807d0136011400f8ff701e63f5c9098b7901320efc3fa8c48811b01f401e91c701360004a57801f047216c475c8eb71a7a08c4340808d13ad005e2d88016813708dc87f8237003e0234005846d082e5372045ceb71d721a04690400d801a02e40168fa2808b007c04d800b22a2011405c804f003e14340008473005e1a54045409b808a000405c8473003e436405991c7005e1a54507407d8016007a022c0c90136011403e85b11c9e1a1469040c9813601f4468409b807a01f423985b11d6e0734a578d2080fb29a400083af00fa00f475b407d94d200041d78311074a454400f81b30466002c7fe8273244206ec0b04079803e005426f82391cea01e41d289b1147901e675b80b9008616c48b5403988b6127a00fc01f007a3ad401c82711c9900e603c803d042a007c7fc8f251d6a16c401c8045195e45bc39d83a50f16393400f8ff9007a3ad4281827b1fda4a7c6b74039803e01e401e8ff91e4a15bc75a85030b6202e400092a901da29a401c4079803e084403c403b819e1a041224037814e226200fc233007600dc0168001002a007c03e8d330192392203ec0370006007c04d83b5007a003c01d802d00024d1405c801500fa35b42038d69081a3ebc6b9407d80fa0d8c01b809b007600b401e80b92236101c206823a80fb00ec01b802d000201f400f40c986c601f204dc03b006e000c0168001007a003c06493450e6a1bcc39b8805002a007c2d8956720b2133c6a2854906c63c8201bc0c90076007c29a85b101fe00dc1d281071c1634cc04d911c820f00dc1d280ff0a6a08dc064803b003e00f42d88e0b020e271c405873d21fe212466280b8806f00ec13d8036820f000418881071fb100de07f803b0a6a026c07f810b007600f400785b1006e34cc0de8c610e6a38cc37991452aca3802085c03d006e00ec00f803d0b62308c0c280b881ff14d409580ff24da03fc05c803b02164b5a07fc535007a003c01d8041021606f439a86f30b62007c09580c90e6e201407f83a5030a05f4ab28a69198a1a040cc837b228a07f47804199846e1eaa0c2c34f24de471c00b8d7306c63fc207fc03b003e00f400782390b621cc407f412b807a003c01d8041021606f439b88050192007c11c85b1058603fc4e381cf12263c8a08bc047069e26ac740410b8076000408582711e5a045c39d904b1875045e000803b062214d480e410b80020c4401d8535007a4394572824c81ff417c4e38f1c81db546c13992f110150326108803b003e00f400785b1000600540168001268a1cdc39a88050de60eb40648549099e145c2c583a501da03fc03e8d6281ff16342d1914501d60f92076c01f0076000c0168001007a003c9a285b10e6a1bcc00a956500fa3502064c003002a3ccc1b181571a65014e0df941a807700ec001803d019100ee29a803d00a603b401d825e81db03b405c885b057a34f2076c34f0a6a0c447af8c3b277d014e01e8df70a6a00f40768d3d0466084464980291d6203fc05c8001022e3a242cf805303560bfc1c540ff807a03b469e801f042239d42b782390b620c44a57914f074a06e2076c03d1d6214d401e8df700de00dc00f82111cea15bc119800f047216c4076800121ca0c448a7929f228a0e9451e87831d3e4b143c7805921264282076c03d001e16c40768e6d228a398c74f401f807a007c75b403d8426003200fc10b000213f42d88fef003e000c1198015007a35c41b1908318c203fc39a401f8256042c0008535003e167c263401f8a6a3fbc6b883630172360c014862f1ffa103430a80b9081a3fd49118239081611a400f412b9fde042c00080b90a6a324c014885b244e167c263862f1ffa10349118ff5265e0c7430a812a822f14d414b8635264e131a085c04509fa14d42d88fef06ba042c782888f23965592085c02d062214d40858233020d042e2d88d71228a0fd47df40ed86c6440206cce890c6a3ac203ec0030b621a6c39a86f30a0615242679567015a01f2016c003002a00341198311005a0364872810b01362b941d98e8104e241b206cc00315be00b400a8ff91c9e35c41b0827125bd00b601680d901d900b60768311002a00341198003022e05841d993b306aa2b9401641619ac22b9484d4117862200540018adf125903b60058311002a003411980031ae63ff4abe80ed28862b946078f0681ff569411540d98bbe003406c80eda38e41b206cc0ed0622005400680030766427c06c909b25ad03665a083a5046603645bc85eb189103b609c801581da005400684df0172002c00180ff022e4a1c6fb4117a50e3adc3578eb881db08e400a80ed069e006ca8b9315001a137c5d680b90016000c1d295750766427c5a0957d270a0e847f3844d17f209dc4a740ed81fe) (q (ReplayFast.packedGroup 6 0x177c588802f0bdd02be2ef84df06220004057802d1d4e195409940af88c2189c0068567015d1186313800d005a11842b382ec88c3189c230846308ca137c9874465820a1cec3c5800d0172370c1d280d3261d118e00685671ff5118629a930e88bf00b467a40af9c9a02bc70f43f385d603141f9445b8552150448086a30bcd103e1fc893110b61052136c59928e1017e0068c9f01e20bbc6f6829101c6404411380b3052e17fc15b81d5072e0df402f91a31d020a541368bc8849f297420740bd8b3602f2071c45b0cda003407185d305de093c10890f502f60a0c22f8a5d0e260bc222fc45b01c60bbc2e993b5049d038e33680e288b7003422d845f202109b6136885488bf03c417c87c288b708bc22d821101e20adc47d85fd0bee46bc3a784890459117612c8e1088b70abc07880b3208a102c1be926d15b5045e6e39006805300a498e40238046045a0efc02303bd08060118200889b00a4487444b8052221221dc023099910e601488a6832f008c0cb4435804628d2219c0230b4110be01185d4885b008c9eb442b804630ca212c02918c50d260118348881f00a4299440380461ada200c029209d0ffe014910c87fb008c8e643f7805241421fac02313890f5601488d6878f008c6b343c180522f621dec02317e90eee0119260876f008c76d433f80520cfa1dac023289d0d060148340875b00a435e43a380521bb21cfc023234d0e7601191a4872f00a489d438b804645b21c4c023134d0dee0148eee86ef008c98a4025805200921b8c02919ed0dae01486a486b300a4632435780461c9a1aac0290ce10d4e014892886a300a4495434d804621121a5c023115d0cde014890a864f008c3984325805223c20b5c02302d50c8e01488d88617008c62843018052169a17fc02326dd0bbe011930085c700a446642c78052486a160c0291175037601180dc857b008c4c4429d8046266a149c023131509f6011898c84ef008c4c8426f80462652135c02312cd099e011895684af008c4b1425380462562126c02312b50926011895e848b008c4d7423d804626b211dc02312b908e60118972846b008c4c34233804625e2118c02312e908ae0118980841b008c4b241fd804627520fdc02312f507b601189b683d7008c4ee41d9804626ca0e7c0231399073601189608397008c4bb41c38046276a0dfc023137d06f601189968377008c4d141b98046272a0d6c02312f906ae01189848343008c4b84199804627920c2c02313c105f601189e282c3008c4c14159804626e20a8c023137904ae01189c08217008c4d441078046277a081c023138503fe011899281f7008c4b440f3804626ea076d0d906f9038e10882c681bf09dc07d40cf8a1e1582034c00b00d1024650782d913f5017e01484e109d20d2c777402d80921d040118cbd01124c54603805f00ba4a0486c81c3041e136c01683cf01be0244ac980ce8123436404840df8092022402e802d079e070c26d820f21b24a0402f8023180e4c5465e82af019f105420c8f6d08ba10ec0a886b12725024615b922d1ed900b602481c309b6083c86c8213250245c4044805f0046301c65e87410a26337c278819d019e037c01680910e520a4a06fc4f11482324c6c19225299e421c91393930cde2db2067c5130092070c26b90d9042645c43a08023019e21d45208bde805b45c40118cbd21b200b2048c65527b643fc92e8e8f1bd20aa42a28683088a2be43409008803700342b3401186de149485a80630046137c268813101225554159801b22c2034c1e28011047a116423240919dca10cc1b7806309a233242b38237228a159c0488c491e7222f415f8214819f083c90340c9869e2a3a04dc301222a31e2046c2a5054e131a045c491187901e605f816725ed016e2e98235055e508c60391ec808301045804045815a000a020c08b008a0104ac582e117dd011616a8b6e8083008c03c8041011a127c020926300822fbc4e483a500f22f840a1808d17ce065448d891d24b61f7c3f287eb0f9a404c1179461033e2a8c00082eb018a0fcc07380e900aa040c05480ab22ea21ba020c05b00f22f840a1849d179e19ec239808d17ce037c0568003258a084c1088041160201148e385ff0bf610243858f59208a4c92022c21305b60b545c58b6f0dbe08bc33695a7008a13240cf800b28fe34f2020c191096e3fbc7588f210fc215bc390815f008209c40d6408d8616068416f8b8a80f301e4a28808b864e2e2a03cc327171601e45f7807d8926217a03cc3271716016c5f3923505b21f7c5b790ab045e4ca455181f7018a47f48ef8bd5232a2f3a02dc0231391013611181ff190901160148047042219d201ecfb11e5d00b603593da802b008c60380b9074a003400a92810ba652bc01680b3284637b474d8287055e253482d823d05721e0c10b81ff205a00f475b95351ce900f6276888f2a6a038a016c0b9002a4a04a5783a500163a6c82d878d0e7a00b470f8f2d1d1100b600a83a501724a040168df7007a30ec026403d802a4a041d280b9005a002c75a8df7295e3a6c82d87850de61e243e48e811d3e3ac490286351cda43bc6aa8eaf000605642048eb2805b13b494381ed04d6002c72640158046301c1d2800d002a159c6ab802d11f619ba016c00d0ace02e46648c3b1dca04f428a951f0f121e1c4068805005a) (ReplayFast.packedGroup 6 0x203cc079172d026e5cc806f0142026c1e781471ef50286050808517322e5c01480d1079e035c23f40d180de284c0a693470c3624d40638a95204e2e42050c37f01a200a4050809d079d03460978131172e2e64369806f01360f3c2558147172a448c5ae409b972e284c05f817b0c3601e623988cf23864d1a032ca2901a62e640378a13172e06543dc847f00020c441b98329239e2e4481386d314260dfc1cc8b95268e245c49a865d0cca2a545ce921916b900ee01d83cd001a019403c80d1092e122c1ea407980ca11cc149803b079a003457a80c700f22bac1ea80ad09162bcc369889880f30d3c18e807900ca125c579800d15ea0a4c01d849115e2127457c865d2b220fa42398599031a031c369937b06520b241c18143112a46f4577832d07d610742138d1918ae335c2c1809a80f3019424b8af3001a2bd42488af1093a2be432e959102861b4c1d28473014e41f405c81011975019603c84c101a20c740b88af910a61304579826d08f22bc401d80d102e22be4032813300f20c740068af505260dfc1c987bf08822bbc89680cc84db01e426080d1001a2bd457986d300760a4c063803785920dfc01b85d082e301e426080d1063a2bcc01d8293001a2bd424282c906fe0f0a068caf3052606340068af5007616640638ae904da2be42429441228e0d6c30d40798526063401d83cd001a2bd457583d5015a01e4275836f15f101e61498aeb015a00ec0068af5018e2bcc369887080cb3d54348403b95da003403c8065097e00ec371806588fe189c0068065248501e6576817100f20a5c5748303001a0c1457792431b9e0342182cae90266106c14b8303001a2bd429f829313fa159c0358075248621a46b743038266003457a829314e603142cd947310321c540c6875b01ce2bcc056842e80f305c4576807915de52e40354079826611fc19f80db0b5e182c1a7800d15ea0a4c57987f308821f8c3ef87e50f821f3440a89fd23e624042ca830315d62844813807900022bc41bf80b7233e1bc2181c00d15ea0a4c57987f30fca404c3f087a30e421f8c3e08441015a0c0c183417195da0edc0068af502661b34149818d02e20cfc579844115de0cec09191bd12620fa457884792b220c14350831f1fba4cea19fc00d033a13049c8803b891600ea0b8c293031a04cc0068af5067e027c579912b0dba3fbc7f68af9001605c204fd179278a1a8c04f433f801a0cfc57a43b7852606340998ae908560edc217d55915d50ede0998ae90856003457a8293015a0edc0068af50b0e2c5c57c442b801a2bd42308af2863f00341ea8087026610ac59a812306760c7c21b442b95d60a4c0568af50906063486687e310562bbc220879100de2bbc3058139052e0cfc31f403b962e0f54575829315ea2be4056856905b229cc56c81ff1d4627f4001902723b6084c2239035050600ea1eac29315e22bd45758aed07021ec438b830885e7031c17943b7a42e27f21b7c0c7200509b6574829315e6021c099844527b21f9440a8af504da2bb429f842b01a2490a19fc54113f903361cb93a680cb0a4c57a8303015a2bac1948af30da60edc099806515da031c2cc937b090a11e4066406581a22ba40998439014e2bcc0688ae902662be424292350fbe1f34032831d23623a5c1bf8e1280cb0cf41b7901108b201946548085204e1864432833e86df04e4808845905660192181c0d115d20ca45798af505260edc1a48aed06762bbc1818133010e2be424282d9202e4dac56c806f14e607fc7518e5502710d264ce936886071104305843102ce0dba068c0d115e60a4c0438133065239944fe40d186522bcc1498af5076e27f403a85431db204cc579829315ea0d3c19486d3076e27f403a91d90bb6547c1f483f9085d033657c89a515e1032635184e4810f157c04395550bfe1a5418186d9109e119c33486670cda1ca406694e907aa401415980d31672230c05c8adb0192034450d84d7069208549e793ad098a4a1a05ec6d50179126e09880a2864702cc0698138840f329435a8cff040e0c8a240c6cf0c750c260c683088277143c09d447f801a4042236c66d107111a62ef9276846f08dc73d4305869a0c12217c3b7085d0b763d482dc84c7098c7de416d96e605b2232c2632429118e13a858888c30edc51244298b5e16b443a43fd850608b21ecd0e1186d0cfe1ec833e86df1294477427983aa40420bfc53f278502de05b94fc82930cec312413da0fa059444c40658e9e019208acfc1029104164a88a08802b002c008c4df001a034c8b88011020a4f3c08a864080230054006836f1dca159c008951e820b137c05c8015027a003406983a522e252bc82d87830f1e4a1c75c8df718be3a7c0bf8105083641c4736417f89be02e400680d322e237dc62f86411d72319c73e4105a2e2137c05c817f22c239f413c8952802b137c05c8105001a034c1d2928709be02e41fe9171295e041400680d3074a14d475c8df71d622c2c00a863301f2435421485c1083619ba1fec00d22e2034c1d284df1f1905e600683fc820b45c475340158c660d3c01694af020a177c00680d3074a0c44943834f005a00340698015183d0416282800d21aa17c41a78823005a1e2c82d83a501a64a2475a40af801a35b40698ff2805f177c1888001005a137c057817926da3acc0828739101a))))) (q (q (q (ReplayFast.packedGroup 6 0x180c344868b0bf60e5c29483fe801b00340a6449b801a126a067c00d019d010600680408147003405140ef801a03ba105c00d041508060068200895700343a640d3801a034a0cfc00d033d10d600684348867003421944a9801a312a253c00d095d1296006891e894300348024467801a25ba201c00d0805118600691c488a3003484b42f1801a0bc21e3c00d078d111e0068c2880ff003403f4439801a139a21bc00d1a2d10c600691d2885f0034604442b801a3bb2213c00d19b5106e0069570882f003437d43f7801a52921edc00d29410f5600693c08787003488f43bf801a2b52122c00d04890ede0068ae286f7003453f4347801a2e921a2c00d156d070e00681c2837f00340df41bd801a06f2195c00d163d0c8e0068bc2860b00345954303801a2ef2176c00d16cd0b8e0068bb6858300345624185801a06120bec00d02f905860068160853700345a74291801a2cca13cc00d157d09860068a888497003461241df801a30aa0e9c00d16ad063e0068bae830f00345584145801a2c3a096c00d16e904960068bc4821b003461840f7801a2c9205ac6030169038e0b68423198d02d636f824e812b569c36f82af18e5024e0068c96811300341a2405f801a018405d804f008e0224191837d001a02241098b1700c20064023804f017604e4071805f068e1a2c344832321c646bc2fd860324da084487a942f016a2b6a02fc0610176022458b8047009e46bc09c86030cd6124ca058713001a017c1784089962e018402780470032084c87180892b4e0c0a044c4150d2a124c239943b285e4f3c09c8297235e043436f82f901ea1ab2030c06102720034044849d030e024c04a8213162e084407b829705223b2c2498061010e049430185fb081a1a24345800b01c602d480882b705c61bd43a840b5845e0be483d8d8f06fa252c1bd80b4824b0844044849d05223b2c1778187092611cc0308b17042650ec39493cf021a08bc36f80f50d6a1764188952700020512086c03b208e2b8207bc00d030e024c1488ecb05de441c12592c12876147c17840b5a1ca41e2044c00d01121a5400585fb0c0629740308211010e084c05a9011056e03dc61a827903a60b041cb8099064e0c141c78c47074a475c14d80f904c20f6c14a8cbb017103de00691af05e102d60448b170d2a17ec9078a5d00c208440438de505f241ec3e18883016a009c1a840b5842610141a38311025a000414a8a04811304e4030c2110112018424e831d14ba483c05a800d010253ac765817305e250dc8db91ba816b0034030849d241e2284005860301120c7405a8211010e020407b802902623b2c2089437021a310c0929011044e399a092c6df031e077c200833d049d018603080f129d5018600680d30422021c109901100c20c1c14882ef01e209ec2d48ecb05da10241719107024a0caa176cea705da04ca092c763072d0186006901114ba0184092818680c31a54301808700c23b2c177830501e209ec88383f700d63a22044c00d010e02246aa8c3b0ace0174148800d114212743018a5d049e1b7c17842618c8a056c13042c1858215fc77043a996fe04ca1d3c00d165e161c595431b8a02414c18d4399818a03049c4436f877a0f3a19fc89107523bea196cda11b4e0e9c6cf408f811e28e218fc48318b90c5606180e8860f0efc22343058132061a08bcfa7088e045a181c41721ea07fc80842dd801a4df4808429b8a624e7c116429386ee0ed206fc0b900ef43646a58f7709be01dc7bc840d1ee6056c70f40779eea13dc74480011ee218bc06f8f730cfe01da06fc001080e3dbc06f8e1e84db0034136428b8c321b94145865684db55542b341d780aa015c927418f855e08bc89b41718d4e44aa057c5e9015d053622c901081a3063c292852d0cad01960328fca815f178c8314065962e004e0068a13172e01940ca8b990da6004c06884bd0fbe1e9c0578b910b324da459d814786521f62057c065028e2e6c42b8b93172e284c5cc86d3032a034425e87e30eda028454a814d056600ec59e811b015d053603280130271051e068806500262e645098b97032a28a42a0809f052e04e2068c06501422a545cb8b990da6284c0ca81471d56048c0a6833b01a246f434b893109760fa41bf8b951f9a1f7a0a6c147173601940098b9914262e5c5c880c71452150400090a50622465a0a3c06500262e645098b97028e2e440638a2900020c441be83750a6a0ca4852414780ca028454a8b9717321b4c509819510ae2e4c01d8147167a046c0a684bb0fc61db4057414d81a201920a3c06500260acc09c40af9452184414d824105022d740e2845880cb00345cc8b971702284c0a38087173a1b2c0ca88cf145201d42a180af03ae127c03287a9172610fc6b54147972e284c5c08b9b145201d44e78147018a3d6a0a3ca13172e2e0422293d90fca404c0ca80e9018a2a543678ce517222e64a8595b88233015c01940d1972e233c9a389a51d56048c19d89308143085c23f409b82320c3a03cc59b018a1b4c0ca936926f612143af4033806601ec72b870480cb11fc5cb8b9900262e04069806f14260654921902706520dfcadc8b9b010e2e745149245087e2e4c16e951f07d21142009ca29069e2e5c5cc806f14262384472809b0f72019401480f900f2405c30d80ab0152030c009878d062a) (ReplayFast.packedGroup 6 0x46445d3837f0591004e095809d008a004a05cc0a5178e04ac191809d177e121405382d926d62da49be8a98814b02e406b866b014a2ec48e886730d52460c1d640a5813a2efc09583230cf62a643af80c501ae12540528ba7240645dc1bf80d8814b04ac54c80c50646166c06b809d177e1b4c0cb9241014903ae90791d081b32e3402f85d081af02745df812b0646004c4238a99017339a40a79218813b02745b482d9162e2f1a052cb8d2422131a04ec0a524be02940a78677091a11bc1bf8bc7013a0b2a052c323014a2f1c5cd814f0cee04ac9be8a990b36031449d880f215608740fb82ca814b123c904409d82560c8c0fb81ff1532433c3ae90ab0f5e203c8be893b174e2bdc03240918b3621ea031d0bb08fd012603780df008e0d3c928878d0e7a3cb470f4047800e3a2201cc215000f4a04003401f8c4e021c0314007841e43641a780071142007ca168063114243640249113074a084c6718039008e18bc70c8e0d13ea396a023ce611c1e250c70d403984ea029421880391a463d743578db2807318bc2a08e771ead00c65638199126a30ba017c435141d007e86c80810092109416282cb28c61ac435386b3003e25fc02490d90102518c00f800711424614889818b210e076c117930f24b9007e960801f078d001e1098081041e01240178419008e05ec00393291d960b2c0b8849e800f00bc8c284d90426083c0238031082a0d3c84e800701a61bdc0248ce30172024404e80f901ae128409980d9007218bca5d8a0081b3055c6d940b9814a0ac4325955515ba051450081330576291a052cc671a463e6c23181571b5102767a68091142e36b2048ce1d0c9635fc70494331c21001e0178415213a461426c8213041e011c01880d3000e0972018c09d254d001e20a909d1cba001c3178ce2800f338c0178415213a08248c284d70426083c02380eb09b610640978297069e11a4031867b0e52021c24980311cce1014117842d079a09d470e864b000e3852031c84d2aaa0ea2023d18509b613640408415026204bc14b8049079e310c212836b1eda321401887290c2e338c02380631cba18bc1d44063826600e4048404782762b9a01cc62f0a8252ec0a2403181a642f40188ed119c647bc1f1928b253900c67c5806f1446100a017c0d3042602041078049005e0b148c284d709b605cc01891b71abe00e40cd884d287605e201cc1730f7210541ac8dc90c420ec405240318d521ca487c884c805f084ca318029069e106420a87b902e617940529031080a373c09180390cf61ca485e839b0172000c2b5803f293e354200ec0b914e241b4018400f842637dc00e834f005e0e9475880d906da02e43c08787100a018c00a8eb501fa18d4744800f1d6e011c1e88c4701f2285c1708211106a39d206cc02f002a167400e402f9d62005475a8df701fa18d40788e88803b00bc188801d014e30ec62f8041002a37dc75a815b0a8203640ebc1cd008201bc14b81311c56289c02d8332805f007405c800109be49bc2058eb11d6a00bc313885b2ab246f49974177aaaa112a0adceb101fb3adc0ad8eb3005e02e4a5781770f0e20143c1902d0a6a3a6c1838ea9147a4be4812402f803a0c4420680011d6e003c7588eb3064e3aa42058eaf0512152c3fc83ab01f9007600a8eb51d72075c05c8eb10c5e3adc00084f9003a0db474f81f10a9500760eb80b91d6e007475c8df7005e11cc33f86950235007600a8eb503ae02e400e8eb083af0054188828503ae3ae400a8eb50c5e3ac20ebcdf71d7235d43c4880d03ae3ada0f8c7fd101a075e8e3918a839f080c463416d83ae0c5208dce3f013f019c85d8bea80cf073c08d806f0082019c49a8aa7013e07c2033c11b005a027c258847300ce21ac5828c2d1e5d019e04f80671691046e04f8b49059a04e4033c067160a11cc258886b090e1ea45e98bdd0236019c0e78041052e0ad45c7907f02da1de45eb876d232609045b842cd813e2d2403395550599027e03382b30272019cac98d5500ce00b404f95930517345423f409f85660a2a033cbf1013e0fcc64c904507f2019a04fcbf11692027c1518a42813f2d245f881cf0082065452185410eae027c5538c99098a01bc8af8bd70b5e036c1f281cf0082065404f8c9902462d24306885b081e019e0338be4881f103c1fc85df082211cc0c444c58246073c020806717ca24c4194874f098a56345eb44c581ea116472241198232087a25fc3a520c50fce0e7804117e24f643f5877f0da6065452191dd2b0e13145534067839e010423c8055154e019c0f8c4bf1691015636995950fca205480987df21561fac0a18479032a166c42383f3219e23fc49a91dd24f24cc402a84f70065019e0a1847900821b4c0e78195148607c4033845683e3073c02086d32b2a1f9440a9013124a248c35086630cc21e742da84f70a7208bc8318b8f119207c48f0406794860104ac883e9208a019a262c22f171d019e1bf81cf00821b4caca87e5102a404c3ef87a700ce1a5c5eb80010702495ca8483831341019e033822f03fe391225fc22f059b290c1668b8e897b1a843ce87b30b69112e04386c708fe1134225923a895f06a40cf40078ada31dc0039054895b12740a643ff943a0b544ff414d892619ec0a6856b081a017c00180b9007e0ffc18d8d5087ff000c0ab8bf8829b)) (q (ReplayFast.packedGroup 6 0x74017803a804b01bc0a3401d803a028c099401d8c4e02440128193003a2c5c06682df033a00b435f93910efa2c4c38a91e1015a2dcc03780e723c62c6449780bf150616ac090811f204e130400181dd035e50aa068c42521c5024600e809105ea033e58b90fe81230244066c01d162e033a048c091004a007458b819305ea028c099842b1bd24c2440d8779094e1d1c03a8e2b03ea029c0d9855108fd028ea70801c8123556400e406b8b0e3fe2012c025005f42ec00e40258076007458b82df053900760358091004a0074017946b1bd2094a017c02f004a007403582df053a024409983bb088a09f403f80ff08f20b4482382bd052e113490c407f892603aa017c02500fe0244099806b003a064411c859b005d01ae0488133004a007403f86d30076028c14e807d01fe56543f28815019a01aa051c09102660074012807f246a1f9440a822f00d701ac11c4091804a021c14e955505be00ea035c7bb04a500be4758252804b009423f807f01225554099859b003a06543ad802f29d60abc566884700d600bc048801d032a01fc3698473093a455c8ee8a0080d700bc03e819b0dbe0094a7582af0df20a5c03f80910b3600740ca955502661d6c389869514ba19a42ef8603001651741d1813a805f5554099806b004a147c0174091804a01ac541808702661b7c00e819500fe53ac0cd89e7052e0abc2a08a25269a29d453d912d0246020c10087c72619020e24e88a10c061002035c025003a01fc03589e72aaa04cc2a084852b12451c2c38a7914ee020c28f8a6e8107009403f801d0a82065415182fd269a29d453d831d01aa035a035c01d032a01fc2cd854f0da6121491a809126d624d448a87df23ba13dc85590cf1076015c019819b069e06a41b1835b06c21b9415a80a3118a03447c24025845e01fc01d806b003a0654369815705be11e404392d301062ca401280671a26466458c402580d6007423c807f05be2ca4041847323322c643d48b21004a038ca354025a3320a5c14f90c515ae04848879593022a07541c98395026e05bc0124157803a0654035803b00fe04cc0ab84730da61a542ef8a6d08f2281c9be865e82af04cc03f803b00d600740ca86d325a615046f4847b14da206c9a691f70cfe2c8408d908f163101ae03f801d22ae1fac3bf8157045e00ec473806b1bd243fa035c01d00fe08bc01d91570fd61dfc035815711ce0a5c42c815b247605bcae2415ba1d2002c4bf4157803a01fc8ab87eb0efe017c0ab822f0076239c0438de90cbe07fc90c8215000e436a0abc01d00fe455c3f5877f052e239c066406b845e055c00e815b15ae00ec823808700d5056e16f80cc82af007403f91570fd61dfc117803b208e1fa415082df0266021c507407180e20c520a2c5370b2e4cf209dc07f003a09dc53d8055163503f63f187c123720ca41f083df017e1acc17440f7867646f206bc33b024e00a41ba40cd845e00ea03fc01d019a04cc367807f007606f40cf819b045e0dec06289cf01ae0a4436f94eb055e1be410580f71076042410c857101f90426056887081fb00046d88f0481ef007403f803b037a0334099822f033e035c14894eb055e082c1df82970d9e06543ac875d0eda1f9c92984bb2b2a0cac23980eb01ed035e00e80cd0266067c0de807f007608bc1bd80c50d9e0654242923505b2477c44c87df0fca0edc0a280a721561f3480980e901ae4ca410a80f721b203e68cf837f0789035e0de837b018a07dc1078219041607940f082af1d11033603f9555007501fe06780d70266007403f87eb0efe561c0cf407f82661b5c0de81950faa12ec03f84450246010488b84832b2a051407b8673063a033206bc087019f0b7c1484037818e1b4c01b40bd888a05fa021d02700020dfc1c8838f0622115c2399158803b010c00e803b017a37a450440bd810e3a3a021d555060a09bc5048043003a04cc1178a7d0b3603143dd8819101e1c54855913280870634137401d803a4364109830504de282406b834f00860004001820f01f200ec23f86d511ce085c3be877b0f5e205405e83b318f22c343c183c5205a0dfc9c5917d162a036c2d584ab019e04cc2a08f24817b0c14504804323e6542409984ab16290076182826f141203f402180f90076064c00e881b1ae207bc75b401d8086282407c847f000200741d383b301b10076137830501fa0004114804301f200ec06b834f021201cc36a906d062e1e0c816801d03ce000c1cc9024803b0c1400080d7069e09bc02180f9007602f4188801d03fe2b82084ce2b1a7a0ecc83640fd808603f407c8a0881fb010c03780d7060a09bc01d86d529fe02fc1e7842515c1035e021830504de2bfc06b8a090a8603f407cc30504de08bc15a82af01f229f207ec03b08fe1b540c988d510962c540e2845915c1035e57f80d704dd03e656987570265010e021813881e302b406cc05f0005010e06c804915fe0c14099853f00de037c455826f1ee204240c68e1f1b92010c0cd803b1036139471586a30b2e16540568129096a0c6a06ccf71027201bc003804901be2bfc1ae80d910fe3df474683a7250d036600a813881af01d450440b98092352a016cb171bd2283a003c007005902962a284ae813b06040fc404582660b545bb40138172029400984911e9e02945e3809d177e121409583232326) (ReplayFast.packedGroup 6 0x2a640098bb9032e496c3f290130fbe1f343d38477025600945d3902706fe467a012d14726d2009485340698086004c5dc803f005a2efc095800d069e015454c811502564c3403790e3243239a2021c02d008601b4032806901e20542034c035065e010c036806500d2124c02f8b4080d300fc01a8541008601b4052806501aa017c0a580c108fe37cc0348ea281ab00fc01a8541008601b4032802d08e60d3486687e5102a16cc02f80ae819702b4118406980d20f0a060d02708fd02be00083b30005029603280350002017c84f8b412b46124c20d839a80db010c24e80e30019010e0168e8f005a029401f806d00de02bc5da834d07aa00d42a084bb0fca20543dd80c102062eec54d843d202e1e740a18ba9014e010a060c035007e00b4052800d00da02bc5da83d5069a12ec3f288150fc620ac1d280070a820d3c22d801520720002057c0a500da034c032803f006a150401692e7015e127c5e0858720190296006806d01020214003806f007e00d42a0802d014a0194057815101862f02057c02d069a0194037803f006a150475290cd0fca20542d98587261a040a052c325069e0e9418e889f09220b1c0528541069a030421e8ba9173e121405740c1873a0564057c441269a0aa478540a582a22e8c1a6915e80db00b403680591781022e2a093310d460622036c02d07aa00fc01a8541001a0d3402c806d00ca040c1a6834f0272438c14b934d1766022c5dd8bb500aa451c54d908f175101b60818541090601b4056803902123b3425d9589027a059c35187e30b0a1db44158139052e4d3431c8bb308ca52e413f8b42807f007401f809985c2049201fc05f001a06fc06c80ad007d02460ff847e807f42140324039832a0c7a006c439005a00d401c801d01220f54154803f060623d447c8b89069a01d46898ba3001a0714abf874b0e921d1c38a882f1026478405285b2801b00b40068ae0807f024401c8195003a00d41548439269a006c04c803f015e2e147ba82b7165a52da057c19505524d34a1f8e65144a181c1949227031d029615485b708b61a8c2ca8597015e18e201fc195006a0aa401683d509761f8c3f287990e8e20ac80988151ff200fc052804111b62374998845b0d4616542cb80af0311029603a844506d100fe0ca807105524d3406080e503e603a4853803f018a0294a1f8e6505fa182419c874303a1030603a8073014b0104998845b0c8d026600e803501220aa401683d5007210e400d83a51eea00047fc847f19960adc18883af0766568c44c82130132084405f87a111720ff2048cb8d087200e400e802d177e00d40ca83230da6344c03a94ef15322e9c2d780db174e004c5dc83230da65074aca930d202e4cf4ac487e301561a842ca8799122e0dfc1f3832905c20c6c1b2406b9d5a024201cc12b03b200b40a881bf006a0074154834d144900b6a708b17018200d401c8075020602942a1819d00de00b400d812b2ab201942c387c3200e110c0ac4039814a00b458b811b29c2006c21c806b00710306a70802d0872029458b80c103b2046c01c80c38b0e316a060c0d5018200b421c801b0196030caac83112b460192065c02d0872006c01a955900ca0c4406b8293034e0ddc003847f0b5e036c07591a30196033c0a58f81079d03ae188868d0766222408b40d7a6563a0206ac7dd0271033eacb847e818353840168377003610e40608e2120ca017423f81cf0982125c24580650742332a060c02d08720302061c8a9187603aa060c01d003638b400382711d31029658b807f824a0166170801c805b00b401cd55900c900b6a709539074a0d3c58b803517c600e403f802d178e2ee40958059174d00b6036858723e6206440887230e2a1dd43d2882105c20294056802d031a039c1dc8ba102ca1974a30815f0d0e4532052c1ed07da03ca03fc1bf024a0d1c17183ed0fa2404c1844039aa720e9403f847f1186409c0908df3007224ba03fc3a529c201fc0c1952680ff0bbc49981a5076a0df421b84270a163b9a036c103005a2ea201ac035019e28c202cc65d05e500d601a8059090a28da02cc03514d201fc03240358cbe067c12491570fca20543f0872101ae0d3c06a86cd10c6219c0529329145e05140a1805914524c34084815f006a030c060806d2b220404187406d806a1984331879d0a761fbc381807a80b3067c12480d5014a05149948a2f22ae1f9440a886310ce0e9402c86a10cba1984331879d061a245202cc19f049203540528145265228bc43388630af627ac8ab87e5102a404c0ca80d7069e1b3448b959106fe409c51580c70b324dec0369257214e0e141c180590a7602ac1f7870125b501fe06b80d50c4e09240cf8479145e0c7402f9241079228ac1bf87bf00fe113a052c1f701ae0d3c06a862710c6219c124819f03fe27ac052857b089e29a40328de700aa28ba08ac06501ff1274071c05f2311035e00e80d5033e092451386270872035c51b8b17146211140ca8a2504d253da06bc0d72ab2038a075c49724d5038e06b819f144e03543138439003628a42c39007088628b4454839f1bdd035e518819f01aa189c21c8a27088a09240ca867b094a1f9440a94f70d0216ca06ac4c7010e43fa066d24308fd02966eb94fc8147189c05240919e5e007201dcea7003900be3368998805b0c2487b8ed6803b))) (q (q (ReplayFast.packedGroup 6 0x8bc30689f30c6e3654a394035852e00c61a784f0801b0034016c01305b60072006c22f001a11fc263802d0062077c160818500ea063406280e90e1e404c85587e50976118434e94eb10760abc0e381d2806300b426381a900620bfc56081eb05d6166c03a818d239203a49088b530e1e1a643648c2f007e1f340f5818d0286115422483e90842411460c4031887e4cf4493859b156a1f940d58ab9202601d409191e106862acc01a8059006100d636f8082805b131c01681df08f21214125807d021900b601684b30da611cc23c8485008653bc01a4043833200de0b58712805b11cc17f8ac103d6166c0c692110d9230bcac58b7b05aa0072006c4c7069e006c006847f005a06a401b84c7005a06a4021933d032212dc35085930b362ad43ef87e503561f34809807501c6478405b8329156602fc1f3879506fe20b455e4043898e00b40d4834f00360bfc0f58075031a03a4388879906d20d9c18883291d0100fe03e8c20806f00b4239815502ba00dc17f8ac103d6459407380750d0a1c443878c2f0f3242ac34a8367043e0ca40e280b4806f11e42428b3b0b3600d6563807d157900b60ef82c1030a031403a819501d2404c3f284a5096e1b7c23986930cd611e4125400d898e00340ef822f002637a4a35400d806a00b4006822f098e37a4009402d869e00d4263802d0442006c10794d2806b08bc0098197032607aa016c22f0442089411181a9098e004c06786d505ee51ac272881b16f61de43be81eb0b2a0b4c16787990e8e1c5403a836903ea02941d9919a801b06a4263802d045e0032016c6d505ee51ac436877903d630343a38075164e3a8a012c19f09de131a009c03f006e007400982e11775004e01f801d013200d41978043004a01940098195007e105c01b847509761f7c3d38381006a4774033802d093e02ec0348ba91536213422c841121c604e46cd84c280d3161c67e958880cf004c01f801d00ce00d401f802500ca004c021841700ea00e2012c037007e01a4009800d004a01b403886010bf20c0400e807f1776030447d83c1071e095416b8b6280ff0034036801d006a004c034803f008600dc01283cd1ab2032c1f4951f05c201fa033c2e100cd01b601280370026010c0ca803f082e00d46ac84bb0fbe1f943e69013019a035c5c1806d0081035e000831100ea029485380a701f22ea2066cb8705c6344c5d04071806a0cbc1e68025006e004c021803f006a106420a847307d201c4065c195082e12ec3f2881520261f7c3e680cb28c2019a065c075014a03a40b280ca81832e1c21f8baa804b00dc0098043032a00fc006802d063a2ed406b82e322ae1f7c3f287a7202600945d08857019a030419e838f066e1904945801c81af00b401f8037176a004c0218195007e105c006803509761f7c3f287a70f9a404c02c812523ba009454d8ba901b603042d5837f071e0cdc7e283e916b1032e8ad845508a612f409240378086004c01f803700ca120c00e82e1015a04949b58a9b26fa213205dc195082e120c25d87e5202601bc00380e901ca03140538551019500de00687a9008600fc0348013006a00dc44f919500fe02ec21f82d916c102ee16c8b5a80ff2ecc21f811a806f12443d48195082e01fc0928bb3175210fc0638067006e02ec1bf85d12322029c5b5834905ce05042118470817704948be87b10e2e057492b407f89221ea40ca92350fbe1f943d3901300fe0b640c7834705da10fc853919127f20104037837f07260c741e9835327b901fe91a87e52026121424887a9032a47740368b9f152e10fc5c1831d003a0b5c5af8677051e464493293f923aa30b408783930052564c1a9837880db495c16480a701b1010e03680f3007e010a036c013007e040c016834d24b61f7c3d3865d082e245c1bf81bf2b220fa43f38069001a03040f6859900da547c0ac406d883a107c1eb816907e101a601f806d00d201c602c8bba80d301fc1c58013082e00b41a6806d1ab212e43f290130fbe1e9c01a806924ae1efc1c080a706fe035c0324069817601a41c58013082e00b41a6806d1ab212e43f2881520261f7c3e687e30f3200d403880a5292a150c03a836910821e0c897919e80e3004c20b802d069a01b46ac84b90fca404c01a838b00e203ac3c7878300023fbc2c3831281d70cd43fd851d0f2502ee7dc847f006a004c016834d082e01b46ac84b90fbe01a43e680eb233e51841bf83e92ada3fac24f80d7042602eca428ecf298103ae034865d0026105c813837f122d01a61c58013082e00b41a6806d1ab212e43f288150fbe1e9c01a8907120601a40758bb301e24da40b18ba907d6409c1bf891700023fac7f7879d0cc608a424f8539097d03c601a801300d2105c016834d00da356425c87e520260e2c0388815065203c46898ce5228e019c03787d881e30ca4481841717521a5c1bf89170f3a1984331853d0a72150c39740eb871601b4009800d005a00d4075832911f503ae0348417069a356425c87df0f4e4da40718ba9211e019a071c075248903661bf80d7a7ca000206ac00706f9029603a80e480db004c006803500b201a49be801e80d3105c0928103153647aca7e404385ba0e22009c02d001a0164009403f810e0032009c0871781003601f800d005a00d40218bbf002604ac0cb86d3177201a45e3925b23ba) (ReplayFast.packedGroup 6 0xde11780048067147c01d400988fe001685d80090a3e39ac00195550322067c369859b03360bac2638033034210ec126854f0c1a095c01f87df215600141c3823b0cba03ec994814f03ee08748fe80bf041a313c1c6826b069603f2019c037033e166c1a780c50066121491a82d9122a4dac49a87df0b0202ac02b807b21561c046db821c8067067c42380c503221b4c2cd834f05d6286402a860d0392298401c87df0fca42ac1c39013102a08743ce88ff01d249e429d80328073067c4238a4f22ae1fcc2398a5514b61ef48de8a53065201e201bc191033e166c1a78037018a20ec3ac875d21561db43f38715101e53f491a88ff01d224dc31a862b10fa21e450c80a901560a040b6809a806f067c369859b05d6068421d824d0c1a00fc3ef90ab000a0e1c10d823b0cba07dc99480fa801342eca7582af0012021c263801d033e017c16a8a1f2b16569c017840d001612b41ec8a490346192c107853b0226104c6c84009a9d60abc14b90bb010e111c2638003033e166c1758009049a064401b803902ce01f407d860d033e43343f187df0eda0e1c13f8665047e08ec0689104806f11cc23c80368073021c263824d0c1a111c36f819f124e1f7c01c807d01f500fe866819e8073067c2cd82eb21560e1c10e865b0cca07dc34783d9047500260cd86df29d60abc37c82970006067c2cd834f007211cc9b58915108e002201cc19f0cf61d7c0ca8087098e1b7c38986950cd2177c301800b072e093ca2e834106520cf48e08a50801303142cd9157266224d43ef84f7215604648674003807e01640018039001202245638b17158100e600181ab010e08d2004c00308fe00e4a75801d052e0ad41578a8b00060b04369800908fe066c241930d015a249c037813d0fc61db412d921d0f862ae201cc00308fe555456340038012010c028854100c6054c0ca803900e61b34037847f000602b424181092b12455c09e81670b0a1f8c3b6907b151a0a8c9bf82630115000e02880430a82018c004805f000602bc0ae958880c7189c004802508fe019c0e5405188fe42ec23f803900de0024021805120f615041d28a870c1a007403a82d51522562cad385df001605346e388b480a30aa400e404388fe010c85d8278808700240b0847f033600e403786cf032a120c08484bb02ce1f8c3b6907b04c218341518bdb269a1f0c1a2403980c60024021816104f21b3c01c404380c615043668043001211fc028822b0186478456187110e2a53ac4158819003a0a5c2db86a305aa18e445b8a9080a311fc004805100cf064476684830d46166486681fb0fca20542d98587046a53ac14b934d0312302c0d64051a61a0022021c0090c4e009402081cb261a2a82010cdfb1c0a078469b400980a211fc021801d0942009415780090042228403382e1154d019e18e80d50fe1008623f8009141a010c00e84a1055e0a5c0cd85df00d6019c03692a520ea508c7db802f004e008406e807101ee48dc239807505c206445638481157501d61708ac280e311fc0cd805a80cf177c23f8009141a014402184a1004a066c01f80070f8601c455281cb0082019c5508a9f29ed01c600391d680db0a5400e406b80a211fc021801d094200940cd8009007e436418e805b00ce1e82034c1e31bf9019e552854100810146005803508fe010c00e82af00a2001c3f8405180861284213800b006a11fc0cd8009235e03d464e4043808611fc09c803b800e066c84c862109e200a4742803a808711fc0908afc801311fcaaa8009004a2a72004c03f08fe08cc0c68063155e2acc0c385410336019c9a68aab024600240218aa929720cec0288127000e00a402489470429019e151851f150901460c3803f1566150423f819b00c62abc119818d150a0a8c9a687c31555010e1198187018e451c8528479065224c4556403f88fe00fc85d89f2807f11fc00e803f05c227da01fc01d0112131c0cf86d304ce01f44f8814308f256543f187e10eda1c84a758297055e00944f489ed01fe27bc084815f02ce096c9bf403591fa0144018c0b3238e0072015c3f7041e11441164025805a42ec006c00d0056004c01282ab23ee0034015834d08fe009400982ab26121de43a380a315c200c40e1886d111607f422c81c503e60d7c000403183fe004c1a682ab26121df438a87790e8e028c03a80a526b207d2012c02b00260d3400680a3033e009401882a7003900c60648128804b00ac009800d004a00740468030804b177c1a7802b00260d34006801b1ea2177c1a7819f0146006c9848a25004a4cbc02f88a10e521a5452490e7080e568a018c19f00ce0412015c02b088e00d40cd800d01460d3c00d803105f60abc00e804300d6177c034803f265e03d402d80070f4101ae00e825d2876569c639406980ce067a021ce6b088a010a033c357144900ae00680a3069e006c01584f100cb001c0cd801d0f42016c591402b803a00d400680a30056111436782e105aa064451280650fc64a5a032c747105618f42ef827303ea01d40be95a7048900ae1a7800d014600d400e801b11be070c11786cd05c20b541158107047a569c01585df037618343b588288087067c05180650876560ca7b9255008619fc8b34065833e028c24c8793017a1f8c351859b105636ec3408043845e27da01dc06b007500fe0cf80a3142a)) (q (ReplayFast.packedGroup 6 0xa004c009001e0072004c009000a011c09c401180260a940bb400f811a004a006c0091d110016006800500120094003849b05090016006800102620ddc003801d001e0ad415780170022016c3d0822f24f6006c02f8005085e26640178cac8037216c20680b4802f00040078059013d003e00b800d08fe00040d38007003a471c007801f220d003e2368aca801b003c00682b50049003e006822f0006003c107801d055e3334013808721b2084c00082fb05f203d487191af026a43d408e83ff005200b4256801b093a008a016c5d90d1d00a603e8c7a804f003400e800105c2027a008d43b012a4f3a007c00d00020be400e829500b6471a006c00f08fe004487191af004e00a40068d4f08520acc3a781788053083c000801d1c7e43d45654027833a49643ee401f88fe017c23e400f8012003a00bc0011c7d004600490d9001f438c8d7800f004a097c25082b30c26007c3a780ce801f000400e8ebf1596024487a400580123e8a000c011001e00b415a82af05f60be40088007003a00043f88037042a251c01480050ba63edc952810f057e0ef407b8ce70c4a0dca002c011000e00dc10a8947005a001400e82af00021fc401382b5007231c496892e30792005a01cc029000e109408884090796005a01bc22f005900060168311045e00040024027805a0044157822f24f5008e16a8045025a042c3ab8b368037068c0e0803a802303b401682f9002200748d782af00463edc00d8036804704d408e90e3235e00749e78bff07f60df4102832106a1006e00487a11a72096c00d402188fe07fc16586b3019d004607685b900220acc54040118042007461a93cf06fa0c9c00840218b720a2a00dcd2b03d237c200bc00900063cf46c88cab027e071c5a885410535003e004800e8023102c7744009803a3d6400e858f002e0be4004801b0022013c15790e3235e0d44641809707f5005e00e858f002200d400d801708fe174c28884890422008400490af050632fc0588027034a0c7419780530519008600491af0459006e00d8017190e002400d801705f2027409a401b803a004401a81b308fe085468a81ff00a2197a00bd0010039004600e8011045e0b6c0094011803a004400590008023004423f81b1003a00240d98e9b002e09c400d92d7004207bc696401b801237fc6228d2e802f007400481b30945004609c8009803a005c0d980110036008c80082950a22126c004836d006a174c65180410532103436f8227049d008e00e801b002e06cc0088023007e40dc01c403f8ba600fc004822f0083067c26386cd00120204042812f02620a5c00e806f00260adc61a8a65009a0a1c0148371042a091c05f80a701c20b3c11d403f856a17fc87f4023802e00441a780548037004403780b9003a005c00d8011002e05da00dc009011a08bc0094011803a01bc0d980110622012c00d826500ee126c800851100c2328c14a401b8022012c00e80170366006c24d813106ee069c012830b042a0ffc16d82e103fe004c01f811a80370044188801d00de099403b4011803a005c0d980110036029c8e3800b0046075a00dc01d04ca0b0c00d4011803a005c03780410262067c00883a501a6010c01281cd00ae0174117805b0866380c9868b1701dd01761d28297011e2c5c3d54057802e009402ad2d700ad010e0d9804109420ad402a804100220e94069801d002e06cc021869f25ae3732008c041026206cc00e8017002200949398057042a017402d803880bb11fc0ff865e80af38c400e4011808206cc25082b5002201562ff855080230104008801d0366005c021869f24e63732021c2b3034e010a020c041003a099400d4041803a09c45fc401b802e01bc00d403b867e0cb200dc4ed01bd005e00e8017055a010401d4017808211fc09880170366006c02a80850102015c15b8c35050e0174111894706e101760d980170429015e23f82b3042a088c33e83ce80ab00740d991c70082006c0d3847f002e06cc23e91068087508c881401b803a4004005804108fe005c0d98d1504e2096400d404180de06cc0cd801d0086015c15782b5046e0094020805d00b601543d0405d80ae0abc00e832f03661fc202bc4f100870074021806f04ca02e2021c1b3065e066c00e82af056a0bec0218057069e06d40db801704e240040058e0300ba38144528e591cc2508c05890750ba64a947db8319004e394c15c87830dde1e3c7078cd904460afc71b836f07ba052202bc017065e00740d9819b055e0ad417d80430a6a08bc10a8947005240040978081010a09c412c801b04863cac952842d19ce0afc07b86b50bae0dca021c081010a2f2c235927b2216422411384d709c60f3c1988605064a1fdc63d403f8dbe22c42068a3a807309c422e401b80d2380a00bc27b00360d3c1d28043003600fc03780b907a200a4098808100ae005c01c817500be213202ec1b3147d015e00d822f007e01bc05c82af24f6005e00b800b00a306cc1388fd8808741b4000401b80de006caaa80250082010c157805100ab15040dc8b47045e000c0c691c880a309b4032404389e2006e268805d1aaa00fc0d9847f05e21ae435585ad0b5e010c00d802508be35540538c1d0082006c009806f0b2238ac1fa94c0808700540008311010e008c71f403f84ca007201dc013054a007201cc7b505c9) (q (ReplayFast.packedGroup 3 0x290400640058022000e002800b003a000c00391c680070014000826d014200248d78002801300c40024001800204e40048001802a0002004c0092aaa000400480132226006417d84a9016600d407a85d8802700740008009084e02cc15782f923da4f3a004c001002a0004004801b002e083c05988e90c9e004c459884c8037000405980090c9e00749e78017002700042ad80350bca518ca17801306aa081a004c01d000246bc871800908ce0f6c0bc400981664f3c0498427016600d4010946304a100060048001002300cc09c40098012001409c804900220072001c02b0005005e10b808880271224001400fa476) (ReplayFast.packedGroup 1 0x2001c00140018002000e00181388003000400e80052aaa02840d3800302b61ee4007803c800b00940008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30709 : (runProg 6 (evenMask 217) (s30709,get4 s30709 0) p30709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h30 h40 h74 h76 h84 h86 h88 h90 h94 h104 h106 h108 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R (R Z7835 u108 108) u118 118),(R u1 Z3 1)⟩,⟨(R u86 Z1052 86),(R (R Z5226 u84 84) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2116 106),Z5810,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4316 u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1366,(R Z5429 u90 90),Z1366,Z1366⟩,⟨Z2362,Z6186,Z2362,Z2362⟩,⟨(R u30 Z3195 30),(R Z7222 u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u1 Z415 1),Z4548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5548 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R (R Z7379 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),Z4809,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z5708,Z1873,Z1873⟩,⟨Z2755,(R Z6891 u74 74),Z2755,Z2755⟩,⟨Z3620,Z7733,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R Z5255 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2193,Z5864,Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R (R Z7113 u74 74) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4388 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,Z5469,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6272,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7259,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4584,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u106 Z1753 106),(R Z5576 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2621 113),(R Z6712 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z794 79),Z4833,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1922,Z5727,Z1922,Z1922⟩,⟨(R u127 Z2837 127),Z6924,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7757 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,(R Z5275 u84 84),Z1236,Z1236⟩,⟨Z2248,(R Z6022 u118 118),Z2248,Z2248⟩,⟨Z3097,(R (R Z7147 u74 74) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z302 15),Z4470,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1492,Z5504,Z1492,Z1492⟩,⟨(R (R Z2502 u104 104) u108 108),Z6448,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),(R Z7284 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4680,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨Z2665,(R (R Z6772 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3501,Z7611,Z3501,Z3501⟩⟩,⟨⟨(R Z889 u22 22),Z4857,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1968,Z5749,Z1968,Z1968⟩,⟨Z2912,(R (R Z6994 u40 40) u104 104),Z2912,Z2912⟩,⟨Z3719,(R (R Z7781 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4206 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1297,(R Z5306 u84 84),Z1297,Z1297⟩,⟨Z2330,(R Z6108 u74 74),Z2330,Z2330⟩,⟨(R u63 Z3136 63),(R (R Z7170 u74 74) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4517,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 (R u14 Z1519 14) 30),(R Z5528 u90 90),(R u30 (R u14 Z1519 14) 30),(R u30 (R u14 Z1519 14) 30)⟩,⟨(R u113 Z2530 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7327 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4774 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R Z2695 u84 84),(R Z6854 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,Z7644,Z3553,Z3553⟩⟩,⟨⟨Z973,Z4901,Z973,Z973⟩,⟨(R Z2025 u104 104),Z5780,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R (R (R Z7020 u40 40) u104 104) u118 118),Z2966,Z2966⟩,⟨Z3759,(R Z7815 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R Z7847 u108 108),(R u1 Z8 1)⟩,⟨(R u86 Z1059 86),(R (R Z5231 u84 84) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2168 106),Z5814,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3023 63),(R Z7069 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4348,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨(R Z2369 u42 42),(R (R Z6208 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3209,(R (R Z7231 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5553 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7389 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4814 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1894,Z5713,Z1894,Z1894⟩,⟨(R Z2775 u22 22),(R Z6898 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,(R Z7739 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R Z5259 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨Z3074,(R (R (R Z7130 u40 40) u74 74) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u14 Z249 14),(R Z4404 u90 90),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1409,Z5473,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4592,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z5580 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6729 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R (R Z7473 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4840,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,Z5731,Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3682,Z7763,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3982 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1280,(R Z5281 u84 84),Z1280,Z1280⟩,⟨(R (R Z2264 u12 12) u42 42),Z6042,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3108,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),Z4480,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1496 u94 94),(R Z5509 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2509 49),Z6482,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7290 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨Z2670,(R Z6813 u108 108),Z2670,Z2670⟩,⟨Z3512,(R (R Z7615 u40 40) u104 104),Z3512,Z3512⟩⟩,⟨⟨Z934,Z4865,Z934,Z934⟩,⟨(R Z1975 u118 118),Z5753,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2921 49),Z7001,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3729,(R Z7794 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4212 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1301 30),(R Z5310 u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2342,(R Z6130 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7178,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4522,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5532 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),Z7333,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4779 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1844 u40 40),Z5661,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2699 u84 84),(R (R Z6863 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3561,(R (R Z7653 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z980,(R Z5209 u84 84),Z980,Z980⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨Z2980,(R (R Z7029 u108 108) u118 118),Z2980,Z2980⟩,⟨Z3763,(R (R Z7822 u40 40) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5236 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5837,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z7097 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4374 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1390,Z5450,Z1390,Z1390⟩,⟨(R u106 Z2379 106),(R Z6227 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3226 u94 94),Z7237,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z455 u74 74),Z4566,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1712,(R Z5557 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R (R Z7427 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4820 u90 90),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1901,Z5717,Z1901,Z1901⟩,⟨(R Z2779 u22 22),Z6907,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3644,(R Z7746 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5264 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2214,Z5872,Z2214,Z2214⟩,⟨Z3086,(R Z7136 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u86 Z276 86),(R Z4410 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1427,Z5478,Z1427,Z1427⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R (R Z7273 u40 40) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4608,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1786,(R Z5584 u90 90),Z1786,Z1786⟩,⟨(R u113 Z2636 113),(R Z6739 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R (R Z7590 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4848,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z5741,Z1942,Z1942⟩,⟨Z2859,(R Z6966 u108 108),Z2859,Z2859⟩,⟨Z3688,(R Z7768 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1286 u90 90),(R Z5286 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2316,(R (R Z6074 u40 40) u104 104),Z2316,Z2316⟩,⟨(R Z3118 u108 108),(R (R (R Z7157 u40 40) u74 74) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4494,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 (R u14 Z1503 14) 30),(R Z5515 u90 90),(R u30 (R u14 Z1503 14) 30),(R u30 (R u14 Z1503 14) 30)⟩,⟨(R u49 Z2515 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7299,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4720,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1820,Z5623,Z1820,Z1820⟩,⟨Z2678,Z6840,Z2678,Z2678⟩,⟨Z3522,(R Z7621 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z943,Z4872,Z943,Z943⟩,⟨Z1990,Z5759,Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z7007 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3738,(R (R Z7799 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z147,(R Z4238 u84 84),Z147,Z147⟩,⟨(R u30 Z1305 30),(R Z5419 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2347,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z7183 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4534,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6629 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,(R (R Z7355 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),(R Z4783 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,Z5671,Z1860,Z1860⟩,⟨(R u49 Z2713 49),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3585,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z990,(R Z5217 u84 84),Z990,Z990⟩,⟨(R Z2104 u42 42),Z5788,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),(R Z7037 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3769,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1150 u24 24),(R Z5246 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5858,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7102 u74 74) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4380 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,Z5462,Z1395,Z1395⟩,⟨(R u106 Z2386 106),Z6256,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3232 63),Z7254,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4576,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1736 u42 42),(R Z5565 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),(R (R Z6681 u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7451 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4824 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1912,Z5722,Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6914,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3654,(R (R Z7751 u40 40) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5268 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2238 u108 108),Z5996,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R Z7143 u74 74) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z289 86),(R Z4420 u90 90),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨Z2477,Z6426,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4636,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨Z2654,Z6751,Z2654,Z2654⟩,⟨Z3493,Z7596,Z3493,Z3493⟩⟩,⟨⟨(R Z885 u22 22),Z4853,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1950 u40 40),Z5745,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6975 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3703,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1293 30),(R Z5301 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2326,(R Z6094 u118 118),Z2326,Z2326⟩,⟨(R Z3123 u108 108),(R (R Z7164 u74 74) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 (R u14 Z1510 14) 30),(R Z5521 u90 90),(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,⟨(R u113 Z2526 113),(R Z6562 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7306,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4770 u84 84) u90 90),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1827,Z5652,Z1827,Z1827⟩,⟨Z2685,(R Z6846 u118 118),Z2685,Z2685⟩,⟨Z3539,(R Z7626 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R Z965 u84 84),Z4896,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2015,Z5774,Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3746,(R Z7806 u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z164,(R Z4249 u84 84),Z164,Z164⟩,⟨Z1341,(R Z5423 u90 90),Z1341,Z1341⟩,⟨(R u14 Z2352 14),(R Z6166 u74 74),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3175,Z7217,Z3175,Z3175⟩⟩,⟨⟨Z406,Z4539,Z406,Z406⟩,⟨(R u88 Z1649 88),(R Z5541 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2543 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R Z7370 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4804,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),Z5679,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2743 113),Z6878,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R (R Z7672 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z1045 u22 22),(R (R Z5222 u84 84) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2110 106),Z5803,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2994 106),(R (R Z7048 u74 74) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3793,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R Z7842 u118 118),(R u1 Z4 1)⟩,⟨(R u86 Z1053 86),(R (R Z5227 u84 84) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2119 106),Z5811,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3008 106),(R (R Z7063 u74 74) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z178 76),Z4322,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1369,(R Z5430 u90 90),Z1369,Z1369⟩,⟨(R u14 Z2363 14),Z6200,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u30 Z3196 30),Z7224,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u1 Z421 1),Z4549,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5549 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R (R Z7380 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4810,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,⟨Z2764,(R Z6893 u74 74),Z2764,Z2764⟩,⟨Z3632,(R (R Z7734 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),(R Z5256 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R Z7115 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4392 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,Z5470,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7260 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4585,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u106 Z1755 106),(R Z5577 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R Z7470 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4834,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5728,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R Z6925 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3672,(R Z7759 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5276 u84 84),Z1259,Z1259⟩,⟨Z2250,Z6026,Z2250,Z2250⟩,⟨Z3099,(R (R Z7150 u74 74) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z305 15),Z4472,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1493,Z5505,Z1493,Z1493⟩,⟨(R Z2503 u108 108),Z6460,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4684,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1808,Z5607,Z1808,Z1808⟩,⟨Z2666,(R Z6774 u108 108),Z2666,Z2666⟩,⟨Z3505,(R (R Z7612 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4858,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5750,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2914 49),Z6995,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3721,(R Z7785 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4209 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1298,(R Z5307 u84 84),Z1298,Z1298⟩,⟨Z2338,(R Z6110 u74 74),Z2338,Z2338⟩,⟨(R u63 Z3138 63),(R Z7171 u74 74),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4518,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z5529 u90 90),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7328,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4775 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1838,Z5658,Z1838,Z1838⟩,⟨(R Z2696 u84 84),(R (R Z6856 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3557,(R (R Z7645 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨Z974,Z4902,Z974,Z974⟩,⟨(R Z2027 u104 104),Z5781,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2969,(R (R Z7021 u40 40) u104 104),Z2969,Z2969⟩,⟨Z3760,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R (R Z7848 u108 108) u118 118),(R u1 Z9 1)⟩,⟨Z1069,(R (R Z5232 u84 84) u90 90),Z1069,Z1069⟩,⟨(R u106 Z2170 106),Z5826,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,Z4356,Z194,Z194⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R u106 Z2375 106),Z6218,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,(R Z7233 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z449 65),Z4554,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5554 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7393 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4815 u90 90),Z758,Z758⟩,⟨Z1896,Z5714,Z1896,Z1896⟩,⟨(R Z2776 u22 22),(R (R Z6899 u74 74) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3639,(R (R Z7741 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,(R Z5260 u84 84),Z1168,Z1168⟩,⟨Z2210,Z5869,Z2210,Z2210⟩,⟨Z3079,(R (R Z7132 u74 74) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u14 Z258 14),(R Z4405 u90 90),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1412,Z5475,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7266,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4600,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,(R Z5581 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R Z6731 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R (R Z7571 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4844,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1932,Z5738,Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R (R Z6939 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,(R Z7764 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3994 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1282 u90 90),(R Z5282 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6050,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3110,(R (R (R Z7154 u40 40) u74 74) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),Z4482,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1497 u94 94),(R Z5510 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2510 49),(R Z6486 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7291,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,Z5617,Z1815,Z1815⟩,⟨Z2671,(R (R Z6822 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3514,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z939,Z4866,Z939,Z939⟩,⟨(R (R Z1976 u104 104) u118 118),Z5755,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3732,(R Z7796 u118 118),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4216 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1302,(R Z5311 u84 84),Z1302,Z1302⟩,⟨Z2343,(R Z6136 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7179,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4524,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5533 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4780 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨Z2700,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2700,Z2700⟩,⟨Z3572,(R (R Z7660 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z984,(R Z5211 u84 84),Z984,Z984⟩,⟨Z2095,Z5785,Z2095,Z2095⟩,⟨(R Z2986 u42 42),(R Z7030 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3764,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5237 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5853,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z7098 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4376 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1392,Z5453,Z1392,Z1392⟩,⟨(R u106 Z2380 106),Z6230,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7249,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u14 Z465 14),Z4568,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1733 u42 42),(R Z5558 u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2576 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,Z7445,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R Z4821 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,Z5719,Z1905,Z1905⟩,⟨Z2806,Z6908,Z2806,Z2806⟩,⟨Z3647,(R (R Z7748 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5265 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,Z5963,Z2229,Z2229⟩,⟨Z3087,(R (R (R Z7138 u40 40) u74 74) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z277,(R Z4414 u90 90),Z277,Z277⟩,⟨(R u76 Z1430 76),Z5479,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2467,Z6416,Z2467,Z2467⟩,⟨(R u127 Z3254 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4612,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1787,(R Z5585 u90 90),Z1787,Z1787⟩,⟨Z2645,(R (R (R Z6741 u40 40) u74 74) u104 104),Z2645,Z2645⟩,⟨Z3488,(R Z7592 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z864,Z4849,Z864,Z864⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),Z6968,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7769 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨Z1287,(R Z5291 u84 84),Z1287,Z1287⟩,⟨Z2317,(R (R Z6075 u40 40) u104 104),Z2317,Z2317⟩,⟨(R Z3120 u108 108),(R Z7160 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4498,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u30 Z1504 30),(R Z5517 u90 90),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2518 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u14 Z684 14),Z4724,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1821,Z5648,Z1821,Z1821⟩,⟨Z2679,(R (R Z6841 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3524,(R Z7623 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z960,Z4874,Z960,Z960⟩,⟨(R Z1999 u40 40),Z5760,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,(R (R Z7800 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z153,(R Z4242 u84 84),Z153,Z153⟩,⟨(R u30 Z1306 30),(R Z5420 u90 90),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2348,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z7186 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4536,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7359,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R Z4799 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5674,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R (R Z7669 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R Z995 u24 24),(R Z5218 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2105 u42 42),Z5790,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),(R Z7043 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3771,(R (R Z7827 u40 40) u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1151 u24 24),(R Z5247 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z7104 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4381 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,Z5463,Z1396,Z1396⟩,⟨Z2388,Z6260,Z2388,Z2388⟩,⟨(R u63 Z3233 63),(R Z7255 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4577,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u42 42),(R Z5572 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2598 49),(R Z6686 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z7454 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4825 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1918,Z5723,Z1918,Z1918⟩,⟨(R u63 Z2815 63),(R Z6915 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3656,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1228 88),(R Z5271 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u108 108),(R (R Z6002 u40 40) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,(R Z7144 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z292 86),Z4422,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u30 Z1452 30),Z5498,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2478 u40 40),(R Z6430 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R Z7281 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4644,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1796,Z5598,Z1796,Z1796⟩,⟨Z2658,Z6755,Z2658,Z2658⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨(R Z886 u22 22),Z4854,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨(R u88 Z2892 88),Z6979,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3704,(R (R Z7778 u40 40) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1294 30),(R Z5302 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2327,Z6098,Z2327,Z2327⟩,⟨Z3124,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4513,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u30 (R u14 Z1512 14) 30),(R Z5522 u90 90),(R u30 (R u14 Z1512 14) 30),(R u30 (R u14 Z1512 14) 30)⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7322,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u30 (R u14 Z690 14) 30),(R Z4771 u84 84),(R u30 (R u14 Z690 14) 30),(R u30 (R u14 Z690 14) 30)⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,⟨Z2687,(R (R Z6849 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3540,Z7627,Z3540,Z3540⟩⟩,⟨⟨(R Z966 u84 84),Z4898,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2016,Z5776,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3747,Z7807,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4250 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1343,(R Z5425 u90 90),Z1343,Z1343⟩,⟨Z2356,(R Z6168 u74 74),Z2356,Z2356⟩,⟨Z3177,Z7218,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z408 1),Z4540,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1650 88),(R Z5542 u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2544 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z7375 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4805,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5703,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R Z6884 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7679 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5223 u84 84) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2112 106),Z5804,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2997 106),(R Z7050 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3794,(R (R Z7831 u40 40) u104 104),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R Z7843 u108 108),(R u1 Z5 1)⟩,⟨(R u86 Z1057 86),(R (R Z5229 u84 84) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z5812,Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z7065 u74 74),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z182 76),Z4328,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u14 Z2364 14),(R (R Z6206 u40 40) u104 104),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u30 Z3197 30),Z7226,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5550 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),Z4811,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,Z5711,Z1886,Z1886⟩,⟨Z2765,(R (R (R Z6894 u40 40) u74 74) u104 104),Z2765,Z2765⟩,⟨Z3633,(R Z7736 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R Z5257 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2199,Z5866,Z2199,Z2199⟩,⟨Z3068,(R Z7128 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z244,(R Z4400 u90 90),Z244,Z244⟩,⟨Z1405,Z5471,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6292,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7263 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4587,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1756 106),(R Z5578 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7471 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,⟨(R u127 Z2841 127),Z6929,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3677,(R Z7760 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R Z5277 u84 84),Z1260,Z1260⟩,⟨Z2259,Z6028,Z2259,Z2259⟩,⟨Z3101,(R Z7151 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),Z4474,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1494 u94 94),Z5506,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2504 u104 104),(R (R Z6466 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,(R Z7286 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4686,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z5608,Z1812,Z1812⟩,⟨Z2667,(R (R Z6786 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3506,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z917,Z4862,Z917,Z917⟩,⟨(R (R Z1973 u104 104) u118 118),Z5751,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2917 49),(R Z6996 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3725,(R (R Z7789 u108 108) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4210 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1299 30),(R Z5308 u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2339,(R Z6118 u74 74),Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z7173,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4519,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5530 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6584 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),(R Z7330 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4776 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1841 u40 40),Z5659,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2697 u84 84),(R Z6858 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3559,Z7649,Z3559,Z3559⟩⟩,⟨⟨Z978,Z4903,Z978,Z978⟩,⟨(R Z2028 u104 104),Z5782,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R Z7025 u118 118),Z2976,Z2976⟩,⟨Z3761,(R (R Z7820 u40 40) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7849 u118 118),(R u1 Z12 1)⟩,⟨Z1075,(R (R Z5233 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u106 Z2179 106),Z5833,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),(R (R Z7077 u74 74) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4366,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨Z2376,Z6222,Z2376,Z2376⟩,⟨(R Z3224 u118 118),Z7235,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4556,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5555 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R Z7395 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4816 u90 90),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R Z2777 u22 22),Z6901,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3641,Z7742,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R Z5262 u84 84),Z1181,Z1181⟩,⟨Z2211,Z5870,Z2211,Z2211⟩,⟨Z3083,(R Z7134 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u14 Z262 14),(R Z4406 u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1418 u12 12),Z5476,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6348,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7270 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4604,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,(R Z5582 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R Z6732 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4845,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨(R u127 Z2850 127),Z6961,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,(R Z7766 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1283 u90 90),(R Z5283 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨Z3112,(R (R (R Z7155 u40 40) u74 74) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z331 79),Z4490,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1499,(R Z5511 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6490,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7292 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4714,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨Z2672,(R Z6824 u108 108),Z2672,Z2672⟩,⟨Z3517,(R (R Z7617 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z940,Z4867,Z940,Z940⟩,⟨Z1977,Z5757,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z7004 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R (R Z7797 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4218 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1303,(R Z5312 u84 84),Z1303,Z1303⟩,⟨Z2344,(R Z6138 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4530,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5534 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6618,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7341 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z4781 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1848,Z5663,Z1848,Z1848⟩,⟨(R u49 Z2706 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7665 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z985,(R Z5212 u84 84),Z985,Z985⟩,⟨Z2096,Z5786,Z2096,Z2096⟩,⟨Z2987,Z7031,Z2987,Z2987⟩,⟨Z3765,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5243 u84 84),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5855,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z7099 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4377 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1393,Z5455,Z1393,Z1393⟩,⟨Z2382,Z6244,Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7250 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4572,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1734 u42 42),(R Z5562 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2577 113),Z6672,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3397,(R (R Z7446 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),(R Z4822 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1906,Z5720,Z1906,Z1906⟩,⟨(R u63 Z2808 63),Z6909,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5266 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2236 u108 108),Z5968,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,(R Z7139 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u86 Z283 86),(R Z4416 u90 90),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u76 Z1439 76),Z5486,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2475 u40 40),(R (R Z6422 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4616,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1788,(R Z5586 u90 90),Z1788,Z1788⟩,⟨Z2647,(R (R Z6743 u74 74) u108 108),Z2647,Z2647⟩,⟨Z3489,Z7594,Z3489,Z3489⟩⟩,⟨⟨Z878,Z4850,Z878,Z878⟩,⟨Z1944,Z5743,Z1944,Z1944⟩,⟨(R (R Z2883 u24 24) u40 40),Z6972,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3699,(R Z7774 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4014,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u30 Z1289 30),(R Z5299 u84 84),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2318,(R (R Z6076 u40 40) u104 104),Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R Z7162 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4500,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u30 (R u14 Z1506 14) 30),(R Z5518 u90 90),(R u30 (R u14 Z1506 14) 30),(R u30 (R u14 Z1506 14) 30)⟩,⟨(R u49 Z2524 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7303,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u30 (R u14 Z687 14) 30),Z4732,(R u30 (R u14 Z687 14) 30),(R u30 (R u14 Z687 14) 30)⟩,⟨Z1822,Z5649,Z1822,Z1822⟩,⟨Z2681,(R Z6843 u108 108),Z2681,Z2681⟩,⟨Z3525,(R Z7624 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z961,Z4879,Z961,Z961⟩,⟨(R Z2001 u40 40),Z5765,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z7010,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3741,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z160,(R Z4245 u84 84),Z160,Z160⟩,⟨(R u30 Z1307 30),(R Z5421 u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2350,(R Z6158 u74 74),Z2350,Z2350⟩,⟨(R u127 Z3165 127),(R (R Z7195 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4537,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1606,(R Z5539 u90 90),Z1606,Z1606⟩,⟨Z2541,(R (R Z6631 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3323,(R Z7360 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),Z4802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5677,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z6869 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R (R Z7670 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z996 u24 24),(R Z5220 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2107 u42 42),Z5792,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),(R Z7044 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3773,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z5248 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z5860,Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z7105 u74 74) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4383 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1398,Z5464,Z1398,Z1398⟩,⟨(R u106 Z2391 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3234 63),Z7256,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4579,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u106 Z1749 106),(R Z5573 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2606 49),(R Z6702 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3418,(R (R Z7461 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4827,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1919,Z5724,Z1919,Z1919⟩,⟨(R u63 Z2826 63),Z6920,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R (R Z7753 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5273 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,(R (R Z6003 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3095,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z295 u78 78),Z4426,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1490,Z5501,Z1490,Z1490⟩,⟨(R Z2479 u40 40),Z6434,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),Z7282,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4676,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1797,Z5599,Z1797,Z1797⟩,⟨Z2660,(R (R Z6757 u40 40) u104 104),Z2660,Z2660⟩,⟨Z3496,Z7606,Z3496,Z3496⟩⟩,⟨⟨(R Z887 u22 22),Z4855,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1957,Z5747,Z1957,Z1957⟩,⟨(R u88 Z2903 88),(R Z6980 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3706,(R (R Z7779 u40 40) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1295 30),(R Z5303 u84 84),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2328,Z6100,Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R Z7166 u74 74) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4515,Z349,Z349⟩,⟨(R u30 Z1513 30),(R Z5523 u90 90),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2528 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7324,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R Z4772 u84 84),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1832,Z5654,Z1832,Z1832⟩,⟨Z2690,(R Z6851 u108 108),Z2690,Z2690⟩,⟨Z3542,(R Z7630 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R Z967 u84 84),Z4899,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,Z5778,Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3756,(R (R Z7810 u108 108) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4251 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1363,(R Z5427 u90 90),Z1363,Z1363⟩,⟨(R u14 Z2357 14),Z6172,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3188,(R (R Z7220 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z411 1),Z4542,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1655 u94 94),(R Z5545 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2545 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R (R Z7377 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4807,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5704,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6885 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z7685 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5224 u84 84) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2113 106),Z5805,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3002,(R Z7055 u74 74),Z3002,Z3002⟩,⟨Z3797,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R (R Z7846 u108 108) u118 118),(R u1 Z7 1)⟩,⟨(R u86 Z1058 86),(R (R Z5230 u84 84) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2167 106),Z5813,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3018,(R (R Z7066 u74 74) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z185 76),Z4336,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1371,Z5439,Z1371,Z1371⟩,⟨(R u14 Z2368 14),(R (R Z6207 u40 40) u104 104),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3198,Z7228,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4551,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R Z7382 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),Z4812,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1892,Z5712,Z1892,Z1892⟩,⟨Z2767,(R (R Z6896 u74 74) u108 108),Z2767,Z2767⟩,⟨Z3635,Z7737,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z5258 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,⟨Z3071,(R Z7129 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4402 u90 90),Z247,Z247⟩,⟨Z1407,Z5472,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7264,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4588,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,(R Z5579 u90 90),Z1761,Z1761⟩,⟨(R u113 Z2624 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4838,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,Z5730,Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R Z6930 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3680,(R (R Z7761 u108 108) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3938,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1273,(R Z5279 u84 84),Z1273,Z1273⟩,⟨(R Z2263 u42 42),Z6034,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3106,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z309 15),Z4476,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1495 u94 94),Z5508,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6474 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),Z7287,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨Z2668,(R (R Z6811 u40 40) u104 104),Z2668,Z2668⟩,⟨Z3510,(R (R Z7614 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z922,Z4864,Z922,Z922⟩,⟨(R (R Z1974 u104 104) u118 118),Z5752,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z6998,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3726,Z7791,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4211 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1300 30),(R Z5309 u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2340,(R Z6120 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z7175,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4520,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6600,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7331,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4778 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1843 u40 40),Z5660,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2698 u84 84),(R Z6861 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3560,(R Z7650 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z979,(R (R Z5208 u84 84) u90 90),Z979,Z979⟩,⟨Z2029,Z5783,Z2029,Z2029⟩,⟨Z2978,(R Z7028 u108 108),Z2978,Z2978⟩,⟨Z3762,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R Z7852 u118 118),(R u1 Z14 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5234 u84 84) u90 90),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5834,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3031 63),(R Z7079 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4370 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨Z2377,(R Z6226 u118 118),Z2377,Z2377⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7236 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4560,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5556 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3392,(R (R Z7416 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4817 u90 90),(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1900,Z5716,Z1900,Z1900⟩,⟨(R Z2778 u22 22),Z6905,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3642,Z7745,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5263 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨Z3085,(R (R Z7135 u74 74) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z270 u22 22),(R Z4408 u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u76 Z1426 76),Z5477,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4606,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1783,(R Z5583 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6738 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7577,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4846,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,Z5740,Z1941,Z1941⟩,⟨(R u127 Z2852 127),(R (R Z6964 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,Z7767,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1285 u90 90),(R Z5284 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z6070,Z2300,Z2300⟩,⟨Z3115,(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z334 79),Z4492,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u30 Z1501 30),(R Z5512 u90 90),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2514 49),Z6536,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7297,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4716,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨Z2673,Z6839,Z2673,Z2673⟩,⟨Z3521,(R Z7618 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z941,Z4870,Z941,Z941⟩,⟨Z1989,Z5758,Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z7006,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4234 u84 84),Z141,Z141⟩,⟨Z1304,(R Z5418 u90 90),Z1304,Z1304⟩,⟨Z2345,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z7182,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4532,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6622 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7354,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4782 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,Z5669,Z1854,Z1854⟩,⟨(R u49 Z2707 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,(R (R Z7667 u40 40) u104 104),Z3577,Z3577⟩⟩,⟨⟨Z986,(R Z5213 u84 84),Z986,Z986⟩,⟨Z2102,Z5787,Z2102,Z2102⟩,⟨(R Z2988 u42 42),(R Z7034 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3767,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5245 u84 84),Z1129,Z1129⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5857,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u127 Z3050 127),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4378 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,Z5456,Z1394,Z1394⟩,⟨(R u106 Z2385 106),Z6248,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7252 u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨Z1735,(R Z5564 u90 90),Z1735,Z1735⟩,⟨Z2594,(R Z6678 u108 108),Z2594,Z2594⟩,⟨Z3399,Z7450,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),(R Z4823 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5721,Z1911,Z1911⟩,⟨(R u63 Z2811 63),(R (R Z6910 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3651,(R (R Z7750 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2237 u108 108),Z5970,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3092,(R Z7142 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u86 Z285 86),(R Z4418 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5496,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2476 u40 40),(R (R Z6424 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4620,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1789,Z5589,Z1789,Z1789⟩,⟨Z2652,(R Z6745 u74 74),Z2652,Z2652⟩,⟨Z3491,(R Z7595 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z879,Z4851,Z879,Z879⟩,⟨(R Z1946 u40 40),Z5744,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6974,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3701,(R (R Z7776 u40 40) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1290,(R Z5300 u84 84),Z1290,Z1290⟩,⟨Z2319,(R Z6081 u108 108),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R Z7163 u74 74) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4502,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1507 30),(R Z5520 u90 90),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2525 113),(R Z6549 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7305 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4769 u84 84),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1826,Z5650,Z1826,Z1826⟩,⟨Z2684,Z6844,Z2684,Z2684⟩,⟨Z3536,(R (R Z7625 u108 108) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z964 u84 84),Z4895,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),Z5767,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z7013,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3742,(R (R Z7802 u40 40) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4247 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1308,(R Z5422 u90 90),Z1308,Z1308⟩,⟨Z2351,(R (R Z6162 u74 74) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7215,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4538,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1631 u24 24),(R Z5540 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7363 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4803,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1867 u104 104),Z5678,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z1023,(R Z5221 u84 84),Z1023,Z1023⟩,⟨(R Z2108 u42 42),Z5794,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,(R (R (R Z7046 u40 40) u74 74) u104 104),Z2992,Z2992⟩,⟨Z3774,(R (R Z7829 u40 40) u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z5254 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2192,Z5862,Z2192,Z2192⟩,⟨(R u127 Z3061 127),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4384 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,Z5467,Z1399,Z1399⟩,⟨(R Z2398 u78 78),(R (R Z6268 u40 40) u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u63 Z3237 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4582,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u106 Z1752 106),(R Z5574 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2610 49),Z6706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7467,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),Z4829,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1920,Z5726,Z1920,Z1920⟩,⟨(R u127 Z2834 127),Z6922,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R Z7754 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z5274 u84 84),Z1235,Z1235⟩,⟨Z2247,Z6018,Z2247,Z2247⟩,⟨Z3096,(R Z7146 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z300,Z4428,Z300,Z300⟩,⟨Z1491,Z5503,Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u108 108),Z6446,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7283 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4678,Z618,Z618⟩,⟨Z1798,Z5604,Z1798,Z1798⟩,⟨Z2664,(R Z6759 u108 108),Z2664,Z2664⟩,⟨Z3498,(R Z7607 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z888,Z4856,Z888,Z888⟩,⟨Z1959,Z5748,Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z6992,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3716,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4198 u84 84) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1296,(R Z5304 u84 84),Z1296,Z1296⟩,⟨Z2329,(R Z6102 u74 74),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R Z7167 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4516,Z353,Z353⟩,⟨(R u30 (R u14 Z1516 14) 30),(R Z5526 u90 90),(R u30 (R u14 Z1516 14) 30),(R u30 (R u14 Z1516 14) 30)⟩,⟨(R u113 Z2529 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u14 Z693 14),(R Z4773 u84 84),(R u14 Z693 14),(R u14 Z693 14)⟩,⟨Z1833,Z5655,Z1833,Z1833⟩,⟨Z2694,Z6852,Z2694,Z2694⟩,⟨Z3543,Z7631,Z3543,Z3543⟩⟩,⟨⟨Z972,Z4900,Z972,Z972⟩,⟨(R Z2024 u104 104),Z5779,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R (R Z7019 u40 40) u104 104),Z2965,Z2965⟩,⟨Z3758,(R Z7811 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4314 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1364,(R Z5428 u90 90),Z1364,Z1364⟩,⟨(R u14 Z2358 14),Z6174,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3194,Z7221,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),Z4544,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1659,(R Z5547 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4808,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R Z2750 u118 118),(R Z6888 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3619,(R Z7687 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u86 Z1051 86),(R (R Z5225 u84 84) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2115 106),Z5807,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3003 106),(R Z7058 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3799,(R Z7834 u108 108),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30709 ok30709)
