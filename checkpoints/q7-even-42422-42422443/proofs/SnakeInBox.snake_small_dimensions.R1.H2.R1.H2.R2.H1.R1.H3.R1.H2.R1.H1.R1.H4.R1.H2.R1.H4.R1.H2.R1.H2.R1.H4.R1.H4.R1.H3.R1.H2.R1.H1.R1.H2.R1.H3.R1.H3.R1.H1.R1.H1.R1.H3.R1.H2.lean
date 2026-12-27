import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 828753598149492774) (lf 57349)) (node (lf 100617059360903) (lf 11677319192) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 9298276005921082507318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478797) (lf 882803389875388466) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 3416479) (lf 909830483788398640) (lf 1138699)) (node (lf 8929061901273685835922) (lf 1117024657037197336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 16912449612) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 990902981514461258) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 882806689282687032) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 9298140883638609985564) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 9150666041026793046100) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 891787497708060680) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10805813397) (lf 9150368766067990708240) (lf 107759925035076) (lf 10805813397)) (node (lf 11953940565911115702338) (lf 9150422825756193669166) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 936830092729516052) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 8560090972305744085012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3277145) (lf 801734195516145706) (lf 1597575)) (node (lf 1342130966160039946) (lf 12482723864) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132506252353743) (lf 963872580610654266) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 882808887433527356) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286289) (lf 9664225296) (lf 1044943972181000240) (lf 1286289)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 131955757547606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 1044949469739343952) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 15033983072) (lf 990893080876646456) (lf 1677910035)) (node (lf 139101174472891) (lf 864791195288076342) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 860268901815189512) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 7453367386077380771848) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 116557896908816) (lf 8560280153176907939914) (lf 1319055)) (node (lf 118211393151111) (lf 131953073193006) (lf 118211393151111) (lf 118211393151111)) (node (lf 15571132612) (lf 105014500917286) (lf 15571132612) (lf 15571132612)) (node (lf 3162407) (lf 7748479269057321205780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7748515309948968140842) (lf 13221568645)) (node (lf 26941189316623) (lf 13825064984) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438020455122562727954) (lf 123158187999296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991998988336) (lf 945863686705791044) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7600842263877932630150) (lf 1335320) (lf 120953527566384) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634328) (lf 981901273039798348) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056315) (lf 1044956066809110620) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 1117010368419266646) (lf 8117504244514963456060) (lf 3825410057)) (node (lf 1564735) (lf 1376332) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 909832137216704520) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8560235080896750436360) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 9150548910053085855760) (lf 1044956067077619804) (lf 2214797329)) (node (lf 129206509461643) (lf 9150593962542034059310) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 891794097865015316) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 936846584397054000) (lf 13356032135)) (node (lf 62126769446959) (lf 981897974504865816) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433491) (lf 8265105220901695832128) (lf 7852433491) (lf 7852433491)) (node (lf 16577880275) (lf 1004417079401119814) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155233928) (lf 123156577935456) (lf 990889782341763122) (lf 936836693155233928)) (node (lf 16711688377) (lf 927827290380402716) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 8043735292514105196622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 6936642379230459625480) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 7895909104260166680592) (lf 8560199085085080240196) (lf 8043618171440365453450)) (node (lf 96718788228421268019740704) (lf 1008923975550238806) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 876647) (lf 860278798225293332) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675))) (node (node (lf 2392068) (lf 1080949679992307736) (lf 2392068) (lf 2392068)) (node (lf 12249124504285802504266) (lf 123157516910646) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080992019110461608) (lf 107764957872176) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 1044916484659019796) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 90119) (lf 3260753) (lf 8560172046994641551398) (lf 90119)) (node (lf 8486322021408760414342) (lf 963865983540641816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 8265006138411358617658) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408012) (lf 1044940128856637490) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1400971) (lf 3383707) (lf 1044938474622779440) (lf 1400971)) (node (lf 12685090965) (lf 837761900137103388) (lf 12685090965) (lf 12685090965)) (node (lf 120960574963908) (lf 123159127523406) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986798647) (lf 1044946177043005514) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 1116999922857476160) (lf 7674755362948341383224) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 9150666010240467468316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 9298167937122211463254) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 990866690986606600) (lf 1007735) (lf 1007735))) (node (node (lf 12684861589) (lf 9150404794865009737744) (lf 7748569368537659473990) (lf 12684861589)) (node (lf 97926681115943859833552900) (lf 7896071250339426730030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 990873288258060308) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7305739396888977145876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3391835) (lf 936842186350526506) (lf 1335443)) (node (lf 11745452171) (lf 1116994970222805016) (lf 11745452171) (lf 11745452171)) (node (lf 131956429430990) (lf 9298113878533520130106) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911023) (lf 105015977869372) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 945866977925742640) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 114356994695248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 16644595832) (lf 7674728343549600366652) (lf 5838921751)) (node (lf 12685107357) (lf 864793394311331898) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520916) (lf 1004393985495842824) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 8560172030501967134728) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 131951059927056) (lf 8117513262709334491216) (lf 1269903)) (node (lf 1035941177349128326) (lf 1008901980485681198) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 860290894061338662) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 846758101591228436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3342691) (lf 8560181056392919564330) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 15033171992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 927847081589702720) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 1004423676336767044) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44533509398537) (lf 117660831105048) (lf 7785513008) (lf 44533509398537)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1117010363385823308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 122610311331932) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 783705503086870544) (lf 945859283089244220) (lf 3959660571)) (node (lf 516143) (lf 14631108698) (lf 516143) (lf 516143)) (node (lf 6510321745) (lf 1004418174752014344) (lf 6510321745) (lf 6510321745)) (node (lf 17249050849) (lf 1044909887589253128) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 9150593946049359642640) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 9298276001523035996206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621357445551800420) (lf 91267250511910) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277117) (lf 909808496374530068) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188959098322862084) (lf 3178869) (lf 97864319909936) (lf 1188959098322862084)) (node (lf 1369155862660497424) (lf 1008922871206674456) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 46734814781461) (lf 9150593972437638709312) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 7453331383668640809016) (lf 3422724115)) (node (lf 1531963) (lf 1008892084881031196) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 9298122896727891165262) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 8117233999950018412552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 864783497096069136) (lf 8117504248913009967172) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 1080987067146436704) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 105013292957716) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 846758097833033748) (lf 3260681) (lf 3260681))) (node (node (lf 19596607492) (lf 100066832859160) (lf 19596607492) (lf 19596607492)) (node (lf 100949364644900102929465358) (lf 954863182198439990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 111063492804656) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 7453250308979743342630) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 7674737338654227218470) (lf 1106053)) (node (lf 128104447402121) (lf 1135002771930857496) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434513) (lf 12482871354) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 882810542673657912) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3506559) (lf 909834881834975280) (lf 11476885643)) (node (lf 12349489300) (lf 963862689703706652) (lf 12349489300) (lf 12349489300)) (node (lf 990909030104334484) (lf 117661971955796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 111057922941002) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187332) (lf 13826023502) (lf 8117504242315940200504) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 864786797241565230) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983244) (lf 9298167939321234718810) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 7674647250169005228040) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 864770298393133072) (lf 990900776921169990) (lf 270363)) (node (lf 1026937276495052932) (lf 9150449847353957941294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 860261) (lf 1044957719029415956) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 8117396136133673811988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3293533) (lf 7453286339975785627690) (lf 1409359877)) (node (lf 15771984011) (lf 927847081589604376) (lf 15771984011) (lf 15771984011)) (node (lf 1080987069898670224) (lf 9150666026733141884986) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 945870276460675120) (lf 9731956871)) (node (lf 135802102669491) (lf 9150404801462079504412) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967255) (lf 136354475212896) (lf 8120967255) (lf 8120967255)) (node (lf 136905775456441) (lf 1044950575089516626) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 981897979403911246) (lf 882808888842813500) (lf 14429642887)) (node (lf 16980123837) (lf 1135009371954053178) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 860285394489851912) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 8560199052099731406856) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 1080943082922934288) (lf 990906274479308880) (lf 1564823)) (node (lf 50033081294923) (lf 8265096203806836424750) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 1004411579695415334) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 7748515297854340235284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 8560199070791429079082) (lf 9597689991)) (node (lf 131403384971431) (lf 113254932774936) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1135012667535753280) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 1044957722250641476) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389090458612408334) (lf 10940022812) (lf 8560172053591711318066) (lf 10035389090458612408334)) (node (lf 1405189058732695576) (lf 113260167282716) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733439131) (lf 1135026961187029068) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 127550597431391) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 79169937670160) (lf 1044938475428446268) (lf 10537361547)) (node (lf 1564847) (lf 16912810108) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 1044940126038065160) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018049) (lf 6789149498030877360148) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813469) (lf 92369445945368) (lf 15100813469) (lf 15100813469)) (node (lf 59928820162635) (lf 9150422830154240180278) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 882798991828877354) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 936830094138802196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3342709) (lf 936849882931986480) (lf 92918464454791)) (node (lf 1378164162030886930) (lf 1008923970718318616) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 6241820693) (lf 9298276011418640646208) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867109) (lf 108864469827654) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 846777892263657528) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 8043708243428550230044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294605) (lf 8265105231896812109908) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 765686706665242632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164998020239958042) (lf 1008898685172187152) (lf 8117513256112264724548) (lf 10478164998020239958042)) (node (lf 581699) (lf 6863008546213539004462) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 860288693830090772) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 936830091722620948) (lf 3408145) (lf 3408145))) (node (node (lf 1324087980348203014) (lf 11274911768) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114912858300559) (lf 1080963973643862070) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 120959097602096) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 909818389160394790) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 936839989206581286) (lf 1597573)) (node (lf 127554691580040) (lf 1008906378532012056) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192721) (lf 123157785346106) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 105015709368376) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187979) (lf 819744752043212816) (lf 107759387836464) (lf 1187979)) (node (lf 31339772796967) (lf 1116985077034582044) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 136353669906516) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 945870277333106768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 14362894422) (lf 8117513249515194957880) (lf 14295474325)) (node (lf 1423205656064114716) (lf 1008901985317683246) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890977949) (lf 9298276029010826690656) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 828737105475076104) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 9150449830861283524624) (lf 8560226109981379395658) (lf 778267)) (node (lf 12027736546106338197510) (lf 116559910174766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564549) (lf 105013293514772) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 7231970434992514236436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 7674674290458467172394) (lf 4630683653)) (node (lf 1540266) (lf 1080969471201902616) (lf 1540266) (lf 1540266)) (node (lf 63227757764691) (lf 113262583201856) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722499121) (lf 936856480001851455) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706443) (lf 100066497314840) (lf 114356994572336) (lf 13892706443)) (node (lf 135801968418983) (lf 7822257242551085383708) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510256153) (lf 138555109113976) (lf 6510256153) (lf 6510256153)) (node (lf 140754200477880) (lf 115461539659858) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 31337759285257) (lf 963886881576763476) (lf 8117477222917199183932) (lf 31337759285257)) (node (lf 1548445) (lf 1008911880922333248) (lf 1548445) (lf 1548445)) (node (lf 778331) (lf 1004410478170505224) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 8117504215927661133832) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 8855391997673941401616) (lf 114356994801744) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 8265105211006091182126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 945860936248999974) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 882786898610257940) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 936842188766707754) (lf 11208351879)) (node (lf 1071961176664260750) (lf 131948912148504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 8265096213702441074752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255348851) (lf 107764958265412) (lf 8255348851) (lf 8255348851))) (node (node (lf 14026940559) (lf 105564391891008) (lf 7748569357542543196210) (lf 14026940559)) (node (lf 106115288719529) (lf 123155772080156) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410684874907) (lf 1117024657037197388) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 12818743404) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 1116971880478343184) (lf 8560181070686570725444) (lf 14698111123)) (node (lf 96716463925156082222497824) (lf 136350717116492) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1153045214564843680) (lf 74774039224328) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9482761497348356702400) (lf 8560036929110215540756) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1008911880453062800) (lf 10469212184) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51132727140421) (lf 8855301946572114755638) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388457) (lf 105014769844266) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 945837293393559572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 101162317971504) (lf 756683911430455428)) (node (lf 12550824083) (lf 1117012562409111576) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 14630469708) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 122608835002438) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 7674728341350577111096) (lf 14161207443)) (node (lf 103916399648939) (lf 9298113862040845713436) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 9298140914424935563348) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 801715503818473480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230805) (lf 783705505100316688) (lf 8560280149878373056580) (lf 121506572230805)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 891817739512496148) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 81371108605972) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 136350717116440) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 9150539923744552026166) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 7248535600) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 91266713255974) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 7674692302657953431590) (lf 90117)) (node (lf 6715398561535624495238) (lf 95662612267032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 105565599039546) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 891817741525762098) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3506557) (lf 936852081955274800) (lf 5033517067)) (node (lf 12685090995) (lf 1135039055815114776) (lf 12685090995) (lf 12685090995)) (node (lf 121510330785941) (lf 116562057658446) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147507) (lf 990902975072010314) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 1008911880586788928) (lf 882806689819557944) (lf 1220629)) (node (lf 7010609527555859234970) (lf 8855446047466539712540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 9298239993616737894484) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104999932092) (lf 909801896485978120) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506840682645) (lf 9297942718657935556624) (lf 7674755370644922777670) (lf 121506840682645)) (node (lf 11953868503918561476612) (lf 105564793733166) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 945860935041040404) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 801722105317441556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3293529) (lf 882798990016774186) (lf 1204363)) (node (lf 1342130966965346314) (lf 102259682131992) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 123709085573265) (lf 1008908577555447866) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 990896933999181884) (lf 16040943823) (lf 16040943823))) (node (node (lf 1286277) (lf 13087408144) (lf 108858899480624) (lf 1286277)) (node (lf 93694038668630720082395158) (lf 8264925057125391384604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 136353804124246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034805) (lf 1044957723055947856) (lf 8658034805) (lf 8658034805))) (node (node (lf 1677910023) (lf 16107462768) (lf 1044936275868319800) (lf 1677910023)) (node (lf 1548475) (lf 12215189558) (lf 1548475) (lf 1548475)) (node (lf 123709890928797) (lf 666607518017028104) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 7674728314962298044424) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 117657408552976) (lf 1044946171472969802) (lf 1564833)) (node (lf 127007486173319) (lf 136351119769646) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 8117414150532183326740) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3539297) (lf 8560172049193664806954) (lf 1220741)) (node (lf 61026184060967) (lf 14227767320) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438020456222074355730) (lf 131954281152576) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991730552880) (lf 945863680263340100) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1187857) (lf 1597464) (lf 120954064437296) (lf 1187857)) (node (lf 9076653868811560468630) (lf 864776895462899740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272664) (lf 1008922871206674508) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389615707) (lf 1044957723861254236) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 1080987066810892384) (lf 8560226102284798001212) (lf 84626873552489231146975240)) (node (lf 532543) (lf 13825802318) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 909801897895477256) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 945830696323792904) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346521) (lf 9298122862643030704144) (lf 1044956067614490716) (lf 4362346521)) (node (lf 1053962173398212802) (lf 9298167915131978907694) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 7748542319452104507412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 945853783786012720) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 1008919572671741976) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933397) (lf 8855401031261475225664) (lf 5704933397) (lf 5704933397)) (node (lf 16577880243) (lf 945864786217418822) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 864786790463569966) (lf 1044932977870307378) (lf 1204243)) (node (lf 16711622825) (lf 954848888547278876) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 8265096221399022469198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 7231790284410349322248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 9150287701274697891856) (lf 909834884116725828) (lf 1286173)) (node (lf 141300197728441) (lf 1135024765116842070) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8560054943508725055508) (lf 3285391) (lf 3285391))) (node (node (lf 2392164) (lf 1116978477548142616) (lf 2392164) (lf 2392164)) (node (lf 12249124504285802504260) (lf 131953610063926) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1117020816129425576) (lf 107758515421232) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293509) (lf 1044916485195890708) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3293521) (lf 882796793678037030) (lf 155655)) (node (lf 8486322024707295297670) (lf 1008901980485435416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523155985) (lf 8855301948771138011194) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788191944845590604) (lf 105015306715186) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1663115) (lf 3408255) (lf 103361341259824) (lf 1663115)) (node (lf 103366442500244) (lf 864783497901375516) (lf 103366442500244) (lf 103366442500244)) (node (lf 990909030104334484) (lf 131955220676686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1044946171204460618) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187346) (lf 1135012667535679552) (lf 8117477220718175928376) (lf 10182981046451145187346)) (node (lf 9224227823600260169882) (lf 9298239962830412316700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 9150666042126304673878) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 1044909887320358920) (lf 1007727) (lf 1007727))) (node (node (lf 14832345237) (lf 102264245534736) (lf 8117504250012521594950) (lf 14832345237)) (node (lf 125358554259650) (lf 8043645202929371578414) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 7453313349478921994260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3490139) (lf 945849385739485226) (lf 1597587)) (node (lf 15772016811) (lf 1135009369000722456) (lf 15772016811) (lf 15772016811)) (node (lf 123159329751184) (lf 9150548933142830039098) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040714415) (lf 103361878417468) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 990902974870536240) (lf 5301739535)) (node (lf 93696104730988573316399126) (lf 100066027552796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272597) (lf 136354072559706) (lf 6510272597) (lf 6510272597)) (node (lf 8121131065) (lf 990907379560972370) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159251) (lf 16913031292) (lf 8117450201319434911804) (lf 12282159251)) (node (lf 16980091067) (lf 12483625018) (lf 16980091067) (lf 16980091067)) (node (lf 1008927827197329564) (lf 860280996443275272) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958079) (lf 882780301003620360) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 136349106503696) (lf 8560235120479169036368) (lf 1564827)) (node (lf 1035945575395639430) (lf 1080959575597350958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 882810541465698342) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 891806191956049962) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 16107044888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 963875879145537600) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541480) (lf 1044942872669356095) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035244966473436872712) (lf 123158389325848) (lf 828760195756130354) (lf 10035244966473436872712)) (node (lf 66524279136281) (lf 9150449837458353291292) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 1135024762163740748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 120959097798748) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 8560280145480326545468) (lf 6107144219)) (node (lf 1581247) (lf 15033761888) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095471648) (lf 990896930509520904) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 1044909888126124040) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 9150666003643397701648) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 7084387493895012302902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361843598311524) (lf 122606687518758) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3350935) (lf 8117504222524730900500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 3195253) (lf 882806686598234160) (lf 1188963496369373188)) (node (lf 1369155863667154960) (lf 1080980466318344216) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 64327135158293) (lf 9298167925027583557696) (lf 64327135158293) (lf 64327135158293)) (node (lf 1126035163082014898) (lf 1004423676470984774) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5570207763) (lf 878307492667850806) (lf 7674692312553558081592) (lf 5570207763)) (node (lf 33539064487979) (lf 1080949679992700956) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817037) (lf 8855419053356566134862) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 8559955857719852957704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478020867438799962132) (lf 11275468816) (lf 8560226106682844512324) (lf 10478020867438799962132)) (node (lf 1153027620231151776) (lf 1135030262674980960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 81370236190740) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 882786895388868628) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 102265856147480) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 963870381587398710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 114354578513968) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 801731996492890150) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 7674755353052736733222) (lf 1138821)) (node (lf 128105521160329) (lf 837769590141796376) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192781) (lf 113262180548666) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3539327) (lf 936856480001851440) (lf 13624369291)) (node (lf 12617924756) (lf 981877088213221404) (lf 12617924756) (lf 12617924756)) (node (lf 120960574849172) (lf 119860995244116) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712130743) (lf 122609103372362) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 14228414548) (lf 8560226100085774745656) (lf 10537312403)) (node (lf 68723570860061) (lf 11678318638) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983196) (lf 9298276025712291807322) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105591) (lf 801715508247674888) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 7822284257551779889168) (lf 1044943972986585158) (lf 270351)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 105013293449236) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3342685) (lf 801734199945347114) (lf 73733)) (node (lf 102816082649227) (lf 954868679756480536) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430928) (lf 9298239979323086733370) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856946225) (lf 909834889686761540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 990906273405468720) (lf 11745239183)) (node (lf 101717107859607) (lf 9297978754052024352796) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 138553498501216) (lf 6510272537) (lf 6510272537)) (node (lf 141303956185273) (lf 1044950569250971730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1008919577168183374) (lf 7674737350748855124028) (lf 14429905047)) (node (lf 12953559197) (lf 12886278208) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232471708) (lf 860288693024784392) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067569) (lf 909801898767892488) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 1116971880478769168) (lf 990906275016179792) (lf 1564815)) (node (lf 58829174317131) (lf 8855392014166615818286) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257863) (lf 909832139229970470) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 8117450179329202356244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 909820590465564714) (lf 10134560903)) (node (lf 131403384938639) (lf 117653516156952) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 8043708263219759530048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663492304) (lf 107764958199876) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 82209907429036952849072136) (lf 13087506460) (lf 882803391284674610) (lf 82209907429036952849072136)) (node (lf 12953526455) (lf 116558702215196) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 1080987063388209228) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 127558314983528) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 963849490866044944) (lf 7453376426261984362564) (lf 12550643867)) (node (lf 1581121) (lf 119858042454092) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 1044909887320743944) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17248952545) (lf 6936723450620822208532) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329809) (lf 819740897712504856) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 105565330604086) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 891817740988891178) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 8117513229723985657876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 945857082320945200) (lf 92918464454789)) (node (lf 12550856883) (lf 1080981565829988376) (lf 12550856883) (lf 12550856883)) (node (lf 7852433477) (lf 13825065036) (lf 7852433477) (lf 7852433477)) (node (lf 68727597867093) (lf 108858899685446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 846777892800528440) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 8043735265026314502172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 8855401042256591503444) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 7453250292487068925960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020038606868) (lf 1080956279210246160) (lf 8560235113882099269700) (lf 10478164998020038606868)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 860290892853379092) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 945837291111579668) (lf 3457297) (lf 3457297))) (node (node (lf 1324114368627269638) (lf 116559507521560) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 131405666967751) (lf 1116992771199696950) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 127556167467056) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 936839987327270950) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 936839989743452198) (lf 1138823)) (node (lf 1044936279962468488) (lf 1080963973643681816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716473473078771788) (lf 131953878499386) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175194347) (lf 101162318291000) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286283) (lf 837759150552727568) (lf 107759924707376) (lf 1286283)) (node (lf 31339772796951) (lf 1134999475544096796) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 138552693194836) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 990906273606893648) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 14631067738) (lf 945857084602859576) (lf 14295408773)) (node (lf 1423205656265465884) (lf 1080959579355742254) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053766869) (lf 9298276037806919712880) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 9298023783451228373008) (lf 936859780415881290) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 117659421818926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 958565) (lf 81371645861908) (lf 958565) (lf 958565)) (node (lf 3260709) (lf 7305757411287486660628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3440993) (lf 7674692304856976687146) (lf 565253)) (node (lf 1433647) (lf 1116998268757737496) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 116561118134336) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129454063665) (lf 936856487451033668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222791) (lf 107214597963800) (lf 1044950569250865200) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 8264979100320919928860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120868889) (lf 981897974504865868) (lf 8120868889) (lf 8120868889)) (node (lf 136905708339384) (lf 115456506323026) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1677893641) (lf 1008922877850550356) (lf 8560199080687033729084) (lf 1677893641)) (node (lf 2072765) (lf 1080969474960392256) (lf 2072765) (lf 2072765)) (node (lf 778327) (lf 891817738707189768) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 8560226073697495678984) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 9298113855443775946768) (lf 8560280157574954451026) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 8855401021365870575662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 8117459186528457113620) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 8560280135584721895466) (lf 13355835527)) (node (lf 1071961176664227982) (lf 136347495530520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 107759924928580) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 1376419) (lf 936846586813218866) (lf 10805715081)) (node (lf 136902151184567) (lf 131951865233436) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855771) (lf 1135039055815114828) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 7785513055) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 756690508969115664) (lf 891820485607211076) (lf 12550627467)) (node (lf 96718788228421268288241712) (lf 138549740404812) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843877) (lf 105012488208392) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 747678909788897300) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 85767007469592) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 105014769909802) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 8560280123490093989908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 101162854842416) (lf 92368171745412)) (node (lf 16308986035) (lf 1080987063388209176) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 15033172044) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 936859779543466058) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 138001394393243) (lf 9150548916650155622428) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 8855446078252865290324) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946140) (lf 828737101985349640) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12684861595) (lf 7822203192758487072784) (lf 990899677946413124) (lf 12684861595)) (node (lf 1663171) (lf 837765193303277614) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1004411578487455764) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 81371645476884) (lf 3293461) (lf 3293461))) (node (node (lf 127005338443943) (lf 138549740404760) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297862) (lf 8855446061760190873654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126030764498567338) (lf 12818743344) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 801732000922091558) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 7674728331454972461094) (lf 155653)) (node (lf 8486322024707362447522) (lf 927837185984806936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 864793388137316410) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 1004411580500721714) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171595) (lf 3539325) (lf 945859281344233520) (lf 1171595)) (node (lf 12416606357) (lf 1135043453861691416) (lf 12416606357) (lf 12416606357)) (node (lf 117112149942421) (lf 117661569302606) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1004423676739420234) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 1080969474624847936) (lf 7453376419664914595896) (lf 15944596496389)) (node (lf 9224227824150620029098) (lf 9150593952646429409308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 8855446079352376918102) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468700348) (lf 936823494652854280) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 12684894365) (lf 7084369458605781860368) (lf 8560199086184591867974) (lf 12684894365)) (node (lf 11953940561512599404548) (lf 864786791067549742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1597603) (lf 945837291984273428) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 6936804515414115024916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3342681) (lf 891806189405732906) (lf 1335435)) (node (lf 10994736881380318601226) (lf 954865381221548056) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 132505178595473) (lf 1116994970222952506) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943791) (lf 1044938474623066172) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771571773572) (lf 927831143100301328) (lf 108859436351536) (lf 85771571773572)) (node (lf 93696104730989123407855654) (lf 8855220867485170778140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 138552827412566) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621122617) (lf 114356457824336) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 16107724912) (lf 101162855268408) (lf 3691192343)) (node (lf 12685107357) (lf 1116992774421282870) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 1004384089891045384) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 7748515291257270468616) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 119856431841296) (lf 1044946172009840714) (lf 1826977)) (node (lf 1035945575865442498) (lf 138550143057966) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449944167) (lf 860288695038050342) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 8560136008302017871892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1613957) (lf 3162467) (lf 882798993238163498) (lf 1613957)) (node (lf 25841409253391) (lf 14362001432) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 136352327729216) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 990899682979577924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854089) (lf 116561319460888) (lf 127550597431344) (lf 26939175854089)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1135023662652096588) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 120959097733212) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 936852083834486844) (lf 1269787)) (node (lf 516155) (lf 14228455508) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 945860934235734024) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 8560280116893024223240) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 9150566924451595370512) (lf 127551134335080) (lf 6509830169)) (node (lf 981897982089117834) (lf 9150666020136072118318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860044900) (lf 105014501408806) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 8560199058696801173524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3506545) (lf 1044932977064558640) (lf 1122313)) (node (lf 62126769446929) (lf 1080977167783411736) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 9150548936441364922432) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 11678277678) (lf 97864320385074) (lf 1543675923)) (node (lf 136902151184553) (lf 963856087936237596) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956382669815962) (lf 9298113889528636407886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 7674512142180183867400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025429) (lf 783718703803252752) (lf 909834884653596740) (lf 33537051025429)) (node (lf 869299194305118368) (lf 1008926174573494362) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942187) (lf 860280997248581652) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 765693308298412052) (lf 3293443) (lf 3293443))) (node (node (lf 19596607492) (lf 1134992876326060056) (lf 19596607492) (lf 19596607492)) (node (lf 1695823) (lf 136351656640566) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465768) (lf 108864469516336) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342661) (lf 81371645968404) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 882796794214907942) (lf 155659)) (node (lf 101716168335497) (lf 1080959575597105176) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 9150449853951027707962) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358860) (lf 105015306780722) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476787339) (lf 3441023) (lf 103361878130736) (lf 11476787339)) (node (lf 12617973938) (lf 11275567132) (lf 12617973938) (lf 12617973938)) (node (lf 120960574963860) (lf 136353267253326) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130803) (lf 1044957722653294666) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 1335372) (lf 8560199078488010473528) (lf 10182981044251920580612)) (node (lf 1548349) (lf 9298275991627431346204) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 9298239994716249522262) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 74774038839304) (lf 1007711) (lf 1007711))) (node (node (lf 14832607389) (lf 9150422809263519252496) (lf 936857581392625734) (lf 14832607389)) (node (lf 116561454579844) (lf 8265006131814288850990) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852597349) (lf 1044940126843371540) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 7674674278363839266836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 1044928579018031146) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 12885426200) (lf 12550758539) (lf 12550758539)) (node (lf 131955422773392) (lf 8855446063959214129210) (lf 131955422773392) (lf 131955422773392)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 1080953530431176720) (lf 1044946171204288560) (lf 5301985295)) (node (lf 101717107957927) (lf 819740899189112860) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885333) (lf 138553095848026) (lf 8120885333) (lf 8120885333)) (node (lf 8121032761) (lf 990907373118521426) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642899) (lf 116559171977292) (lf 8560172059089269456956) (lf 14429642899)) (node (lf 1581245) (lf 1008908582387449914) (lf 1581245) (lf 1581245)) (node (lf 9298167940976811344028) (lf 105012487651336) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445859000902036996286) (lf 882780301540491272) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 138548129792016) (lf 945870278742392912) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1116988373153185838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 7453367392674450538516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 7674755355251759988778) (lf 4764803079)) (node (lf 91277957943849737030778894) (lf 16643981336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 1080969471202000960) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 1044942878508122180) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10035389081661512728584) (lf 136350381572120) (lf 7674692309255023198258) (lf 10035389081661512728584)) (node (lf 66524816023577) (lf 9298023790048298139676) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 1008926169741606988) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 120954064461916) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 864770297587499024) (lf 990895279363031100) (lf 6107389979)) (node (lf 1564859) (lf 16107503728) (lf 1564859) (lf 1564859)) (node (lf 141302345474257) (lf 990866691188293640) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249018097) (lf 74774576201736) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921925) (lf 837769591349788726) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098150) (lf 105014769352746) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375425) (lf 8560226080294565445652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188963496839159814) (lf 3277173) (lf 891813885987192880) (lf 1188963496839159814)) (node (lf 1466419) (lf 1117009263874179096) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 9150666030031676768320) (lf 6241820741) (lf 6241820741)) (node (lf 68727597867123) (lf 1044943978019749958) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 13087719478) (lf 8117414170323392626744) (lf 5570453523)) (node (lf 32439015923739) (lf 1116978477548535836) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 9150566958536455831630) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 666607518889443336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164982626875818004) (lf 92368641032208) (lf 936856481880997956) (lf 10478164982626875818004)) (node (lf 1153027620231119008) (lf 1135039058768003184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 122605479002132) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 891794094777827348) (lf 3326217) (lf 3326217))) (node (node (lf 30239724199943) (lf 105564391079960) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 981884780365316150) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742763) (lf 114362027737136) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 882796790993518630) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 909818391442309158) (lf 1204357)) (node (lf 101166412513416) (lf 12214255640) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750395921) (lf 116560715481146) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210991) (lf 1004411580903374904) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 990899676335603760) (lf 13624500363)) (node (lf 12617973908) (lf 1008898685977493532) (lf 12617973908) (lf 12617973908)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 111063493148746) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 14228676692) (lf 936849884811231288) (lf 14295408787)) (node (lf 68723839311901) (lf 95668786528302) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 7231952413996934955016) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 7896071233846752313360) (lf 108859436662854) (lf 778273)) (node (lf 12027736550504854511682) (lf 11677564974) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693637) (lf 81371108990996) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 828743702544842772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7231952432688632627242) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 963875879145439256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 909834883244310596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722831) (lf 11275624472) (lf 1044949469739221040) (lf 13892722831)) (node (lf 135802102669479) (lf 102265050841116) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885273) (lf 136355548954736) (lf 8120885273) (lf 8120885273)) (node (lf 140754200477928) (lf 115461539594322) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 963870385950048390) (lf 1080977171206242382) (lf 891816087560699964) (lf 963870385950048390)) (node (lf 16980123837) (lf 105564391178304) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 882810539452432392) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 909801899304763400) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 9150512881256066826256) (lf 1044949470007853136) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 9150539919346505515054) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 8560172037099036901396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 909820591002435626) (lf 11208302727)) (node (lf 855780147877691534) (lf 119852807847960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 9150512907644345892928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 107759388057668) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090458612408328) (lf 927831143905607708) (lf 891810590539431986) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 117658213859356) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 1117015860944044108) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 127556167565416) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1008885487810838544) (lf 7674737355146901635140) (lf 14698127515)) (node (lf 35738222010417) (lf 123156577386572) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564941984) (lf 1044957718224109576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 7231871355800711905300) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813457) (lf 837755296490422296) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 864791189114060854) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 909832139498405930) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 8560235087493820203028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 990893079265738800) (lf 756683911430455428)) (node (lf 12282388627) (lf 1117010363385823256) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 14227767372) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187077582389332) (lf 108864469893190) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1116999922186387510) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 8265096193911231774748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 9150548947436481200212) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 8560054936911655288840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164998020239958036) (lf 1134999474738790416) (lf 945863681135755332) (lf 10478164998020239958036)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 882810540257738772) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 990873288056373268) (lf 3490065) (lf 3490065))) (node (node (lf 1324114369164140550) (lf 123156577386520) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912858267791) (lf 1135007169977614390) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 127550328922160) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 945847186716229670) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 945847188998209574) (lf 1204359)) (node (lf 127555698237576) (lf 1135007169977434136) (lf 127555698237576) (lf 127555698237576)) (node (lf 12396644407632502292496) (lf 136351925076026) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194343) (lf 101162855161912) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279621) (lf 864780748316999696) (lf 909835981346619440) (lf 10537279621)) (node (lf 65424767508531) (lf 7084333436405832597532) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164759) (lf 119861129461846) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 1004423677142073424) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 14631329882) (lf 8560280143281303289912) (lf 954848892909928580)) (node (lf 12953559227) (lf 1135002774884286510) (lf 12953559227) (lf 12953559227)) (node (lf 121510733455517) (lf 105014501302310) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 7674692286165279014920) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 9664299024) (lf 8560235117180634153034) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 119858445107246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827461) (lf 122605479559188) (lf 827461) (lf 827461)) (node (lf 3309861) (lf 7453331363877431509012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122437) (lf 3473761) (lf 7453367404769078444074) (lf 1122437)) (node (lf 26941189349415) (lf 1135012667535654936) (lf 26941189349415) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 117660629778496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 936856481008582724) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706439) (lf 105564055535640) (lf 115455969345584) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 8855274910680699322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 1008919572671742028) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315186360) (lf 1044956066809086015) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410069) (lf 1117009268907638868) (lf 909830486070214716) (lf 3825410069)) (node (lf 16980091037) (lf 1116998271979421760) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 891787499385962504) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 936823496532164616) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 8265105194513416765456) (lf 990907374527807570) (lf 4362346525)) (node (lf 129207314800843) (lf 9150548926545760272430) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 990896932522786854) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 8560181044298291658772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 882803388063301680) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 138546787221528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820755) (lf 9150539929242110165056) (lf 6241820755) (lf 6241820755)) (node (lf 7852679219) (lf 909835982755938374) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026940553) (lf 1597608) (lf 945853786067976242) (lf 14026940553)) (node (lf 136901614297257) (lf 136349911810076) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 1135043453861691468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 666607514862911496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 7084252365015470014480) (lf 7674755369545411149892) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1080980470076670036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 74774576095240) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 765693303735009300) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 954848888546885656) (lf 1400995) (lf 1400995)) (node (lf 59929625501773) (lf 12214435894) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803241) (lf 105015306240048) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 990873289130475540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92368641532038) (lf 3375485) (lf 882808885621522480) (lf 92368641532038)) (node (lf 16308920467) (lf 1117015860944044056) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045589) (lf 16107044940) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 1004417079669555274) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 102816351084699) (lf 8265123215508996046876) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 9150593983432754987092) (lf 53332555767885) (lf 53332555767885)) (node (lf 140754468946108) (lf 846751500763267080) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14832345243) (lf 7895990169053459496976) (lf 1044942872938086468) (lf 14832345243)) (node (lf 1728707) (lf 8264979110216524578862) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 909808494965243924) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 7231925398996240449556) (lf 3326229) (lf 3326229))) (node (node (lf 100616656707719) (lf 837765192095219736) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 9150593966940080570422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 7785406512) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 7231952430489609371686) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 7748515307749944885286) (lf 548869)) (node (lf 8486285992611741450374) (lf 954858784151683096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 7822284280641524072506) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 990896933328093234) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1269899) (lf 3359103) (lf 990895278289027120) (lf 1269899)) (node (lf 12685041813) (lf 783718704608559132) (lf 12685041813) (lf 12685041813)) (node (lf 121510330671253) (lf 119860592590926) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1044946171204288575) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 1116998271643877440) (lf 7674737348549831868472) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 945830694041813000) (lf 1056863) (lf 1056863))) (node (node (lf 14832378013) (lf 100065222246416) (lf 909835983628353606) (lf 14832378013)) (node (lf 11953940565910645915652) (lf 7822284274044454305838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 1004418175557320724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 7231952420594004721684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3359067) (lf 909820588183650346) (lf 1597579)) (node (lf 12550791339) (lf 1080966172666970136) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353681) (lf 8265096210403906191418) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 105015977803836) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 954852740864573456) (lf 936859778536783920) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9297942725255005323292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131113) (lf 122609506025552) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838675991) (lf 16644333688) (lf 7453367414664683094076) (lf 5838675991)) (node (lf 16980091067) (lf 1135007172930797622) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 860278797419986952) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023615) (lf 8117450172732132589576) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 123154966773776) (lf 111058459918410) (lf 1269911)) (node (lf 963883583311200390) (lf 927837185985052718) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986815079) (lf 1004403883113906214) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 846758101054357524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 7453376411968333201450) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 14630469656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605092925651) (lf 138551351017536) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419314385) (lf 990899676537126980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26940249612297) (lf 117658683621400) (lf 127551134302256) (lf 26940249612297)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 1008923970718318668) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 120953527591004) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378251) (lf 702640708586242064) (lf 936852084371357756) (lf 1946378251)) (node (lf 516151) (lf 14362673238) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 945830694914506760) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 990866692060708872) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 8855446040869469945872) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 9298239972726016966702) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196226605860044900) (lf 105014501474342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178813) (lf 909808495837659156) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 97863783039024) (lf 9739988966106397196292)) (node (lf 1369155863667154990) (lf 1117005965339246616) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327135158341) (lf 8855446067257749012544) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 13087653934) (lf 7231970454783723536440) (lf 1812111379)) (node (lf 1116998273120780456) (lf 981870486714155036) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 9150548944137946316878) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7748299118475156291592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477269) (lf 837761899331797008) (lf 7748569367438147846212) (lf 33537319477269)) (node (lf 1153027620231151800) (lf 1135026964140097626) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13060808272824844976194) (lf 1004396185324437524) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211529) (lf 828743699055116308) (lf 3211529) (lf 3211529))) (node (node (lf 19596607492) (lf 95668786282520) (lf 19596607492) (lf 19596607492)) (node (lf 44535523139655) (lf 138550679928886) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621449384) (lf 122608834625584) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162439) (lf 765703199339659302) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 7453376409769309945894) (lf 9518817189505810874372)) (node (lf 128105521160359) (lf 1116988373152940056) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412305) (lf 9298023806540972556346) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 97864320278578) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3473791) (lf 891820483057057840) (lf 13624270987)) (node (lf 103366442500244) (lf 92369446338588) (lf 103366442500244) (lf 103366442500244)) (node (lf 117112082825364) (lf 138552290541646) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130791) (lf 111063493083210) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 1597516) (lf 909828287046959160) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 837765199477293102) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 9298276023513268551766) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 74774575710216) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 105562780467216) (lf 8560280150977884684358) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 8855301942174068244526) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 1044916484390510612) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 7748461254658811691028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3277149) (lf 93465736511530) (lf 1089541)) (node (lf 15772115115) (lf 105558217064472) (lf 15772115115) (lf 15772115115)) (node (lf 1080987069898670224) (lf 9298167921729048674362) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 111057922768944) (lf 9731956875)) (node (lf 101717107957911) (lf 8264961085922410414108) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167513) (lf 131956428636256) (lf 5839167513) (lf 5839167513)) (node (lf 113643749955258445950943288) (lf 1004423677276291154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 116561319460940) (lf 882808888305942588) (lf 12282159239)) (node (lf 12953559197) (lf 1080966176425508922) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520860) (lf 74773166424072) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 7674755336560062316552) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1008885487811264528) (lf 8560280156475442823248) (lf 1237135)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 7674728321559367811092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 7748542331546732412970) (lf 4765048839)) (node (lf 96218744414351) (lf 16912449560) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 1116998268757835840) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541456) (lf 1044942872669577284) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10035389090457605750792) (lf 136352529055768) (lf 7674728338052042227762) (lf 10035389090457605750792)) (node (lf 1405189058262908952) (lf 10469605404) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003542139091) (lf 1080983764853276748) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 127556167499880) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 9663873040) (lf 1044938474891575356) (lf 10537361555)) (node (lf 1564855) (lf 16644374648) (lf 1564855) (lf 1564855)) (node (lf 123709890896033) (lf 1004423672310235144) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018081) (lf 747678905225494548) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329821) (lf 9298275985030361579536) (lf 12953329821) (lf 12953329821)) (node (lf 51132727140427) (lf 8855274924974350483510) (lf 51132727140427) (lf 51132727140427)) (node (lf 1621361844068098148) (lf 882810541734133802) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408193) (lf 936830093601931284) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496839159812) (lf 3309941) (lf 909828284765110320) (lf 1188963496839159812)) (node (lf 1378164161762451474) (lf 1135023662652096536) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 7852499029) (lf 9298239982621621616704) (lf 7852499029) (lf 7852499029)) (node (lf 66528306159701) (lf 1044943972181205062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 927841589735833654) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 67623924949035) (lf 1134992876326453276) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 9298140911126400680014) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 666607519426314248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 954855489643642896) (lf 936856482417868868) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1135043456814514296) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377))) (node (node (lf 56628540203047) (lf 1376280) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 1008906378532192310) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 115461539381296) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 891803990382477350) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 8117504232420335550502) (lf 1335429)) (node (lf 127555698237606) (lf 100060658843672) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843418129) (lf 119859250413626) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 990896933730746424) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279627) (lf 92369916657680) (lf 1044942872669356080) (lf 10537279627)) (node (lf 1499191) (lf 1080956280015552540) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 131955623329876) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 111058459811914) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 14362632278) (lf 936849885348102200) (lf 10537312389)) (node (lf 1423205656265465914) (lf 954858789789138990) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 8117396129536604045320) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 8265006115321614434320) (lf 8117504252211544850506) (lf 221199)) (node (lf 12027664488512300269574) (lf 113261375242286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 893029) (lf 122605479493652) (lf 893029) (lf 893029)) (node (lf 3195173) (lf 828743703081713684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3375457) (lf 7453313361573549899818) (lf 172037)) (node (lf 1548459) (lf 1008911876090232856) (lf 1548459) (lf 1548459)) (node (lf 50033618231379) (lf 12885524544) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 1004413780731969604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 95668450738200) (lf 114356457701424) (lf 11745222795)) (node (lf 100617327796375) (lf 837755297698627612) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967253) (lf 138554572243056) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 115455969452114) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677910037) (lf 1135020366734786638) (lf 7674755365147364638780) (lf 1677910037)) (node (lf 139101174472861) (lf 954868685393788992) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 882780300131205128) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 7748569334452799012872) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 7896161305839299887120) (lf 1044949470544724048) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 9298113871936450363438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 936853736994242598) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 882786898073387028) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 8117504234619358806058) (lf 13355786375)) (node (lf 1071961176664260774) (lf 123151745384472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 7896161332227578953792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 122608700719172) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956873) (lf 963877533110681628) (lf 909824989048946738) (lf 9731956873)) (node (lf 16711622839) (lf 119857237147676) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1135030259721961548) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 127551134302303) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1080943082922508304) (lf 8117459212916736180292) (lf 12550627475)) (node (lf 70922862567473) (lf 131952670539852) (lf 70922862567473) (lf 70922862567473)) (node (lf 9445746397716005126304) (lf 105012488142856) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248821441) (lf 7748380189865518874644) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075617) (lf 864776894657298456) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 8265006136212335362102) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803301) (lf 990896932791222314) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 945837292856688660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 1044936275599491120) (lf 79174032212100)) (node (lf 16308953267) (lf 1008926169741606936) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 14362001484) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250681444) (lf 108859436556358) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 13087752250) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 9150539909450900865052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 8265123246295321624660) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067049149) (lf 765686710691774472) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361557) (lf 95667175669776) (lf 945863681672626244) (lf 10537361557)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 882786897200971796) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1044916484390125588) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 131952670539800) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 8265096208204882935862) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 12818677808) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 1044926379994775590) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 8560280133385698639910) (lf 1335431)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 138550948364346) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 882810542942093372) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187973) (lf 10939924496) (lf 936857579513495600) (lf 1187973)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 1044949475577888848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 15033720928) (lf 990893080339775544) (lf 1237015)) (node (lf 12953559227) (lf 837769597523804214) (lf 12953559227) (lf 12953559227)) (node (lf 139103053766813) (lf 107764958093380) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 846751503984590856) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 113259361976336) (lf 945866979670638666) (lf 1319063)) (node (lf 127008023109831) (lf 123156980039726) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 860280998456541222) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7674692292762348781588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7674728333653995716650) (lf 10000343173)) (node (lf 26941189349391) (lf 622616) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438002440724053245970) (lf 119859653066816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 1004417079266902084) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892968591) (lf 107215269134360) (lf 1044956066809086000) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956272724) (lf 963886874261880908) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140754200363192) (lf 1044956072647655516) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 7748569363040101335100) (lf 2214797321)) (node (lf 16980091037) (lf 1135012670488936512) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 1004411577682149384) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 936823497069035528) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 8855401004873196158992) (lf 1044950570056351826) (lf 6509830173)) (node (lf 120410416439435) (lf 8855446057362144362542) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 990883183862710310) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 891794097328144404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 909824986230177840) (lf 13355901063)) (node (lf 35737416622097) (lf 954876376337989656) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933445) (lf 9298113881832055013440) (lf 5704933445) (lf 5704933445)) (node (lf 7718199347) (lf 1004413780866187334) (lf 7718199347) (lf 7718199347))) (node (node (lf 14027071633) (lf 117659019796566) (lf 8560280139982768406578) (lf 14027071633)) (node (lf 12953526441) (lf 138548935098396) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 7896161339924160348238) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 85771570872336) (lf 7748542345840383574084) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 1117009267095699540) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942181) (lf 122604674252808) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1008892084880637976) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 116560447045686) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621465828) (lf 105015708942384) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227973) (lf 990873289667346452) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92368641532036) (lf 3391869) (lf 891816085010481200) (lf 92368641532036)) (node (lf 133602945163411) (lf 1135030259721961496) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 16643981388) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 945866978798223434) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161436819) (lf 12886237248) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 138001260109995) (lf 9150566931048665137180) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 9298167936022699835476) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606779068) (lf 882780298319101960) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 8264925050528321617936) (lf 1044942873474957380) (lf 121508719730843)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 7453286327881157722132) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 864786790262095896) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 9150666024534118629430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722712141) (lf 882810542271004722) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457359) (lf 7674674288259443916838) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p35352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1bc83a6878f0dec1e343c986f60f2222bc37d08ad12862a184a08947150c251436786960d9a1b4c34b06d10d961a583648aab14fc2aa44e58a821392270c54109c1137e2a084de89c715042714b3d86f6477a2a9c53f0aa5154629f85508aaf14fc2ab43ad86f20eb22c2c58516790cde0e78336a44b150c9125231869e48c2980c04523f918260ed860890ef038402c82068eff21dc3bf4259840608242dc825880eb095405d80b300e91e3e3c7819aa5ff00e41c347b390ee1eca97ec05903694bee310864aa03b19ec1c387e310dd3d5e7ab901ca5f31dec43742538e5a094c0da43ad80c216fc1d652f783be1b443658280a5eb02ec05b802c870f0dbc1c352f38a4215528edc15b23b5401e230847708e63ec2591cb3313de0b1c591445586fa11527aac47708e63d527abd2f31eae11fc80352f388d6119c7aa52f186a202cc90b52ef837a0c3c0a4816ea5db06fc421816f0f171f643c552eb8b6a178a974c4bb096e12b45384b218c3a186c2c3487590ee21d24f4cb2113da0b244f44b21859a0b2c59052e79f72118c8bb52e58e261c6c37d44558cd21152592cb2513f14b8e3a386fca03b3d6c80e84692019115607f8454a5c30dec2fc8586967b15dc0108208860f0d341834b25967a0b1c59252df81ea115a96ec281005a08cc0ad8308a5b7015410452d98b7a16e439652d7844e0c125c8c26317214b561be80f508a94b4e3688306a4ab1d1c92a52d186fa11523b5c8350ed54b3e0ed85b50409092e054824a86130d3418452cd869a1b44184425b86a2096a965c34b039e0d92964c58f0b954b1e12b92c58c5218942c352c3896a12cc658436d8eae0db2960c58f070d4afe5d18c4504be26aa95ecf6702763bea95dc71b0e221af295cc59507111f8e41a87e2902b03ac01b846b244e4884086477b906a1dea0f3c81510ba1e6c0f3477d8f961df295bc5730aea1b7295ac56b0ada1b728f6c5bf23d90ffe29f8423016a0ffa959c34b0eae075c1b452b18eae075c1b552af8c2a0d2413180a904910cde19b92ad8e960daa955c73706b94aa60e9836a800f028404d800700b200b2953c36f07b616541c252a58b264a8e01981e8a543164c374860aa53f1e943ca529da4f21d14396529b83aa49d22acc7570ab14a6635886b30e594a5e09d847702194a560418220a52708a411583c88f5b21e43d6529182763daa2acc53f03ae1562947c59b0b2e4602946d28d22da16648dc528d8b2616548b7528b81fe1162153c347054d4a263b387dca50f00d41c25285855a47b213fc02d23e209fc15f528381160f12940c15502a20f1293fc54323e600b40a781b48f4f22243d3527d8a6e152c0b6927b90721e0e4408782a4f31b343658586a4ef074c93ac0b301c1081e0ed8206a4e7022c1e351ed83b647b2938d0b707aa429a937c34b0ea20b6c1b6526d8bea0f1c1e180250da6161a797cf231e7a0f54797526b86960db2934c19701a1499e0a584caa403151405f9200a4cb022c1e452638a3e498619f8702a4b714dc0e5925b0a96497e3ea883f908220fa92ec1d301c1496e0e58360a4b3010c907802ca4af0d3436c92558c361cb2929c53f0a461552928c541069a1b6c396438f808e0e3a927c59103cd49362d6804f0735492e0f2924980d2491e3cb876790f61d9a922c6210c9d490e06e80a48d7f1e540f346bb8d7e1c4c35d524190b61e6291fc75d0fb548f6373847d0cf948ee2f58606a47317b43035237a3f2215a91ac7df10b721cc42d52338dd219f23b1c76310da19f2918c69d02660afa3f8c7f110f21f6a917c0dd00ed48b62cc803908fe0e22915c5810ada0e42914c46b01d6043a913c59b03d1489634e81330949488e08792218f361de642e8778a43f01141c7521d8c3e193a90dc1a1033e096c39182c0a42f188412d407f8d9e138203ec07f002201f2329c53f0ab1000e1e880028c1b0dec90b46098b6a083c159805d04111576306855d0c11193632687150ca548662f583d70c15485e2fc8095078d483e07880ef03691e862d592130b96483c3d052018c560ffa8e5c35104b11c162a2862b0805001e0bb8181013606d407780068e071c0c3888704800f076c052802d02ee06048e54003800e000c90052158a8a0ffa3f7c8350fdd217e3878643110e222442f47e790f21fc23aec75d0fcd484e00092118b5607ca907c87910951e9643c87a4a41b1fa43f9520b87ae4252904c84b10d2480a903c763102948160038001109b16a41cc475f8ebe2132901c5cb0ac619d23d7c7630f5d1fa63af87e8a40317ac1dc51ff8d4e172a8fec3770b3e0e3a12ac35104a947ee1bb838ea3f321e43d051f78b56172a8fac83d0ee7218c3b951f3825a04c401651f1825e04ac01651ef8a8202d4058802d0896138426f85f5078d0dae1a5836a81a702a412f80d2a3db0184104435f86860d7a8f5c07100e600b28f4c7190e2a08a412c51e7897212dc2558a74a3cb18ec31c9122a3c70f7c79c51e194b633542598cc8a3bf05440aa83c8a3bb076c01085770415476e38c8711045a0c228ecc7190e22054c18351d7a3ae18e431a9088a3af422c31d914ea3a7474c8e791d598f610644ce51d398fa474665784151351473e20984091911473602c91cb80ba06d28e4c26104ca26027e9c45f08da3f4a1c1c36f08ea0e0a8e3c1cb06b9) (ReplayFast.packedGroup 6 0xeaa98cc1cb26314ea60af8306a4e349c4849537183aa1d2432943e9a6e20fa29d3c10702d94e964148838a7470d7c9d0c171273f1e243ea539d815603429cdd357070d1dde3018776a7331d4c3295397a6d6089c1b5819d03424da23d7c71d26851d863aa92a88a4b1d242924123813a49fa090c123024209bc3d78760a72b087c9b2c14926c905460a7815100594d961899364a55b074c956478d8ee61e329c9c8290ff94e46389871b0e014e3e34a872ca71b0ec49c5c61907d14e2636a83070cc7198c3965387839e1d541b553858b964e0e3af8796a7032cf4201537f824a0aa29bec05700ed4dee2fb8234a6f31b6418453778d9e145c3804777815218543bb537582920c3c0b85373862a1cdc1af5371a61a03429b7c0a904be03429b6c5070e6a152a9b5c2270e221c5418481a926854da69a1871d06114d9e0a493658d8a0bda9b1c7530aad4d8639b835f26bf1bcc9aec86d0f9d4d6e0fb82c1035e47a2993c0a7032e4c9a9acc04507194d5e3cf87e48edf1e9c3b744cb8d920ec42655355a3e20b029a9c0ad07d54d4636d84e4a69f027c04c802c8d13139427184450a6518463d6879304de1a243088844a69b097c0549348a697010c052534986be4c840685347816203829a0c61504c24d029a2c0b32687089c8e55341a64a219c32047cb8c061ccc287814b0d860ec437987cb0995209e4138780a67f1e0c3c748858de61e2e3c58884a67b053436482f68f0f05c43c380d0a6770534265533980aa081a963d2c70a9549a69348170a66f16d4103533583a2194a999c4050ab14cc60aa84e2a65f111426e48838b7e0eaa3e5c7cb11054cb60af86db09c54cae083816ea6531c8c253532785ee087c8e55325837a4c8e3a0835ea6431dd43ea531f8166472a292c525261d4c763a1835ea63702cc98553198e860d7c92fd25f0a954c5e4308642a4f705c493d854a90cf1f5c433531583aa1552989c47320d54c460ea8652a61f07442aa4865907e2192986c7fb0edd4c2e31091caa61318ac8e553078b66178a982ceff08e63c3a979c59f07154b9e06681710f0f1dcc3c352dda40e1f8296bc6c309914b1e379886d10710db61a5836ca583014402981b49093066c424477781a219043bb8866a573187c32452ab8d8621ca94bc62104ad1f163e28842a52b087c17b529383be4b72003c043000d4a1e2cc86bea3df02bc8f7425386a2094a13fc34f04fd480e2c6920284b3076c12c527d86a24b1a936c1bf24f9499e019924aa4131634904525ba00e4b9a92ac031252d48f62c9923ca44f166c919521b8686496a8e3c53f25e52c9601a92c091271b3492a424b8692092a448c35125ad223e4f48b24911b0d0c955488986de4ae2440c36f250d21fe2f7929490f71d54327487986f64a4a439c53924cd218e0d1921a909b0dc44264841806e489a41ac37b24d920ae3a286fe86c30d0c1b04249869209221ddc3730775034e0e380d28a9714dc2a5439586e20e521cdc37107350aa61a382a887730dcc1dc42ab868e0aaa152c34705490a8e1a382a285e70d14179424d86920932123c349048d1f661a191c686bb0d0c1ae435b86860d6a1acc34306b10e161b78384870700e41c1438186de0e021c4c36f071110fe1ba843e872f0dc41cb439986e20e621cec371073910ee1ba843a88870dd4221443d86ea10f2265c53909950fa629e83e88faf1f643eb47c58fb21f123dbc7d90f6d1dde3ec8776833721040cd478990821e22400c84110011f2e420882a8eeb21043ba479f8f961e7a3b6c7cb0ed9003e41a800e906320d44184823906a208a405c8351015205e41a881690c3218c43047ff90c61ffa436c88110fd20a644088288ff322043fc47bf91021efa422c88910891d964448764904f222441347fb91121fea3dec8890f791ec644487b090bb2174436482f90ba20ba410c85d10411f2642e87c88f7721743dd480790e6201a3fac8730fe91eae43987aa903b21ec40e480590f620123dcc87b0f711ea643d87a88f2721e43c9475b90f21d6a407c879101d1c3e447870e9117224c387488791161c3a424c8910e1d211e446870e908b221c3874567908e159a3c9c8450acd1e46424856683371e4c0cd478d8f22066a3b2c78d0335003e3b2800e8ec31d84007475b8eb6003a981c59303d14b86023848707210bc61a282f085eb0d1417a42f7868a0bda264c53909910fae29e83ea876f0dcc1db43b586e60ed2220c37508813f4e23a8fd280ff150403f436d83ae0db296dc1db25b54b7e0ee92e0a5a70d34969528b86fa4b7a942c5bf25094a061bd9280a5070dec94152738cd24a2a932c37b24c948b61b7922ca4a70744929524d86f649ca915c3712499487e022922a871f0ddc1c7521786ee487a8f4c351242d095e1a8825684bb0d4412e44038a8a100a26ec54109b90e361bb838c87230ddc1c8438b86ee0e2a1e5c37b07950f161bd83c487870dec1e143fd8a8a0ff21fdc54507f510062a28400857b0d3c15e42c1869e0b02161c34f05850c2e1a6830a860b0d341824303869a0c0a104c1db041108160ed82048417076c105445986fa1162229c37d08a5080e0ed820287570de41d544a98a8612a2253c543094d12962a184a485770d3c15d42bf869e0afa8efc0b723d10a060ef8280846b077411a43a986f20ea21d2c3790749)) (q (ReplayFast.packedGroup 6 0xa7430b850b0f0205ca352cd6128f6371c2cd82891b42078c3cc87ab00860ce46e286a50c0609ac06180a5011636cc1ea947e8d4b36840f1879910b651dc1a8834b0c0e18e46db8b35170a085413180dd1321185e2cd86a5108a078c30b943ca9031aac33d547ba8f6368c1a6834f01e60a0432a8dc70b360a146d28da90e421c641a58dc50dfa1ba45ed94810f36217433b82cb147952066e3859b03c551de2f694771b3d51eea409485042651eaa43c85b0c095216136828c97b331b41658bd8a90710940705481a90251ee6e28da90e421c641a5947b1b8d52066e28d27006607843cd885d1b521c8438c834b042a0b8c6e386fd0cba489c3748a3d097631c2a3fd3011b5551f608692f90cf551ee37e86e9167d51e62c586370c0d51de1a683510bd217ac11a80951b6551d62d4804d073551ce01b810d24420792a38c7190e4e1af2964c5a9259151be2d983aaa8db197c076843ea8d71c6439386b8a8d307a4a33c67b28cb21743cd5463808247eaa30c65d0cf5517e1a7835100aa080a9ccc421273151761a286c510891ec63d887cca6931d040e382652691516e3eb888aa8b30e049ab81e4a8af07740ed8256a8ab1d342ee864a8cc7199c33154538d8a1bca9e0c02d25ea4f02a28c03703c1513e0dd8170a89b472c12d822b03f6161aa25c55528931c4c253544783aa109c9cc5445834e13929c5c0ad2715510e38987230c955106019859b287f01ac923d24703c950de3a286b8a86b1d3c35c5425815e02c401653c58a464d9e3a7930ea6434c841b04147828e05c2966c1490d8a0bd2684c32b259930b60eb93c497f71a6c1614b2d89d60ec4203919693eb10b4329483b86660daa345c68b02520aa23bbc1d305ca20ea2c2c1d301661614a1a91ca8e5f141c0b8458583a62beca0080b303ba087c044942b286e07aca1d87770e5e028404f8237063e4ac41b583650e260b4c2c291ed13ea345468b8b03185a29ec3e08bfa93eb27d468c860319a927d65968a7f13ea47cc6844b2d8c062ba46118bef14ae1f06189936728521ecc3e049f5965a29fa397c77703a650aca0080a1046e0c7c958836b0e5e27d2596c4a71a1127d65b58b2d13e94f6e2878884965b2a5459681b9110a143c5aa477783a62beca1d80b3286e0944a1594010eee4f6c0df89fb13ee1cd42839425110a4d0c4f5543d8f3e1e42a12c60313e14f861368292a7b7074c57d8777285602844e8527783a65092615c59d070d2bee170883b8ea249aa3bbd43f097a49dc39a81c503a602cc044943703d650ac10f81dd2876028404f8237063e4f6c1b583650e260b4c2c291ed0eee2c245768ab1082604942a5883b0f660aa4345943115f51dde9ed81c5287a30ac3018c2502920c4c3bb4c2b8e6a07144428c2517a24f84092883b0f660aa43459431185522161898884a87b30c4189943c8eef1ddc9b3543f83a60b14a12543d961230c4283936702921ddaa1dc32d0ec149dea1d80a124ed50ee0e9872f280d49de0e980b3286e07ac93b82d3284950e68f8802d04ea0afaa1bc25b286b1c54a03543384f20c1a93bd42b0166074c196836b0e2a096ca19927706961c5c01e858503ba022402a802d01f247b43a88713280212f425984a11a1d50cea1580b303a60cb41b5871504b647b42c28365058a1d4438981c501120774a008405013e12f45868c0119ba0494282854b10761ecc154868b1a1e50c68f984a6a4b302240ee9258a85f15ac2ef4d09896a3422a15c1d3285550b627d84f519fd4fbe0df93eea8570b7ca1254298596509e0928687055150961968364a24b449489186ab2389449635386ad224933c625a84bb19e14b0e52492c3193d5036a068a4ca8470d1436286131089508609984a8a83f507465184bd1489507625884b31499506e25e91e081f303f407c81b4a833140c28284eb1601505e22284a0a82b5054281850713b5505652e850513c9504e222848ea823100c214540f89723262a06c4b71485502e281850509fa2be2a04c1d3280f0cb41b54127824a049c5f554058026006c03d540385be1c54935540186624ab29ffc1d10a46154a9fec7110c9d4fee4cc840f18a94fe631580bf08014fde3df87cea63b072c98e533b8d924cea9fac407082a267a9f9c41318fd4fc69f889c91396104c4d953f1a7e2105420c8cd8a7e3345420b8cd4a55f071c95787410f4e1f341b053ef82921b2427782f70eef4f0c0b845e783761ccc3bb45e58bca15a42f3526983761dd43c49268a7db06ec20a936d27d747d406848798c564c2405f825b10f207e40fd83ab08054fa605d820104b51e363c680d0a7cf111425253cb8c564f2a9f2c255035e0b0a9f1c7570aa94f860df841326d94f7e9e1816ea7bb4f6c582850f19a94f6e283850315d94f6601f8076a7af04ac15d53d58ffe20f29e9c133094d4f4605580a9175d4b1e39a92c6a79f4bd412d53cd86fa0dec26f53278c1e4c9a9e5c0bf04b54f260a9818ea78f05640da53c58eae155a9ddc2d924d61c4c38a93baa7871e243e1488582921b144428170a78308a48e553bf8ebe159a9dcc1f704ae095439193b8a77b111427053bb83ee096c9dcc1af05814e5e2229224863f0c7c9cb53b7844e4c2605f9308a76b1d7c3ee53b383a24d8a9c4c34d27114ec601f92c100594ebe0d480e0a75b01041c653ab8b76) (q (ReplayFast.packedGroup 6 0x1d7ca5c8387070a1724a5185ff078e352c3c983e508720e5275fcda51bfe380c705803b249e16a43cb875f0b9218dc6ee4e6d87d207926e6c235047134c61368d311c9a35466e68e6d1aa13a7e04482349cdb3694736804d00763b3c1a7835103ca1e543ce875d0ed61f8c034888101860f7c1ea8ebf1d12022ca568e9f0416004405294bb831a08e274fc5730b4649341f283989b9b00ec767834f06a247740ed81b103560154105857303ca1e743f18385254e0f7c1ea8e9f1d7e3a2401e808b01ba499401680a5099a062c0804d319a6234ec6e694b19ca6378431b94a9a94e078a6e6cda5007637346ab8e7128be083470c924f0f2e1d7c35692c89b9b00ec69d94b9294652b4a5885ed29523732a58d4b9294626c432a865f1a95528e01d8d3b2945352e01d834f06a252ec6a281e50f3a1f8c1c2838707be116ca588d4aa97700ec69d834f06a20154105857303ca1e743cb87e30ebe172431b8def070a0f7c3528df0936300ec1b78d3b13621e4269dcda5069e0d442d185a90416015469d54b987aa52de01d94b583d21e743f18384a9670f5491d4d319b4a34c26f2c03b1b4a07943ce87970ed61f8c3af8387296618dc6f254b3869e0d442e485cf0b46082c02484bb00d552c6266808b08ae0f2400e93bf8ae6082a1f4c0350f3a1f8c44092a707aa0fa2695c5a9009a00cc695463180664efa1f4c5a9009a1e543ce87970eba1dac3af884d00d601a42e481c1015618dc31883e8a95f00cc3ca924ea95b0d341a894ab8bf2025411a54a383ca1e5c6f4875f283718dc2e44d319cb239d401d8d30a77f26c43f24d318b520134695c1e50f2a1e743cb875d0ed61d7c1cd806b096a172a3b4c29d242e16242cf8351069e15a41058055069a15ac00d856d003a0a0402480110ed20e324c8c79503c51da61a68351046a36943b48d5b1aae34ec6a88d2b1a6217b41b885a90d4e19749df85ca8ed336944c887270362129c22d872b0e32506c3b4864b294616a43538ed91bf600cca54c637249e529e9c185c8a9473b547678e09006619740f2879d0f361dac42e806b0cfa12d43018ca08ed31c6439386b508b6328c24b94a31d62382401984851b1a04ec3b454a58bda1e4aa51c5a90b96528642a949f8f3e4fd2a0dce6d1c0639d4019865d0d4e19eca32924e93231c6439386b50362129ca4f89911cda506c73a49918e32068c63b8c7f132212c4243855518f5527e38c87270d6a356c6a8941b8d4e31fa663d49b198e506c529549d897a331a52dca5b292f525c5f949b18f3e493a4c8c1a30e32125c51f84b3027631ec6c184810aa925e64c8897904c226c2a4dc49523c212c425a8a56a93315cc1e35497858e0b2c6274dbd8b1a36f2a4ac5e92499524e1cd8563087d524690387eca70b16449c2924ea7eb00cc92749bd896a12f44de49c99382256425989c89b8f14f4056819a8ed303a403587690ef204324a5c94b059225326e2c76b1b8704ec0354dbd8cba51ea6dbc75d1099003e007879c9b674fd4644840b134d36ae14082909b4b0d3c1a88d618b7e01841054617869e0d441e183c50ae6006c105429d9b4a36f430b8db7053a0f746e2429d853a35846d98dab071e36cc6d586171b6e3694390872b0e32167c6e186491b8a1bec31a8cdb1b4a36f43738dc69a4f167c1c746179b6636ac6d28dbd2602370c2c88dc70c2e11bc353867b10e21e7ca4880dd2546349aa48c29d1ac236cc6d58dc70c2e4c046e185911b4a36f423786a70cf621c43cf8047249e00cc69393ad0232523e03b948d80360292a2cc03b0b3a5162a45c79f03d1369614e8d611b4a370ca3f8dab1b6700ec2ce8db2a913062c08e547f8b3e4b826dcc3ed0c1936966d28db9053a3584a3f8dab290b011c243838ca8ff164401d845f28ef4e6c0f44da58b220a746b08da525c236ac01d8db383d21e743f1838708e6371a6d4c5a90729369614e8d61090616442b6928b099a36cc6d18dab007607a43ce87e3007616441c283d51b89368e023838c853b521414e46a5899a499233bc05707550a76352803728a21e543ce879b0f5a1dec42e810f021a19dc6e3829d037a185c33e867b062a1cdc1668da906ba36943e882830f66368ca14826e8cef00dc35294510f3a1dec08685890b3a36aca319476853b0a746e185910cee00dc0f4879b10ba51fa917c057245d521623b8dc6a8ff371c30b947b8d4e11dc33d4d9f88fe0e1a33bc29d1b86371c353829d1b8616440f1879b10ba35846cf8dc70c2e0a246d486770dd237126d0c79b10ba19da6cfc29d1b861cac38c834b1b3e3684a3d864b167551ee31b8dc49b3f085c14ec29d0b2e371214ec29d1b8d185e32e86171b451a9607580e91b722f6c6d1429d853a00dc0f4879b10ba1e743bd86a51b3e368c074865d08ee00dc1a7834b0cf6043435082e7042651de09d8d269b3f0a7401b81e90f3621743ca880f0c2e2f6c6dc846b102a03ac68ec67b181f12d421f4bdb869a0d3c485c0ff0cd20a02422c59f28c51a9614e80370d4a07a46d2879b10ba040c148861729011a9622d847f25e636aa30bc34d069e195432d828101fe36e214ecd1d069a0d041a7835106963584a3d830d05120a1c6d28dc71b46166c32e8dc528ee0cec19c82371b3e078c3cd879910ba216c352890b181e2f6c5c98acd0cee19f430582ed05de) (ReplayFast.packedGroup 6 0x5336923806ea99708f40f954c981ea1162a63c85d10a153162a1854101ea114aa61c37d24e5530614b826ea97f015c1d34af395f213b457954bd8db6057c18454b9862a0c4c50f547b83b6085a441c06111050c9e19392d2a76b1d3435e49c9a76a17224dec9bd1391303e2c6947a902f1dec40b8c0ea963013c0f954a38bc2178c30f9298a91f16d491754778b660ea2a2fc6a7097d488e91181e8a84319d430185c4a7471a9c2e2539b8bf20f229c1c58b13fe4b269c181e4a50f15941dd52418a5214cc0aa84e4a46716a40268398a45f0ab4104520d8da21bf2902c5a90b953b3e3018c969d6b0a0c10e4eab90321df40864d758e361c4c37e4d1f8d3a508268ec56b0ad20fb41d48c2b80360f1a5c3c22d02b60c0a550c0ed04e22e1c0f448e3899a4a2a372c03b185518463a1854a8487090c550834188b619ba121caa108b6185c0848dff1aea3aac14f82a1052634747298e59006e185c6ff80e9046e373c0f4879d0ef6043c08681b90f321eac3cd885d0f2a1eb42f6830d1a3e04241a0835106961974138867d247a0bb417786e51d6a05c46f0824311c61e0430882669d5703a401b8da51cb12a867558ecf154136962cd865d03ca09bc5c3c7ad0f292a8611b8dcf0c2e37fc6ba80e9061a04241a8834b240a48346d28b871cb20ce419d88411ca62a845db8795037a1b9c3d68eb49b4b08dc6e78da5021148366ba84771cb1481632e8e589d9f19bc23a84731b313afe0de93a29d6b09bc138829905da05c49cf888c8f2303746c141ef81da07ba3adc59d007607a20f7c65f088107b6084834d06a207bc0f687910eb617a404082349d57185c149466f8b3a19ba73ac03d245d1f1e3d687c6848704241a0824104862122738c73d06c139b61ef8888981f303c0864b7b869a0d441a58b8506222dea6b2d1f903e5185e30b859d1a3b166c72c46178c2e34746b28bdb0cde11a423f8eb89b270ce414a4d83807a523a6b9c015004602926b8d22728ca4c0a6b2c03b17b6360c6b28d711b32119c32d82831ae607943cd885d244e364a6b2c2c5052a2f6c6c1803b1b32119c32d81e50f2a1e743cd87990f4a47e43f1885d0f560e2433d867d1ad2042411b8d651b2608f42f6860304ce0884164800903e1347630b8d1d1ae9398e2358e4d8cb648ca68ec03717b639040f2879b10ba1e5440780eb1cb211ac32d8d1d1029185e30b857b050e386411c4e2da91621c270cc34d06a23a7a704c47308be3ae2701c6a90cf5379601d939b249d374e23a83869b8b030c03b4da5847a37826a8c1e31a63490430349ff8b5218d42e447698c761722001c3e70006483490243b98b5217221b7d20d07710a76131826513fd042614e876906de34c40848d51007616740f2879d0ed60d3c1a885b5041601246d2806b069e0d4496782111ab536961a78351259e08440a08d5a9b3f2f4c1658c449aa334c41a78351259e08446d28e2d1a6a00cc69981e09a7715ec11a47678ece1e5c0f04d338f3a1dac690c14107d10426698834f06a216d4105801b0092004496782111a66042469d8141027a348269dc599007607943ce87e30ed601ac6cf8d20821334d46ba859b006604e40f2879d0ef61dac03380c3014a058c40a81091c8203a45ed8dfe9a6734c41a783510b6a082c00d804900224b3c1088d331a6a166c01981e50f3a1dac6a88d3b018635e60c580a49aa3166c69a803303ca1e6c3e4879d0ed6378400d8049002239140a08067018602940b181891aa2387a69dc14100cd34ce1a783510b6a082c00e8011259e083c6998d3b08b611e42338eab17b604740c4828c9aa30d54375831a9a670d3c1a885b5041600740088d331a75352e01a8387251201a269dc5990cdd34ce22d94889a630d3c1a885b50416006c0248011259e083c1088e111a66167401d81e50f3a1dac03480c3014a0d3c1a892cf041e00ec2ce81e50f3a1f8c1c38d31031611b470b4d31869e0d44967820f042234cc01d859d0b6a082c0248d711b8a1e740f24b259db211e4762436f8ed20dbc2c8859d1c990dbe3b4836f053926c63af85c68cdf00eca3b463190aa1e7c0f14617869a0d3c300c0f3050117fe1328263170d0fa6026806a876700dc09c943e86df0fa46d2836f1c5a393472985a9076634d40198d4b03c90ece6d28e2d0b52517c1068de11c2218dc35481e32706171a1b7c3e91b4a180432e866f06de39c46f28da51ce252e44d894a30bda52b46e9436f8cde17fc01d836f1aae517c1068e1903ca1aa43cb875f25910dbe01d85a90cba0dbc02694af0c621d743c98387070a0e6423c846707ca0ecc7628eb51d1e133430b45ff8bfe19be1368d508c030fa43008e0900762f6c3378eb08c030dbc6d28d311c0639c401d8bdb1cc6196c23381e50f2a1e743cd87e310ba2c94444867d1a7618043c94d319d7e2f6c2ff8eb5007619be23394768bff00ec2d4836f03ca4a1c3ce87970fc61d7c1c383852592172433785ff0f250fa66d28d311daa0fa402a8e591cea356c76c80351cd90fa675f834f06a2082c2d183e92961352e3cb875f0b9218dc6f04439809a04e403543e9869a0d3c1a8820b0aea0a040798bdb1b4a352c1f48e63087235e26a5ceb51b2610e601d924f08d24e6a1f4c34d069e0d4410585750502008c2d1857306de00ec92787950f3a1e5c1f4875d0fc6)))) (q (q (ReplayFast.packedGroup 6 0x53de38a87230d6914b622d852ca51300d494454f580ae51da944c06925122202a79c153060d53c60598254a9cb094431654e3839a0382a6ec01b00ed0fbe1f7924ca9b3015c1d442718cba03a413849c993920e12917c56d0ad20ab4917801d0501001e0ed8006a3df06a48f74de78066379a6a8c5971aa12a8632f8aa0a783515c9e0544da58a51329fec71d27f909fe2c0827e9c071634701549d8b2652726f2c58f1bc9506e2c5941a8e5f06fc39745e7882e179a9a0c74126814d360e3934ca98b11cc9ea54c1806e07924ffc58b13fd371e1a48dc6a85b13bca16540f897a503a957c265255d4e36056938c89970534265536f838e4dbaa4dc59d293552a63aa926a9ccf04bc7334e518a163942966c31325994dce0de9372a6db06fc9b651c78e92471a3ecc7430fb1526e01d83849aab11ac6aa53e38bda08829eac599070d4f4e26683c8a78f1a749e9483b8b5e16c439641cf839e20ea9bac687054d4a7e11394bca4e70224923c08523950fae2a593d507d5488e011801501be061c052522182aa138290dc1d10aa547fe2bb856f0bbd479e02f83a6a273084c03e512b8b6e0ea280ec05b0369399e0fe82c09cc3105420c8c7c9cbf320c25c8a409c2b326c25c8a4e9c0b0b5c17182049af703a46bd4de7a48e019a464c545016a06d2463c8c71192161a4a3c1bd038e070c4a34dcb8d424b0a683cd0707be0f5489c4d07a2560f5c8934a7da3ce29f48f384af1a0d370631185869b771d0c90d4db58156104430983ea83af075c9f14db1812613541e44daf8e8a1ad26d3c541278d36760de93749b2f0b241638a7c9aab00dc6aa4d918cba09ba6bfc05500ed35ee01b92229adf4a0c71b4af395e62bd26b1c841253e21fa684c2271a1134a63cb81e49a271fbc3ce4439806210e257fcaff1a5200cc2c881e51b9616441d687970ebe47fa678d2211b0d2bfea758aff1cc2170c6bd4affa9d6379c31d83ad0b2252a253cc03d0112490a533c46b0cf5131e074826e875b16a42d58d7f1b960eb46cb8dae875b131c2d485ab1b961a9c39285c30e2e1ad46bf83ad1ac629b42438a66875b131c2d485ab1b961a9c39285c30e2e1ad46bf83ad14ce12045364a678a8229e429f8a7d1b825374a6c43ad898e16a42d58dcb0d4e35fc2ad85630cf621bc3bd83ad01d6361a263ca670b5216ac2d184c7027635bc69494eb1b62083402a922e898f16ac2d48d91075a1c942e187170d6a35fc6788dcb0d4e299c38f85411ac60a2408c8d971b5e121ca688dc10dfe36d42638e5f15fe143c6894d978d4e156c2b18a749b2316a42d58dcb0d4e35fc2ad85630a8615042e1837d24e635bc6b194e914ea36ba6b7c5a90b56372c3538d7f0ab6158c33d88690f5a299c2d1813b1a5253ac6d88e051ade03a4a604d87806e04326bfc5a90b56372c2d485ab0b8611842378477075a37046c88d6294cf16a42d58d97075a299c2308dca94cf16ac2d48d97075a35fc2e18a671ac6156c2b1853f0a8237946d794d11b6a372c6c3886910e2203c3cf81e5000a11042638dc1031653926cbc5c314ce358c2d585a91afe1ab42ad856329d253146e58daf08b629d601d901c94cf16a42d58d7f027a1c942e187170d7a1ab429f854314ea15042a2949b14ce4a0c6da43ad8a8615146dd83ad1ccd361e2ad85631c0534a62a185451a7e0eb46944d7f8a86151470a83ad1b4d35be10692da9adb08f443f4d67809650fa6b1cd631b2d1da62c887689ac715042a28d871ace36746b786491ac616441b985670ebe35b26b3c5eb0bda35fca718d669adb358ca0d8d6c9b0f4a0c6bf4d6f8a86150432d865d1b0e530c6b74cf588c233d2a52c58b294953be2758d128bfb17f42e2549d8dce19d297cc65b0cf5478602592669da7196c233867c9d870f9c53141f38b56012c0f94d91890653126bdc7290e2e14fc2a28d909ac7150c2a285ab0b52358c1d68d7a9cbf14fc2a191e09b6b150c2a285ab0b5236d41d68e5e9b5f150c2a285ab0b5236bc1d68e309d4700fc1068e8d80aa01ea6e5c5430a8a372c1d68e789b83150c2a285ab0b5237041d68e6a9ca314fc2a084f50a023332678ccf10a7e150c67a84b319f933c629f8543097a33c2531c04f0b5a0e62324d49d0c9239445318ed29aab196c97c92288c93527429f85410a8a53bc75192831d1a3b4c1eb8ec329da19246aa80dd085553bea4e85410a8a4a0c74683d11da5364632584288c931924243813b1b21537e0b194dea93b53bc324853f0a865272a77c7170a7e150c39286b523c1527625a949ca9db1c7c38b853f0a8214a4295818d0df953ae2a18545297d1d8e3b187e0a9d31214a6254e78af611625dbcc5f1a0609845db54e5890e14aaa71c5410a8a538604a85f90795537e36f852e94cf14fc2a08a670762537a533c53f0a8a299a324c53f0a8a192475194d30851299619e86fc94c753441ea8e8c8c931ca438b853f080a19245318a6514ae102453d4a65880e103452c4a638a7e15145318a5108262992533ca630962299a377d35d0ddd537e53b84b114f14be697c867ca9bb06940d6854114f213bc27489e314da0cf4a6dc119031d07fe15f82c104ee07fc2c354d989da13ac52e54d7a9861242432c8650a95535640e87dca9a71ca438b864aa9a315042a29282a99f4c5c1b0486590ca190a98bd3170fa5) (ReplayFast.packedGroup 6 0x26406c80df2ca6108c98a883b2c2e590410c85730afe17cc00e805d2a0e50c411c81b50646058428a96212c4a58742568cb5095e2ed2b29c099013e563421483f325861c8c2539431026215c4ae39640aca3072c0df81c513ad593e7339438ac9b129c961564b897612d464844ad948629142568a4cac1717cc11a55eba81a3454b19960b2bd52c0e5818ac6ac934f1c96156478b3e571ab22c5b7074958eeb1d8a80ac2715a4b095643803e006c00881fd23e2018ab20c219043a0b54b01563f84c22dca5dacc5d04c22ed2b1ecc6f15920c4c605563b947609845075639945a09845004b8184c22e02b19ca7b146e0984505558da88e5634aea9633258558de52482cd196158d61668c8cac6719342ec861f0c36187439195b12b66129c895801f0b0e111ca068a492bea32c2ac6c61f288e191430e958d0e46027c04c821903b6507ea1892c3a83e4b0ab18c33b25c509fe733827ea86356c4a1855d5833e5752b17ca3703722b1ab0bc62d1076585ab16cbbd04c23192630d60b18812ee66308bb8ac17582c657562b8e7a1d0465a562995b6589e1308a9eac4b58742569623992e09845cc5621987a31142568c3aac3f31f41308b94ac3b32841308b9aac3712c45cd56198b5e585e2dc8218ac2b2e8c1308cb4ac2309845d14b03ac222c0a41dc72b0e3a1ca438a883b2b8e584e2b5862cac230984551560f8a1e13ec66655cf8aee573ab01c72b0e3a1ca438a9602ac1b17c41e346f5837a1bd268acd1518d209845e0560b84c22e7a630cd0504c23182b04c087010a06d2b03c01100260302b02c05b0751580e96c820aa75f06749d75601834e0afaaffc5f1249957f6ad7848ea81f503c65855959882565461b55fb80460472afac4bd2be957e60d4830aabd712f4af5431d863a4ac244fc61d0c3e1c8c25d84b51146227c4d095db134557deaed8b9aabeb187430f87230976372cad98921192a247caf9c447164157c616f8366abdf12d45dc55ed897630eaaf5c4bb18b157a619892b0ab4314f4a2e541da9b25034a0e95a11945543e310950ea9e70c94475c27b29e522fe45f82cb11d54f960ee81db03be4f92af3c1df058512a63918e67246204cc89595af0951579640087d4abc716dca8355e18b5e1782aefc01f075157760ed8214905315d42bd862c899714f426586c91051576eada8b20abb3067c25255d78292371a3e3c7c706314ea613d93a8abab06bc07055d3888e1292ae8c20b042901fe0d3807eab9f15f431655cd82a60c94ae5c273060d57260ed81df0579299638e871514c920a64148886ab8f16bc2ef55c5806649249fa55c385b253f26e0c6271b81570613d83069faf3f5c22f8fb6ab7f0b8ca1a55bd864a0c1a37ac50b0e7219cc30183150dea4d741ae55bb82a60c9aadbc2d503ee56daadcc043023956de13b82bcab6b111cad9c4a5094204c41d455b186fa0de425055af83be0df43348586a7770b649dd95ad83ee218aad5c2df24d556a616f833106cd569e13b82beab4b00f403d55a383ba076ca7855a1888e1282acfc39307d5567633986f0ab3703040da5573894e55cc2504b6f96d612f45b7539389961e2e9c9938c82df1e2c0b755998a462e62acbca3f080e2902acac4071871564e20383eaab231b141794b59897a2d62ac7c4bd17455636a8394d90431562e3d5884e90ef4ce443b5589820e05ca35bc2e30d6d561e5d6840b175d5616215864cab070074060558184e648c29c3c133058541661979386a037416411e901aa5db4bb42a547a38f4652c2abfc273052555f60ce84e0aaf732d4abcc4bb192d54060ab9501060d2ffe16682c717fd55de0e688c8aaeb0b5414a5573825a115aab8c2d5042d55be1398326aadb09cc19381a7058555ae0929374aad312f44f6525f8e86497c3ec5567988a310425e8a2caacb0b7ca7e5563aa8e0ee2ab0c0f70521557e25e8c44aabb108c988555b80665332aacc0fb03691ea611d82690f521e5c0f155578d5645baaaac5ad0739554e1ea8888aaa3057c0ab8456aa9f03ac21f554d9e9a358c776554b80664fd40269248aa934b241dc5547909647e4a58554582660b024c8c9912961550e16f836c932347e44c84d659aca1e52aa0c01d00ed54fe16f821ca90f521c3cc51f5a3ea0332a58c5ad296154f60cf86529a531ea46944f19837a0c54446419190521f3a0bad11501ba3c620b9c173032205d2a9dc71d0e2a1bf2a9cc125028554de1d480bb04a954d6a8e80610c5644aaa99cd15150254c62598d0aaa5f28fc61b82cd18fd0be617c8290aa5b310c5f182c7149554ae0ab91eaaa53479488a86372225549e02e8208aa4b14540eb5523808201daa8ac4b519413406a8a8a811a0212e468a552189663282a8fc15f061554760308206aa130174a84551b9496546665a84bd195d545e25e8956a9ff02dca7f47b18e7a070c3d85515aa2a29ec25b8a6aaa2b12f425d8cfaaa2712f465a540da81e5032a88c44509113f8631b916c9f9f3f847e7550f8c5610a27f0c63b0c723f827e7cfcf0c6e3f32a86c7150e461af2a85c687024a21223f7c3d511011e8e3d187ef245554261598208aa0f0fcc03083a8a9bb004ca6e47b1a8521ec41ae46b78e2a1c8c2ed86b6aa0b1d741cd55038192352aa80c0f7036953fe0448254a9fb074c93554fb809a4a22a7cc0f908b1)) (q (ReplayFast.packedGroup 6 0x1e3e48389970e4628342ec86450f1e227cae488b117122c8244fca0d0c3617644cb85af095222ba3c7c4a9129e28343c785d90952227a458c7150e4654f4ad348af8e3a22c447588ae916300848ee8077042922be4848d832ba11e3e30f861b0bb2265c2d784a90e3a1c8c4cc8959116226044da88af0686070c59088eb0a7a02b4b188963139e0c544c689890f1e1e0c0b8850f1365262608f81252b4e26224c6c14b029226324cac26313292616027955480ef00f403b49078952272c483861f0bb216bc3918b91281e4b0cafa95b12b6623a4af949078952241c4e5494b978a252c16682cb13092f164cc8959058e2622483c5d9095226acafa8b9087d71cd41f548e9920e097c4744b8d92120ea25c4c8e704be24024e6c71d0e2a0cec37e49c58742018a4cbc5af0e2a1c8c4cb80a30136073c4e285d90c8a186c99a89cd172257d496189272b624ca24e6c71d06f223ae19c88eb0471271638a8997039e18b438a8997039e271a4c1c98304c22732475c1dd1d3e23ac2c34997932e2e243228559138a2e345008bbf84be28b25c6c9c5132e2e2432285590c3e17642d78723171a12ec25a8bbf04be240447f8c3b2bb630f25dfc61f0e46239c47295f717312eee11e8d62971b15645d1825f18892716254894f17121764254889f0e2a265c5c486450aa2139c32981b70ab2187c2ec84a90e3a26644578963130222c44da8b21058a0b54b188989139e049418a888d0faa1e246e38d9d029626364c6941d13892e2616f8a0d8c5a271e2548956932b2e143018b9292af263c4ab89a892fb271c4ca897c92ff28344bf49c7938e098c12f8c62932f265c16f8b90941b2e341328a0c938f2e241328bba92ff25fc4e34995932a09844df4b918b5e12a44e585d9129e187c39192c32b6256cc5c88a3704be282a5c8d40d118257ca51dc9591476097c50749cb9292272c316d6110c592e36633825f177d272e4e59517138d272e4c7895784c225da4a4c94912ae31b412f8bc492af47245c84949ac72272a14ec957053a25341308948941b098c5c649579472255c12f8a0c9a2b253c52582631401265e2d78723258656c468a85d90c3e56ccafa940f088e249c590497f92fe09844cb5639a392266268ad51905be3452a07d40d281e12ec64a561184ca098c5c155ef89662ef2acbc4bd2bdd559604480a4aa0303d4244548d802e00940524bb5973e097c4d34a1f84ee19aa484c011291918b65d0825f188512a6050862d288e12a23ebd59714910936056824c89532ed431687d70c3e186c30e80dd095222ee2ec864c89530b5425492c28faf18b43eb82c5176a1c54a7e8909149a210c45d830d06760c8c50989d30292287c51b82c91431287e30f873b2ca2565ca0a927a93a7275c16489d29427287c1648a129177026406d80d72a01210e45f82c911751f5e38a9565176a18b44848a4d0c3e1c744618a49118227645168a3f0e765944acb85050a96210c3eb835d061a0c3c510952b2c21507619193a892132ed4316890901ba19342ec95f492132ed4a0e862c91eb242416388f4a83b187c30e872301ba19342ec8929124e32c4a0e8b20a65347cc9945611860e58441844b87864609cc5c3561183be08b413c91eaaab31cac39480f72ab154ae0ad952aabd71d041ae55cf8122582aa98d51b1a2b345463084bd2c713456b1d95192c763454b08955e8c5b1c54ab2862ca9df53bca985561897a247a316cbb501ba573c04c80710e2a558431681a72c66598c98895eaacc71c8c15f9603042d58ce0ef80fb23d557ae5da862d034e026406d80d701ba573ca8080a10e561ca43918289064657ac07c962d894a4b0aaf5c16123d615c4a3195eb091e1344249462d976a037438a9311176a01cc04c80dd2b9e558439580d70e52036c0da96332a020284038871d0e4658b489588292c265834a31862d23d603e427296628c5b15e42bf862cacc70cec144852f092655ceab992c2ac6751ec10b91f12b1958b631186270e562ed406b872901b606d404c80dd2b9e540403980710e4658b41fb9265258647cca0b8927118212ec489562d87fa0eac24d91f30ae2518c144848f2bd5540611c950103ba47aaab0d5611075587e39e835cab9f0de4ae755618c46189c5da80d701ba036c04c80710e561ca439195c7042647fc2b891eb01f2483cab08da724ca0ff425283aaaa031cac38e872904725404b055533958e30241898c6aaa634f7468c54efa7ba33749ee94ee9a0b03d408e42a3824a0a8a55ac31115692ec6b0f8c3694f709845d84a73aa6634145398a7a9a0b12f425a8d04977358b4a988bb92c6629ce2588a72aa6358b468a95312c7558b6b168bb92c6612c451a826114112ee625e84b5177158b668a963b096658b2b30d1450c6e450ab2fc2611785595eb2b84e4acbb180c9634f499e9218ec31b8f3c9e933cec31c8f48ab9f0decae7965b816a0ff2b2ccac30c062b32b2bc4e3089614cab2ac0b100c5594e38e8237060e582ab12c5a928355886026926697ff286c1648a3897b32ffc5ec5249806649240f054fb87aa53eaac6c05d2c052ed638a8bb526225754ac687232aca4b0cad884a7094a3184a0684492c42571c41d857107424d3ab10d64100c20862b0bcc43196a0b3452555078e3a08e4a19960a976b563439587290e2a1c8cab280a1013e) (q (ReplayFast.packedGroup 6 0x58ee00a801d00f54ba6974962eac7316bc2cf85e0ac5f325464c84b1192158662688160a83b507423984751ef558465a68b4b08262d02b00c52517f957de04882fd01f6058292dc017003e01ea803c66f21253f6692d900708ea117c7ec55f583c6519433f55f3834e1382aedc4f90a0a33daae8c09309b20582ae7cb0f150e0c3c58855bd82b622f2acfd59f1ef611e47b5559f88fa11ec84d4859900a21642ae4c13982630442048c1a95a32b4456d8409159d56362dc8204a7a32ccc5a782cd13dd27b69e88b3893cf27dc4f6826113cd19063208bd0a9cb16e4a72558789262ff25e2cbc518f919064338640a6af4d5c3ad5561962e2cdc1308b5c91bf558417348b5916a237c25988e0ab0b3e1c7cb84671f1d55e614a8ba70519559614a9561855a0a4aaaccf031ac63b72aaac59b219147162c891c4aa2f3cbc1e683db1e65446e2c885970b3a45f287dc5b9040d3d0e2cd859d21353c96792847f08d2446a792d10308d643ea773cf251dc63b9c2338eee9e4b3c9423f84691e853c96796846b1e49541e32e867ca83b426c23b8f6aa81f010c2418d04a7f7196c33e53f3a1420f9c85653d196d2098458c53a78e464bf29cac0ff05254cc65898b3304c22d32995cb41169a10245a15329993e12bc5244c17861e305a617cc2f18f54c96486891f0826248a991c73f10c94c5e31192652cb54bf6a0f92e7924e5584460527b880e322a8facb4f169612f44f751dd8a42155a8e7cb4f168a12dc5a551c98b2e499a4e7c1df139d445e026804b1fdd265e3348996a22700dc77150e98b2e0792808c04d0096404280bcc75147e12ec63f4bbd977a32d26d5c63518f9318e1e883db21212aee55d8c629b2f310c61b8ca388263102633c741262e4c92632c4ef1981286e50d8cb4982f052475f49e38296052460b49d393a6278a631d6512c5d274e16689d294370b241668a1a98b74fcc65a44ad895a592c64c84af1945315639185b72b665912617d1cf195d28c656c8d9d183128666cb8a31059a286247ac1c3037a2762421c84311e930065e782c7144d2ff6a06940f14912f463a08360978f1674a5b4bc5881a31ca45fc2c9059a285a421c843059a22fa5ded579149519063a0864097670834a784baf925212f44904baba81a31ea5d3c0f302392e4e0dc93a691730b3416488b8972316ac9c2463f8e8218fc5c7c86726452e26682866a96ff1c2417b41ff85aa57240ff4b77897a276255dd651038606f44ef4ab195620c4418a8aba956330bc1878b06954b089c0a98329061105be362814902dd2a76113832b04711bce38e81572ab20c2a0b7c16f0de5278e55882c713c528ee113832304711f169b687c526c928d69f3852e9463365c5fe4a2994520b1c5e84a0d82b2595a47ac8f5119d28265048311062a2afa504cb0d061e30d24c0c9810529281e1638c0092c71cac39485f3046a573c04681b4913f258c132889e940b146c37d48eb839223aa4ccc519261d23ae282927a83eb013c0fa478f8a1a4caa254c7bd272903363c784a9133203340e888ea938f14649984993a1ce43c41ea90e891d7026c05188eb0042264a066c4a9019a187c3c79584937300f405248b78a1e30da0e7d057047a405a066c8b7080a033425487151332073c99a897e933312a43c78909132701dcb2049078c7618e48e248b7920e22dc38a81cf0c59241e45b84a90e2a073c4ab48eb94760b5419c872b0e5208e40ee960b02a6541c01692c1043258644da48b7819a12a438a88b711d61c544c6833b12fe0a744c98999097617fe2ff890718b5266619d89930e2a263414e84bb11d1264e38e87150a421bfa4aec1c303722572475c715095222dc3c788eb1325258e44f825f178d23ae38a898d11d60a72483c25f176523ae0e08715131a1c74484964100ca00f40528089010e22f4475889f12c61cc44838c0b189a58f45c781490a1e02a49734993938e1c544c648e991d2264a4bdd1130d4e445a474c9b904c225ea45ec323061122de4c68948819b1c544c68a0d0c3e26640668415081e2e9c12f8c48819b2664506861f11d21c7438a80cd0146026c25e84b1096e22dc19f87010a4e281c12f8a32916f07243078723116e097c05488bd147a28bc5188a350a062a7245bc1c90c1e1c8c45b8a1114062814504850301562a76a18839307d5033647484bd133228343c784a90392187c39d89092c8201940668773107a2734a0a854a819b072406684bd015602a4502499991d212a44cc499b82a656f24c1c9831335283638a898d141928eea3d87232c9e087410b80552c05283625488e9097a0a724e7d559005926d639587292b1a4bf410548e989521c544c68a3b0e2a26344da84a9129223a44e689cf0e6a187c9e881c50c1e1c8c50680a301362a742598b7704be31546278aa518c92dde39a860f0e462ebc5d68bbd154b140cacf9430941b1c544c684a9129227344e787350c3e4f440e285470f1e24249ee964100ca283454ed3fb04be561a506d1f50a95273e5e4825f18e126d625489aa933312f44a7499781fe115a4cacdb313391e3e38a878f131b0cb4af84989aaca08e24c0c3231b55258e56482631539241e1318995170a4f6c5bb48eb8382099412f82cd178e2a945d58b7f062a143c458cd9d273e587a457c71d0e460c8c1399601060d227e63782631725) (ReplayFast.packedGroup 6 0x3876061856b0b12022c3528e431c3a029401781e49bc715ac3f3880f101638d43528d9b1c8521661db83831caa391c1ee86e71bc614f429b863910b2106a440c3d9110135ae1ed8880883b14ec29b84730d4e10741c348e3879a220629d853708e61a9c1c0841da9aa12fa1dbc383076e4d5c2c4841d006a220494292a7227110766ac803b254d0ede1c183b707b615b42c4853d0a761074024805708e60e043ed87e10eba1f9c407882f072e202c3ef83951cca397473488e31ad54a2e241928a883b10749ec8d6a91c7120c47143958a7214dc1ca4d6b876e0f6cb56863929361f943cf88411ad50ede2c4803b250a44e4a4d87db0fca1f9c3cf875d1d6e4b741db88411b290ede2b8856f0a7a14e401f80f5005a02041db808b1d214b7629e853b0092015c96e513987b244e2942c46725094b761cb8e72883b11cc20e5139879a44e220ec0c30b1210741ec83db079a00ec89c9285870e4b743ef51398ad6398e7638e910d4a3ada3efc5390a76196c21d441d8a7a14dc20e87df0701232606d88c89c3b062c0c68d771cc638826cdc65b0a7214ec6cd4e0f811600b26cdc46108751446044802c898718e46f143958dce14421c1c383072a5b0c72d4395a6025b146cd83951aba383c75d921709860e0a707c53b0a6e04ec23184c12daa3726407881a898715ac76d83dd07a23b343528e96872b518c0208ed7070614dc2b58edb07ba0f4431a8ecd1d2e022c93293ad0a3a14540529641195d0e0e1c184c31dad0e0e1c18e5b072a21146ae485390421fb2261d6c51b3614f429b8edb0c6a162c20d880d0f3e53021cac53d0a6e130c1ca8e1d2d8a366c09c880d0eda37f4064806c898f02140459214872b131c1ca480b8a7a14e42f583b4901304ec2604395872a5b4476b44c7872a3b5c2638d5d293e20321cad6c51b36131c6ae80310a7a14dc1ca820f1bfa3724064804b083a01a43b6880c872b131c6ae853d0a6e0e543f5880709875b0420e43958706396c2cf84c71aba5b146cd853d0a7614dc1ca862f0836202441084c32d4e178c6e485b3245639da261c53b0a6e1a8409d84c2872b0e542f085b31ced131e1c18e5b0082131c8fe8ed6898f44e4401875d1016214c3d696c51b3636a473b8edb0c6a162c2e485630b56372410691ed250a0a5c2638e0e9b5314f429d8da8a27314f429b841d01865b4489c8ed68fbb20842604383ad8a366c29e853b0a6e11d41c187db0fc21f743ae8821100a130420e813b01863574b638076872b14f429d8395072e48ac2d1804d1b9217841088d5cadaf116c1c656d58a7214ec075843cada71f9c41656d18a7a14dc20d863b1bf95b3e07a802cad931d4c2a856c5ad8a396c76d96c9008e14f429b840523f6167c76b86352d9b31f4639969318f55b2e0268396ad935b24b6294851cb55b2676683dd1db55b1e29e853b0092015c1cb8e76ad8b1674a5b96c387b63b6ab56c53d0a6e5ab2b60c0c91bf95afe32f826ead7b1d2c1b3524b80660294061924aad771cfc2a5525f8dd2164c3024db38396497a4cac9951b6631ec2078c72ad730d3c349872c8d031a0439182a903d6096a9cdc09527355ade24d88c8ad670184b5956b58bae17442c351cda39a082ab59c5bf07515ac634c84a6ad5f15cc2b585e290e71b0c1d8814b10e6209ca2753c382924d949e1944ea8d3166ca3453df82924f7c9b252478c1a491c1e346618cca198439656ada9361f7c20d56aba8ee16ccb02806123d134a66948266ad5316d410447df900e1f7ab53c20f25d55a96089811725e95a8e3a69244ad431a3c3468586ad3f0b8c10e569d8a421542b4dc6910d695a660d78400ad2f09945e8569588425a4e30f87530ca12c6e3a894fc8df71d1437d4025804a0f22588c49b00be0eaa037c691094d01b6037800100d925ce2cf839092cb259458d897304be2cea474d0c308da426a2ffc5ff11d1255e2dd872c8c5b18b44ab4969a0ea41e4373907a92cb25a4132826112c925a6588826312d15916441825b0c565912b48c74f0aa95a3ea2b802d25ea015412d568d83b60972068d32101a1577e2bc95dead1715d4b02559fab3e4254861847f1ee95a2603c805100ae10029a4c41126915a1e1d5805b24295a1602b8078ad0742ec84b84691eed5a062fa83c2acff149c381567d8e3a1c44325567b8e221c6c35a5679a3ae420ab3bc33b0e0559d62eb85d124f104462e985d924f1042e3a78652800b0444002810a801f012c00781e0a8f317aca3c48658e7e06fc4324a87950e2a5c1308a8aace70c445445671865a4ac2b37cb2b151a0c3c599566d95162cfc1898b28aa670c445854ab1956254cab35c73f0e6a31bab34c47f0cdd58be6598c41062a2b626e9c0311ba535562cd8d549cc7164c73145e784c6179aadec22d2b7953962f994e4a81f062ca0751dd8e9247724aec1c112b9574e34a95d2ab6f1b2cb1855a98e9656a2ad3c6972b4d55ae34b95b6aa8b0b2cab553a98db64ea29a9c61926a5531601a94c4a9e71b54a79551d8d3a5512a51c5bf2a390fbe2f883ee902f03ac40b52e98a8a528a090c125024101ee01e807b00ae014cb264a7dac5e4ba453e55358b7254d2b33c3f3225559966578ca909de2b6ab31c2611629592eb258cd8acaf0f4487b455783aa155ab25ccd3097a2962863c6ab0d5a431ab20c0dd0c99))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc29d891b082e328248dc53b138626fc4b086030a1e3b1a403c53b19211c3635081b307820e0c29d84050e2a154498885170a2a32fc66f861f136e1c1e35086731ad6105c686441f88b60e44023846f083e133423b84611b0917160ac802c883b11cc23784611c8e133472141b38a7a14dc0d98c88877f113434a95b283670f041db83830a6a14dc20283bf06fa3874222844d123e32546e083f709320e7c3698587077a48540d980b50e5a269c20e8caf082e31ea20ec5350a6e224c3a68cb30ce632c21fbcdc107f610041de81af2d62161a1dfc53b0a6e327c1e084050b8a0efc391871d07ee511425243bf880a17141cf837907820edc29b83bf123e1b4a1dfc3c1080a1c1c0d79215077e04b42e283a106f2106c1db83830e1a3acc20e87df240e1f8490b841b070614dc727891f0b320e1c017802c8e1b10142e28707093e14d40d8872d078206bc90a83bf025a0e841cf8379244a0edc1c185370e1a00b45248be118f6485c40385df195e4a743598751194632cc1638ad6900f1d343a38cb1196619cc64a811b091d1c3629b891e8e0f10142e2839f06f20f041db8537094a1c6c34a8707242a0ef448f85868e0f06a41fc84e48b8b128c25081af0e4610021e0cca7193a535448d841b076e0e0c20283c108b6522c38385c5073e10742ef93990ea607446f1470782161a44aec43c1a9aa10142ac891b07061c3429e8539032a1c1ca4d84a5033e154c085865309ce1d4c40385230782314c5788a6119da33bc6758cbb059a0c54301935fa6be0d721e0d49b080a246c252819f0ca61d4c38a810b035e56c4250841b076e0e0c1cf92150bbe3acc3ef92070fc23b44932857f078247cc017921708364a9c72748078a72201aa4dc4050e264c4439185390c9e526aafdd39f06b900960128586a9ab101448d949f0e92194c0cf8c9d094a1a44b4d4c9d8a7214ec64e549f8e925a72a45c53d0a72522c0cf81a1094e01bc391840119c233b425d8a60a917042c32987130e2a1d242539699293d2b5e3018e1a9237329ca45841b076e14f429c853b080a246c38a874f0ea61d2464e8c87195232b463c84010c060e7c2ef8ed09237246c653948b080a156429c855126224cd4b4e84e7293614f429c81990e0e321c61f8cad15ae269430f8315242a3afc9cd825f26122e7248dcca7070614e420294d5266a246c6f1c5310aa1246e29c84050706329ca4595fb2936535432981a306fa14f429a853b193a321c48d969b0d22378c30f96750e595a6e29c8c93195612ec523549b9952526c63c55fb8a6a4c440ea87150e321d3c3a4855301f2527c298845308ae0ffc200857b09362cf40da54d58e9e1d24403548b880a068432987532915527e29e85390b8a3382a45c53d0a72522c6438c79016a526e20b89a4a91714e46544ca78a7214dc653535188e6393a20ec45b083933ce0af935099bf14f429d8cde936f26dc20b8cf2997f33246658673197d171629e85390b89517e1e88e549afb0f6423383cd08fe3a0c6be940f1cfd1b5e6468673191d1b4e36986d70b0d4b8630f9214a5bb166c23286eb27f54a1605a84009cc7011c1c84cdf99be339c3398ce89c3b14ec29b8c9e9ad7270c33989c09103024c1e44807992632b43398caa802f005c014811c900b004cafd48038b621a542c345c599da19cc677441d9d660e2c2338e4e88370e0c20e8d6b0c6a14f429d8537100622042e2880507ba1a9c237841b100e12fa440c53b0a6e390c3538461110212fa2e2c8030b89384e022808b014917161db83830b8a238e23b846125c236122e2c3830d4e107431a858d10b2208440e885110d617142b1867a900b3ab423088e29007107431a88050b8610144014805883a18d440283831ad60f7470e8e351c8e1334352857b2516384c6bb4e1d876e485a6b5c58d1ad536562378e46999f0e3c246481f8e9e1542403c807103d238e89c8eac910337243ef441f88ee362220ec41d076e107ca318d58883f0e0c29d8537083e3b1c23786a7097e2096a4f8824883f10741db83830a7614dc9708d950d4e11dc25f881b101e107c1c5441d9c3a0e0c20e84670fbe204440e8cce883b163420e88e31d2110762c68881075e3adc2c68ec71cc613342bd928b1b2a00e420e51398fbe204440e88589c4b14f429c80830bde0eea70ec3831c2635dc70e879d1046216423784611c8e503c7214e1d870616340f14e138b1a11dc01b8859291620926fcce01050a384a6fac80b2da60e52402c53d0a6e0f44405841b100a1fca6f1c74d2d35366e3a7969a876f0e0c2c483b71b3618d46f14d9b8b1237e431d86a7199e173c410885099a7007408e4ccf90b211bc23084771d8e3adca078d9490b314ec29b945e900714f429b96cc883f116c24087df1d6d0ede1db859f1da215ac1c1841f10063b4429c8537080a37d43268639199e334c406c5192435200e0b183dd07a23b0474586a5031606347598d8f1c4a130e3748d54883f0edc022859f1da20e0c29e8537080a37d4326863909860294061841f101a1e7c4208d8f10060f74a428ec0900737d431c8c7c8987022c74583d118f90ede2b583830a7a14dc1db8859100639541e88e350d4a390c6cd88191022203c3cf880510d23874261841e9bc7078c3cb875f0d4e173a401c859076e0e0c29e85371caa378c40184c30835) (ReplayFast.packedGroup 6 0x4ece11e85ed2422002411053a587b60f448b0539f899a14ba9ccc4cd091d4e3e506852e9d9f15ec767538784ea48c2197c32f259502be05a80af078d4d7624a843ea6a3026c4024d878c42033269ac089047105960b280e7021d28ce69a8a32826f04dc0728d86902f118c40b53498166096a99ac0b50c3e109490a53078d221292264c14b09914ace210921ca4171d3caae52078e8e4bea8bac69d270d3f5e26689969d9f08ac93e4ec98b52529a269c5f509a60f22757c5d72d411fb69cd930907891f763ee87ec811f023c1f883c49d5715d42b685de9023134cb4045fd84124b3c02c91ca8acf125c2d483710d4e118432d881100160e6c3f6875d0fd2217442585670bfa19d274ecd1d07da47ec008801329320ea2742c65b28d1204632d85a90b26125c353843f1022203c3af8869284139ae1f683a888833aac2204e59899a115a729c1f704b539260de8e45ad2e1f543ba8265038e4e72432c41310c912a62878e3b0f0212a411c4e41858e09843204e3b82920c4c0b844c9837e13bcb5d93a5099125d64ba8265167d38ce2a1938e9c3f15d42b685e29c3b198c1404e1182920c4c3974e0f835e128a6ffc49327a6123a540c65b01d651f20c9cbd91501035601f96ce819f033c0c980d49bc711c42378f7a9bc3069c1834dcf8e6e052c27d8ebe9b2302ac9a44d8b8d2e09dc1614d7d87aa482a6b5c75105ca0cb41b34d658e120bd269ac32d1a6a29b46a7c7511a970b841b34d35865a1a849588bfc9a1f1d541b34d0d8daa5702475c41511d5342e19a96bc99eb074c57d4cef8eaa53f2676c58f1a9533ae34986bc99d33c94ac24ce78b22078a66fc5d50bb6161a665c71b060d2d5e59a966316ad32fe2bc85710bbd32f62b483aa997715cca174ca783ba5a3264fc3510ea618843964c9d8d260afa602c59f260d2dee590864a95ff10849d940ed81da090c11c82891ca6165c07686171bfe373c2f68de115fe0424708829903c61e543d287ad1cb208840068d9083db0fb4a7a40ed9ca60d441a694ab1c6617ac1b982370c2e387c1218dff0b2e078c3ca879f0f5a07b45bd83d707a2391471d818b14f234d4019940f1c82197c0764b7b9bc2394c2cb81e30f32216c1a6834b1aa2182c13086df0dda39140c59659062630120f6c2371c3e394c2cb81e30f32216c1a8834d295638cc2f581ed16f6182a0f6cde1021208dc70f8e530b2e078c3cc87ab0486010c70c856b0ae602241a8834d295638cc0f5834b07ae0f447228e3b0316573c53c80a5042a086406182690c5e0b8c2ef40ed81da07b4b5f4c538b56172257fc109047a373a56bd64100ed270e7eb847508c645d24e0c1c3038e2552226cae3198a141c66140038a7e151456b8c53138619240018e6b29d6353c57f85910a7e15144e091e10832104422640039386192456b94d11d0a14fc2a28ec90006314e2148e9c8007000c9c14af18a86151429a49c1938239241d685c9109621543ae879f03ca4fd400080371a9e362ca7594e91cd63abc24b839a95af534c4e1c9c1260239224e0c59d296e15042a292831d0a0f5476449bf8b3a00ec1e694b4936f0f9c24b8c8492c3125ca3a492f8b3638b49fd492d88265aea48dc0eb08d6110632d844091c759c4215415982b20402454cd6503c9229e3aa864a90af528c05f96b2900f05540e88519031d1bc6054878c8daf1a4425045c586a218a439645358b660e92226c417197905760ae85c4883f00f4707441d97be0b2461d441ba462265c91243f783a60d921e0c1d50aa50ede378935d2c3d0e7e16992b2871f057c36d8306870716cc33b41b390ae48e20ccc627073e10020cac40507060edc1e081b3032a0e3c2a886530a2a067c0d0841b07ee107c1c5921507fa1c8c313862306f212940cc844d121a161a1fbc41b036610141c78653034606840cf83c10aa214549888195076e14d436b841d125e24b41fb46d79152229c1fbc3f70dae1c8c6e0844d09491b5e369872d242a1a541de8586883b106c0d98405071e0f042a88515082e487464b441b83660f04202838f0aa2145429e8c83036610141c783c10aa214541db853d071631cc0ccc383076e0f040d98405071e15440cc84cd11c610721c7c405078206cc0ca871308360e3c3a4874f070614f436b8c82883714549f3819f0aa50e3e0ca81b307820edc20d838f07161454383c4450919106e0ca81b30782106c28a9510883710141db83c1032a1c4cad883f703661d4c3a785df08350fde2ba8579073e0fda20dc3b703661d4c1e08749080a0e0c20d81950e2a1d3c3838ed10e1b326c7678c748e0f116c20f83fb073e0e2c2ef9350832b06cc1e083830a7a14ec2028707032a1c543a787530e92339c6878d0b1992105c30189c103aa0ffc2a984cd0a2a33d475b41958a7a14ec64281b3078210142a885150a7632440d984050ca606841e085510a2a4cd49888559076e0e0c29d870d0716107490092150c3e25f40ca81999afa517c71a41958332065429d8c4b15ca294c18a9373273e1e3a386c1b3080a0f042a885170a763292383c1b307820edc1c1853d0a76101438688070ce61c1c2a886530a2e0684674841f24291c1e1c188070ce61c340d983c1076e14f429d87530e9233a4665870707fe107e20f841c900f06cc1e0853b080a201c28a949f0aa2486c2a9875303aa)) (q (ReplayFast.packedGroup 6 0x20dc6d987bd0eca0a6c17a42a1868e077c0ed81dd219a40ec150900285df0bbc47281db03ba515c12a87150342233ca0388d8919f239417788cf11fd1e862e587a12591233ea2b81dd03b609540d0940285df22ac29b88e513ea076c0ee88cf11e223e46c8945704aa1c8c30780a727ca0bbc47748f991ca233c478826503be077483082eb205123c653a8922919f239445588cf03be076c0ee9457252e095438e95f911f923564fa81db03ba4a5c49a48cf93ea077c13288e12632364447c88cf126213bc27688d52b7624da470c1dd061a08e2455c94511ca27d449988e114ea250c309853d03be076c0ee95a328ae0954455840d0e461c5438e80a7035206849f2830b11e223ec17795ab12050bbe1a381df03b607741328741038e41848148ff305430bb414fc2ef053e0a844244a7583b6077494b440d928a23944fa8a75081a22aa53ac94511ca27d420c8411126522963098640881b103445249f5817e18ac653494591ca568ca2b81db2796077494b825503421c544fa494183ba08e2153cd65054d24fe191828c919f057c467493d83aa471a49cc62b2c1924862ce91e0923b16d410892da92330b7c1974915816a520a488c18b121f022c9a549019966583c56c48f79bc63dd203cc04100f123b600c86d50db25ad246ec47308c245c246bc46f08da11748bb48d389ea14342808d10919f077c0ee86db0615232e5ae948b12dd0d664a38358918f1d04a6748af8cb629d23b7c8af2689092e069876f04951ee63dc8796918b196c23394689187170c35d48a38d260b023dac6d106564b8a2c0c9cd0c9d15f6162836c89970d1439c84ca8aef341c89e912f07a64532265c613099515be4e69348896f273432544378c3e192a1becd870c950dee407886927f50de60598e5286ef087c1369590864b0c8c139828a805707dcab84027864a4f22010c2cd1e3100661bb837d0042009c00c84891189006601380192d3612da013c37906fa0064251819f004256c438985552d360ddc4658945097612244674019804216042b7857d0aee5ba401388c7127e00649b396cd128212ec49c401980420ddc1be8489004e235c2be85770ade1604463802100560ddc00c837d127204740838fd31f6611747d8402780425b0cb75402180422464b738921086e511cb6880211232009c00c8d79014a058c9e6891d121e234c1bd89108bcf148c05244378042179c48c437b86f60df421b83b1114611d47e140218042058c48a88c286d30f348374021918624f4ad88713004e006405292a912020de41be84a3033e347cb4d8369035e047c39188ed0ca6511c06e96e500424d0c34087b50f12139c4698d9d11ed0086b4d91ff06f20df468f80210aee082c46e493d86f20df4251819f2b621c8c389969b1a3e008401385770032029411b931f041624f43299447108647fc46ec21911b924f6ad8871b06f60df41bc84a3034e139419d852e92772f1c835492b891e14c2461d69b175e230a494cdc9087d12de25c84b6924b10a421988e7816a100a321c74104c2190a451c37706f20dec1be91528bcf457c494874f2dd6116c2908515121e2474495892511a6180c8cf83b112225aecaae88e70bce228a467c93d127512de25b88ce922b5b94469c8d312295bb6081828aadd75bac461519f86f20dec1be919eadd712bc48a519fa33e125c8c3515f896a230a462c93d1189454e8af849722a55ba648c96e78966230a469c52311a54aae1d892aa91db0de41be8d1f11d90da61628368adcb230cb4d84bb12515b8e34986b8a7ef4fdc96656e1835a1cb2921c693057906ce43f83d50f4a06ca421c18d24850da61b48842a87b165c2f5943d03d135e601380191af134c601985971a620792b6fc9cd263d5b763a88366adb709cc15e82bb0e3637823f7c5950fdd5b6638d87110d71343e1968d0e83eb16b40fa56d38e361bf2b68c37906f6187c21083faad9f0ad410456cd86ee0df408c848aad8f46c48b496c587aa465a59ac75116695b0e1bb837d09115b063aa898cad7f087c3e253cd8a324f32b5ec31328a55aee315837906f602fc20156ad8d264ed2b4ec1a7033e063ab4dc6912b614f360aa93cc927b12f4259969b127a1a4449c569b896656c449c4705817e1c12937c2db0d260afc0cf926ead3315a42ba85d116f55a3619682d31a1d5a068f693ca85f30be414a52b5a7ee3c6226dc4db02c20cfc95a566385ae5602895d3cb2256096a51aca350a6559863308456acb32ccc12f8b12962b2c544b6563d8ea64c3aaeccb4d04c62c4aae7c27305855706212864cab37015cad25593ace247d2ac2c40d16854b1e18894529a97141c0df92c6821707540854b35865a352a056c0ad0c32564a58acb3504be2c52a99d6092b3530ce3a286bc957b58f4a998abd062a30caa99c30f2a6554460c5921aa9ab4f2cb0694d492fb044c4a4c33905250a764be8949096a0a72a75c1a10e2a472aa74c3d5221153563068256a96f11d433754b58892527e09693069fc3527c31d8fe0a93f45ac31c917c8bff252414e84bb0bfd44c68988f9908e63ea2898c47508ee44c2a4dd3cb0c19522e1328b3695332a5454c84bd13a1475e8eb9660a8fb1124247545f96b227c2906c12d09491d2e3a5920ca88b3ee42378fb2a85f11d42398fe4a8431d7c629451183ba015c1bc803d0a21) (q (ReplayFast.packedGroup 6 0x331632d94a4998714fc2a192c29983117c33749598066012c0354953841e523a258c95512a612c44ac4c65806624ba5bdc4970e525244a364ae38b6a178255accb3035a293a1e5d4e707952a4e2768a928e53125c915471f8b36541a1e7c1e30f361e6442e885b0cfa159495043c3956a2b7a0d6c4b3194906960d2833b06721ca20d2c3c309ce06940d683cf29b61ca21e7c71f0e2e1bfa1e1c3cf15c60f0a573d3010d69233e5ad84ed16a50f0e1e1853f0a82233c6668cd709e6330a571c4e70e3e1c5c19e86fe919f233c27f84e919a1233e66284ed19811ca61e1853f0a8213c466b8ccd09f62ba2278c4f115de13b457344f189de141c66843cf8786150427883cf0a0231921e7cae709d22b8a1e1d4d1078614fc2a28429079d0f0e39487170c9638dc2a28541119e0f0c9808b7b1d2538de1eb83d329a64c0472b48cf8e2e53444678b7b1d260f4c72b4b7b87be0f5c71b43cf879e0f741eb8e7c879f3a4c1e78ea6919f15ac2bf857b26022dea278c53f0a82233c57a8ae909e22bf2467c53f0a8239444678cc2a69f140c6dd531791762c8432752f58e8e193a976c5170aad4b6e39187150d712ad655a8ac0a5af52e44ea831113ad4b1e2818db28b031d1c2c04b1984be2c62644d4a3278d22266448c8509662902260c497027603ac260881b0eba203ca4947638b3211e41ef86e70ec62222962c281050652f2955c4150a064c6294ec6910d71064627d8190a52706ec2878e3a9a23111425148b3916652323c5c78b1a21407602f901ca4ff057c36d83232b9538f689d83d72295370e05e802c9af3028c04d8e7a80ff11149f3851b00fd06460a592d703223c6248ac3db178d23362cd8e03106f51940f1410d8002002c08640638af216d42d98063005913762eb88ed0da60582213c17701e2021c08185d90ba620dc9d786470c8a23341078d7900864ebc2138405033a24540bb80f1010e06a40d38145020650ec1448941047249fc55d802d043e18346e1822f00c6347cb188161074a126426e84e71c7a4a4c6234e3d956238f2949c73524da2b026bcc1a9119a083c16280430206021c0788177106e4ebc3228647084e10140ce89150bba174c2ec81a7028a0d4c6bc8abb0512250411c927f005a18346e1822f00c6347cb1881610932137427392930e6e4a746d9926d15694a761a98ab1111a1f543c48a30a52732cc3a1926d15bd35e61d28d792caa00b293fc087035606a40d38941047200b42c38dc300c638cc1d2527d87aa2f1a6e1c6d306020582466c0430206021c0788177106e4ebc3228647084e067448a85dd0bb2577401682152d6607f446648f38d9e1bf2466c0f102ee56e40218087035a06ac0d392c3283e128c4018445119a0c8c0b048cd84720a341178e1c849b186412648378bba069c0a280650426394c108917119de0aec47f88d1106e250418681bd02d61e143c1877f0f9e587c47995391199215624192d48edb161c44985de8b9f14542aa819f27cd173631d80c900da1db442a855b8b9e156c2e649578062370a2dbc5b712ad006600c9698a4f300649e74eaf80323aba767c0191d9d035600c80d499bf006466f441f8032107a012c01900491b4e00c86d2900700644014b7b80322dea0aec01902b9496600c968e82470064091415180320542088c0190221485600c9674a3ff0064b5051f380325a928f8c01926a947be00c96b4939f00644e741ff803207fa8f5c0192a55467e00c9642a2ef0064b275171803258ca6e0c0191b81457e00c93c0a2a70064a12514d80325132866c019287140ee00c92589fe700649624fd380324ec27e1c019269d2c8600c8b209f6700649494fb1803249f2003c019000d3aa600c929c9d4b006493f4ea1803249e274dc01923e13a6600c91ee9cf700648f94e53803247aa016c0190059161e00c8586854f1f443e687b30f7a0a9a71ecc6b158e4f7c6044dcf8cca133c22c455d8dce15726e4c0371b231974a344d8183be076c16b92429af3249c48f84b1122d3596b5b94769a3f06acb7048ef8ada23ba455c1c71155237623788dc9a2313dc9554d078e6e4b1a321c6150c85210e01e8842994f0c546e743bf8aea0efa502c6cf1409327e044965284ff160c13f48d58d1a23525d7c69511a92d763108e5294eb1d5492249f58b2253024e0c1cb1381274e0e39696936b14fc64f49458e8659aa0cac1951b01250e0ca8e3c926f06547504935832a3a6a499c1951d4924c60ca8e7a9207065474c48fd832a3aa247dc01904760a6c97a48f9868e542a0b7c31302dd23c60df92ec91df15d4afe48e586fe545a470d317250923661a989d28f1f06e43c7427f8d2e09fa46ac5752b69233e28595da8b7316e44da48b98d1a56fa3d8c2c70f6122ce19c8940915b02d490a48ab84be0d8244ec5c3118d226e171828c906f22e441b88f2913315c42bc85e0912f13e49c948958e924dda41bc2c705922332007c033001d103e3a99252881b1054177d3eb0a950a8617296dc853723940ed81dd29e20a6c47289f5128a29d4217429b91ca22ac14d95a3081a23542078a7511590a6e45588e505de077c0ed81dd2b46515c94b8255112e1c8c30787150e3a22b405381a903424f9418595ab0e7e22740e5889b113214dc47082a1067622cc14d833911290a6e36281cb068e14dc0a4936d0a0e) (ReplayFast.packedGroup 6 0x14ba5c5c73d182d2c060968b8a89d313a458056f7998603e424756f5807616ac4e456f39d360b9ab78c4730cdd17be73d85eeaddf022c26a83c48bdf3a6c2d8436f8bde020c1f3836f1d855bae2598c76add33abc35c56e785ae5ab2b72cb4b075b0eb44f756e191e614cab68d6b3278d5b3e96196492d6645d2b66ce1d05215b0e63d8c81159e141c63d9319186d373e8ba92c28d3f373c24745b18b621a7a686c11b022a080401649e5a5ae27925f2cd0d25bd28565f28a4d142a0b2451656bb84f2394a6cfd44327692406278890097cb367c16382cd17c95ac6b58820aad7328fc63d96b7897a31fab5ac11917f958d6b1a8a40a9f741b4a7d906eaaab0844b2054978b2e5552523ca4f145a27646538a4694b7296c88188bf145d440e8819496ad13036cb4456a5827a050476e44998932122ab50c69b057d5a6e4c789ab0f62261ab4cc1af0c12096ab4bc69b05855a3e2fd85869783598410a4b8b8892128a505ca0b2b2e2f025c2d2eb17f52cb65c58b2d17095a2606b8cc31ca559d6a768fdeacd7022c20156618b6a38fab29c661091d593e1288214ac870a0c1448100ac67035412180f8ac1f1a747e94cc98b665ac236ac34d0e5a332436a56098e4e06c425355fd8bf6200aafdc1150059572e38d95caabf327bc5a584b91689576e8ff86b48247025c09155cb8bf61a6aaddc90b0921547e36d951eab6b1d1c32555b18d1e082aad5d231110556760f582d5021238fa25bc747096d564624f83f90369561600183aaaabb54cc7288160aa930114a9cc56b23f51be669f8e3e8def1bdc37c553381be03640da552b8d361cb2a8bc0590411315e00d8c56aa1b188411d829b06a21d348ff872c964f0b1c5934dff9bfe2ff25b7cb6f13f5542e69f8208a917076417382b3036938ce6618d6e98d30a2410e46d58daa161a62bc01129151a6671986990b0d2f5e5198c570966316251bcbd7146e31a2a13cbd3188a509c51655078cd603e42238134a9f3124c247852f088a4b0a9b4c0f925a11be637c872ca2074da41658bd488fb53e423d847d220553e687e847f224111e623c8f90a9db11d423b847122f544662db83a8937b3e44890846b22311a6e34d86970b0d12c64de84b0a9cf057427154df8bea1cb2a6dcf2b2a96456aa69ccc3052122264448c40a9a3310c5f18cb50f62292a51bc2cb146d45464a08ea1291d127e02f849e811b023406050efa1de1ab43559150a99f39ec8f350f3aa1a5152877d0f30d4e43ba81ad037206a0f3481c4c33a91e1c6c61954b98b7a5b3aa52c7472a76192aa49cf9508e2447aa48c1eb021206d474d8e3ea91f1d1437e548d896a3112a45c01d24b1520e0d4944d8342063aa24c18702fa06d2a1cc4bd05c63112a12c663052534961a882510b6a177c8ff8d24a83300ec2ce9548a673116c5fe5135841a4ce24e4c58f139142a6aa59134a13b0b546b04ba3970628041668ba2a0bf03cc0164ff18dce1bb48464b7ba15242747f88b7b20bd501e1a682791ca200b2678ccf128a1500e58d8cef0bc94fae11785fa97ff1c4c391864e97b303dc09a419397b22ffc0c953e58dda1bac8dc53cf8b2e166c7f253cd9346097c61e53c19cf6128a8b8c1df22e2394c07b81b490a7214c25f53b1904212fa26ec6912b65007e00e801f0036174426e53ab8da6138a9c4c301046923b61a688ed0e59056e0ad81570059127e24f93aaa6ef154c2a8819f28914da616382cd17e54d56980864ca4e349c4994cc63215e0f3484c52ff884a4872977c12b02014b662ec8586a5831d342ee92faa5434a14b445299969a25ac5a592852b094a064019430846708cc0ad9368a4af14549f387130aa90e062ce8380a41f017402c81b48c4706a49408b3d0c4610028fbc58d23ed16662cc92fea39b05dc0da517797c20b2c524503b8bba407617186ba9fa70b548bb4ea981be38c2753c15f06120c1c30695af19e53a4e39185bb115a0ea273ec59703c5000e001901c8b6f000c2db476d80061db273cc0032a65395e00196609c3b000c70e45c580061712728c0032c11198600186609c7f000c8e64e3780065ae2331c0030cc538c6001903a81f3000c07c4d6f80063f4a6afc0032711352600192c084a7000c12948938006224a69fc00325b1001e00180069a73000c94c4d2580063aa2664c00324ad330e001920e8e5b000c39641b5800606d2578c7312b391df60de830f2bf64bba392c0030cc253e238bc003203a0ea2324c6391a6113c6a0c84f08a87015410893368a830c546d9453f8d4e163424b85671991000e00187170a7e150c39292c30d721ad410986490a8227ba324c7170e4a150c29f92c30d6a000c35c8213169515162ba856d0bc115062a183ad89662d1a0d2c5ad0f25000e2a283ad034a53b400143ad88b6357c1d6866f1a710eb62cd845b034a000c24384811a4a352401b865b01d6150421f84971a7e2bc432483ad0d4e4e122a0c45b034a000c29f85411032203c3be88692452537c9fd45458e2e1c946b785450d6a330a6b7c53f0a8612ae99484ab097229126b3c2e1111330f42598a2c8a8b22246b3804d0cde15141f38d6e8a8b14fc2a293011c7e10ac06192489adf15042a293011add222629f85430a8a2222648cc95192212cc5214d6795e24c04718866f15e211cc73c4cd18066359a666c6b92585)))) (q (q (ReplayFast.packedGroup 6 0x86e10d91f493e72d7c59b82cd13e5444633790f88437006416a821a876f1cc41db485589ca21549d5421b8032027c04c821b01ba55545ff827fab9247c210dc0192bba027c04c827f0436176459085d30b0e3a6c1a78fd3042a1c4c38d82b917fe07f497f80df01b254cc7e18cc302ba0a2c94182370bf5086e04f80992bba3a6c1a7864d0436510ca9981fd057e03ec7e148cd8cb6233251bccb9149e0b346234695a602087230ed2350c09114688a90f907be4442213d07907b641aa00cc0190c3a4ad4aee8099013e4c6c73d8a370bb2174c10a81eb02121144389872317fe1a5497f80d92a664534213820b003a4b9c0af96cca5cf026404f8e7b2a66037c401872301425c5caae822f2bf9114604f809909e250c40308d611f8602cc228914ca56b187451b9301013e026495a807101ba036c06b8bff26364b9c729963309e14c6e95a92c2a5e319842524a378c3a0064b20821c943b0b2450e4a19943228da95ac0190c3a17748794d678676523a30ed1f50c3a359c46d92152c61442e1ea910aa1e343c487583db21cd400688f90fd07b6444230ec61d23e933be07d81b48c3b02846b3874d0ba2175c67783510c424bc498d864f2d52549c30e950c99df4ad46774ffd8c9e186c99a4cef9ace028400c8cef1ffa08e481a840526aa08bc5969000a06b1d345ff86b89ffb028400c8cef061a3ff42029001ae0a2d2c6d98b329ffb08dc3a692ff1ace4b3c98080990032193cb068b41162640d4938823d1ffe40041ed8ffca6ab250499a531b84564c6a99ac74d2dd14ad600c8cef1645372e3a686b897cb2a345a8831516652cb65f28b2c9acf47d400c8d9e964f2c9c4fd4be5acda0c541878b30965b2a6cb398a8a946b142c2878cfe922f055c7e148f384f20c0a45dc1bd0ec31cdc9af40198ec21a241628019288e1d8445d85dd0ba617640508099013e0b7c48b89410472087c65888f31b962ff41178e7b2ba6161a48bc0190ec222ec10780a105be0c3416294470bba4bc41918cb314922f8463d8ad9173e32c46208c1911e61cdc3d8850f047a305a479ccb315b2310495a88f291771d84a238099013e245cae0821903b60b8c45d46ef8e6e1bbc44648f395b24d9460c47d78e0623cc2954761a88e00645a5469f84865092212c06f2dc9006600c84250d130cec25b8941022258c226fd5bb0525109600c86890d3e109224ccbe52955109611c8917013e026405087611282151c16292c317fa39ecae987d7080a109430688bb0ba6176410793010c8e19142c385f7045e137c6b381ab084e347c273849917ad22eea218b2d04311f5e2a38bfd2586574c3b089410c9a4ebc5ff88bb26aa174c51a92df0b0e4cd411784df2b2a1f5c25e96b7141215da72fcd610431385696184f19cf6129226fc54725862ff46b384e709e2111426f4d678a8e559c6d983c3062a355e1878c1e97af027c04c8e7b2a66595425180fd1f851a7e00c89170d122f5c98080a10a8e0a2434f4d4196425a3a5ebc09f0132151cae094430432076c596d6b3283d245e10996408d3f53e4a06468985c6006600c869f12821a221f5c94107d51a7e19d801883671d1c0d94689a8020b9c19d84b707d7485497143bf8a8e502cb9241ad81f23f0a056c69f0925006600c943b05cd006646d943b0e9a006405080ad075a175c35886450d120efc273941509e20fac3698e15035a347c9de4689815a1914050835125e25a6469c96a90c3b007ca9943bf815a0eb41df80a10c8a1d3435880190bae1b54212862f0c3a34d411c82350c1a4c042f485f71a7203b401d859d03ca1e743f186891aa20f546a094c51d291a266ab94c51db1187632286b10bae1d3400c8425080a151c162830d051236cc06f80d92602090c69c86d32dfa124c30e865181f2395a30ed5b31fb22f5a203c90b05250fae2818507159d0efe06e80ac875b1d340d9d4f70c9502b6b9380ad24b6577caea806f118212cc48b40ada87606ccb939729015a028432685472b2a594404c960d0bae2c84310861b0e3a183c35893af2baa359cb9588d5094a28d434483931c2a19a472f84f107d6327c5969057047e42ca0d9d4050ca25c9ca7a97290c365cac6b380adae5a5754b93972929ee02b4aef806f075902b62eb80992c1a188430e861b0e464d5404f80a1275e57543a181cb0a8e18bc8f783ad250256cc46a83bf146a0e4c33484f1193e397c5a08407015a465c9469057236206cc8b4572dae4e501492d865129ea5ca430d83ad2e57175c04f9280ae531d3432756ebadd628fa328c74d0ca15c9e3a692feae4b505425c844cae470444396572184da4b329a3d47729ea4d1ab68d6d12a39150e2a1951d07055c7e13b8b208d331a64396571da42a34e2b8dc74d00315c660f5810900aa4ebc90747018e8e1c02ac6c6212b195c5e04983c4ae2b483c10357138dd23cfab88c097013a00b2790c3d11e415c3ea2c907c8ca353dc328570d837a0d82b85c113022e00b2afec71b2bf900fe01f963b0239521ea4381e8ae1307ac1028d3f821234fa5fdd1e717f55c1e2b9926497f7528c5fd83a4a87b0dcca1e4c89991245d2b82cb511696141c546570385265c0622a8fd8adff0d3c74d802d036a03ec16156fda88e14ba440c15d11014dfe3d9937eadf72d8c4fd84b316d55be6661811c82ff124c247817f09a2) (q (ReplayFast.packedGroup 6 0x15523dcc01d28090b4616887b903c920a6a0688290e495af62fb86dcad6f2d144f784bb169d5a965a887cb1691594669f9714893b12749b442c1ad660b02b1dc8832db5439e33790e6ac33012c454499580322652afdc0190855573e38d868d1a8156162d99584ab4b19bc77f55958802479e05e9336858354741d291e70b760b0220acb4112d610545a5557fadb238da9bcd3790b0d4af6b5292bc8bfb16d42fe552780360074b0c8002a80b006c0b0920ea763523c38d9436a54303dc14042fd85fa058294cc7e10d4e4ec233fd527094d19e666195b88abf19fc2af8678a4b7070c5e8411b823657ea92cd1ed2a4e01ba638d22523da128425185bd2a4d13a646984ff09d101ee03d8c0d062631c2800c65f28792cde59b90009853180cb5e4c07990230dc18a8ace957330a455c8c5f0626301a746c311165530a655c8315061e30a26f6c3232afd37866f091bf08c63f8a6f0c46108ee3f521b7c15d2e2d0da607b829280f72824565407584ee0a4a01fc2731bc2573a00fc07d003e0d441a580192662007c1a7834b007e2c8c6ef403f803e569402b807d01ba37b4395834f0696006406182e702164a6200fc0752b4a00f403e801f01b635240bb803f090e03741e0805724b6501424293c12dc901d603e807524ee01d41b78e8d007a01f400c92db24b101d603e80dd01b601ec03a86b30ca60da203ac07d06de569400f80db00f62bec03a407b803e01f414480db1d1a0dac958871300f53a3603e80190bca007cad2836f01b601d66a4817700e90dbe00f807d01b656946a48177007e116c029803d1d1a0dbc9508afb11462c8c21252a186de007c03e80db2b4a35240bb803f08b6109493b93d0884b19bc835436f80fa03741b7810b2b4a014c1b7805708490dbe00f95a5007a01f414480db00ae50141b7836b2562565200fc01f00fa037408592a080eb01f400c80dd007a3a3499894f100ea08dc5a6966f23ad577e2499651091d4a8600f8369ab4a015c0298424803f007c03e80dd0ab2007c03e927700fa569402b80532c92593438992a8803f007c95095a500fa006406e80db06d14a8603e80192b4a015c01e940526624e9c62b4369a662194c38a8c56803f01f405095a500a6036c06e803d1d1a58eca028369242e4d642b691f50ca6154c3898515003e573caef436980fa036cad28d4900ae037401e93d123ea194c2a9871525425bbc1b7906b20e20da45a0436fa4b6569402b9405007a01f406e80db1d1a014c8fa86530e2650c42a980a105ce573c00f851509590616938836e80eb00f41138074802f25040c4801682f706140bd81b4a7af0d3c07b93d6ad43330cb4055cb8e46572ab47c32f01495a0607b828aaceb08dc1454cef805a03de07b8ceeace753dc9a44ceb8e9e33aa72cd3d30af63962b36c34f1d36369c0da814f0a5d59462688458a9bf19bc83e54bfa0d611d47b35399a732124a2f8c5f129bd20d6b06883488a7133422952c98b224b22313d4bf0cee189c45645c5a12642e4b348f7084a71714a848252ac8338dca855609add631eaaefc2e71301574e25184a709021c4c98a55c98a0a2b7aae0d3c72b772d1c5a784b513dd568e28786c51175565638992fca5530b9c9de92a8a9330fb4a4c94d8aaab1d3c35a54138a66504c297552bac121a62a86c34f2a552be68358af90cdd540ea6a8ba8906b20d4396496f8cde25baa76d68127f153a69688fd8967f14c4a61848e964f2c9c59f54e185fa34ee69d8280a99f1a4c86654578ae615ac2f054478c1a4c7aa22c4b5147d4966a02963b24b24cc2989c4771b91431e86394aa975b100c5d4d39b071e52aa501cbad175212f45014dc18e3a19ac6e050c7871e53826f1c03727052f165e28c7a963b2cfc1308b1c974f0c546014b89974e2e22562d38b266123a656288e895f34c4c83d4ac588e611bc84a4ab995722be41888ac491ef378c47b8477218526ce86390770d4e41ea4d7cdc1080125464a889b3097a26baa1dc2b70521507e9f4915e860f09cc183871b2b9d408e5e3907c86df2f1c84790911fda424c1b79022a81b124c247851508b1502e22d9700a7bf19bc8b053c38b2234a29dec32d05cd23b63a688ec9d53036475444db8096540a17dc2fb09b539060e18e40a637577ca675279a8ae49e2767c56b1d9d4536287931a91df15ec4774fb1a7164532119d38b1f6102de05b8232a5db1d24976538bab4622ca69fc1eb1a7d39262088e4889b703f426d4a8188d62a02720c6151c81159e2c685668497097c125535f8ea64aca432c50510c94d5618993dea6370c4c9e150cdab92433251ac3bf146a2bd297fc0c103694b9e97383db29d14b9e88783cd22292cde2368b36a00353b4a22445188a240026c0c90b045e56ba6a0c0191166350259bc4732ce92c5e24784930a3a116210dc21b166d25be84d905d1b923daa10dc96f04be2c5a00fd5a52c7605846a44019a88e086c00c801f025e04ac6c08fc2803f086c00c801f193b0b5c64e52b587be42ca8f8d6a103b60aea5c2c4e509c612042994b5f970a178a00fcb5f043600641a786930142036404c81df013e3a6c06f81b501f63f0cb73874d0c8a007c3964b5f84361d340ef80190c9a193c2eb971e8ff75164835424d8f4e1fec1264427884e41c2126c24d2716087c1d785fa88a311441ec83dd2201) (ReplayFast.packedGroup 6 0x417a482c8b300322412491c8b30032248aa83c1af2a0d0a7e1a2829eabfb00a4b1948558da62152ac8c45b2e05509e50a9426aabb037caae4d2583b634923c3c1bb0f0d35966b2946ea9231c8cafe540783be501a753c1db29212bce36d8ea6879f164c1e749c98e4e5642279c035139113a657984e909e553ae1b394eb06c9053e0c7814f02aa1162a8ec1f72a39001e0f58109000d1a66389869891af235c226497b92f61aac35691b6830713c473d818283ff1a6c0ff51d584524752997c515265d5d266aa90b0aa7b2b6456a84b313b101e602a8078a6ef450c3539146a32f008c080844b079102f690094a30179064621a8190a0af3fcc13a927896db2db4240937696db128425187132a7925d64ba8b6c9f97465c82b91b31ac63f2aba3c24f0405535e0fc94d6ae8b07e48af5743a9ee0332ba0d15f04155cfe84486a721195cf678786a71e155cee109801eae73258c2015541802a5502b9bc99d186e099463e5735adee5032332c66509415cce05c8400ac8b19bc84b562781325a22b0dc65b088557be18a96272e2929ce0ae96e683071c4c0c14a0b813239ec46444b1941612c41318a729b4319746d081e291ff0a6c491826111fd54de4598d73083d1d6602b807686c70d8c3ac5501846635825fdd17517f5260e244950108b1227e84e8218874f227c4c14233a61208ca05dd645017602fc1d3423384665acc2b49536a5234a4477f5597958213e461f4a0f83421552505ca0b2b2e586c50755979416565caf7541181b25042a80d50109255cc62938bfca89b1004311944cae5f49246e1549ba93652aab96ce3f043123ee47d8254a9af09448af51d583f200b226fc4df265a535a8e8d1d523a2105c20989a69cbf0b6472f572b8cde3fb258bd6f7162d5ca66238cb704c22e92b4dd69b129d5456a8a8a4aae4f0a141c7534197324d0464b5725a78212b2aedc74f2bb55c7e9e5934908595c5e61d8c9704ca268251aca35193549ee0bc8cd299df07ac08481dd049e07e41148cee985f4a145e2cc2f178a104c93d56878136028c016565fa612427287dc1eb02125a1a84ed09d2945345e4b58b3304ca2d321fec883244a35821fdd65f1a2d02f61fe83fb017a43eab45cbc7211d4bfe5e3909a8567483c15992fe84674c24b5982332d1609525d3c1f704312bf60f5810887870f0c57e8ba705d20c4c1e15715988632dc18a8ada9b8719bc79140b98172370ab1bd4650abd355e61b8d57159d47568ea8c7ca9af535c14955519b6258da0c1c699094905e60c18179036946f62cd8da103d145ee2d588a89aaf0c3c6084b079d360b0a208c9ad196e10446474a8f935a105c65b48d791ae14342858b5a91af2a6c2848a8e860b235c1824afd9aae311a51ac4ed19252376173922514f90c0ea5e899706050c1646e917b08be46f2181c30506061994aa844f3960e13cc57e444d946a1132669c01119a5574607e95d08de30d2437846998e361c8c3938698ad87301cb61570183d604240c3817d241e5baab7ec5f524995bae0c3817d1cf1442e8858606886f10dc32656e78da6139296bc3db07a2449a21bc43708550ef61de869a9797357c96b8bcaad7b242c36d8996ad5f3a8437e5379800606d438b80b9005931763a3953b0c9d2f2e6af937893631e5c2c889b085970b2c5e54c2b874a0e9c2b98c2a97f32fe41638c5cacd7267461b825f172958de1f881b4ac63311c52782c717cd573e17f96bcab831a3cae75503a11a422c3739086a97f17c4932447d826211f289bd129226e0f548a252b9810a59aa923c0952a0527160c5934a88fb02f44e2447988fa3e1c23c8f96959758dc6204aa993560b344a748d991b22aa44eb82cb1595447e4ec8ad9097a2b72885d23507090a3e331828ea06b447c81a83df2215447e880911f07a6443a4aac1bb12a92a4e2838a9289830854260520d897a32ca260c4c128864ed4455d20d06da4f4426094432cfa48344da836d276a1d4c26088aaa41b1304a2193b523e9445e140890b241943de2908702915700645a08b4f166625ac589873d11561f543ba936f080a102c95c8b42a06b43f41eb90f69ffb39440524b15803222cc750963089835b9c1b684c1162a50d43498b2289834c0458a85d1206a2c5400c88b309823b3c99a44c196825b9c7fe842106da2c542a3801920da14d4b2c906b20f20f548379283222e2444a5f84cd0981445e1ef9074a0db1a44a1a4ffdadce2c543a9801911663ff258ad3011629130677d906d20e63d9c88b84c0962b5b9c1b693d12d6e5b9c3a9925308b62c54b5784210c8a0db400c96eb2d56491cb7e95c112125aa2b7ed2971682089cb37823713255baeb2c8424a5e32d245468b3316a259646534b15adce1d4c00c8551248a4874b5b836d0a2a5bac58a8af8999333242c3880325e15bae94189e4add308bc45e42318462029296bc22f0b0d40d681a864525ad1806146860105294b5e3a6801911665b6435c8e371d5e4b5c1025659acb225aab73d1f50e9a4a74b7256878226001ab2bc2871a694b9e19c82388463022c11885fa8c3b165430e8386a5af08ac2fe467fa78e19fa648c62124f1111e223848e895712ac6484ab18b3e398a51ed6870a69282615c828a93cb4b9c880965721f101ee55889e5097a01ea4f2d2d713ca28f41878a2a80f7282403d56dba90a))) (q (ReplayFast.packedGroup 6 0xb14980801919760c341918339046e53c445d81d5182649343e58a0d268e0612506d301003222ec60981d50132027c8e08eab197e03645068bd728ee0124a6d4c1383aa02d421180e08f974c0445d8cbd0f9522eea7c8bfc8f97575400c80c303aa0f04988934709ce1c4c2539729176212b422d85151c2a2b4460987cb0d8a54545d897291dea102445d8c389c2b370c8089248997b026404f930100323aac65f840501b2037c2148a0d1cf62f5ca999477003a557492b8cbd1fb2134459b4cbd80324d02506d7350959227e00c8a4b08262922335ccbd23f502be50680af0cd6227a617c4f114f9227e1418099013e0b8c16a8c2f113e4dc46ba92fc985f026404f937103be28ec4858d751c292ee60ea929b27112836057828305be0b8c16a866b014230bc742889f17fa19ceaea86732baa00640618a0d25862f1468888e08ce7006406180cd250a2f145dc8d110a5e19ca742c21903d6077c050828305be0b8c16a81f91f8609e407f8e850a663a8447b844d1572421a750c01900f6475c6804e8588b63a841e18efd211a4214b9f80331d093a861e191d729a130be0ea929b0472575410c809f27125c64a0385731d3d2e166218adb1952329c65b4907a01647847954673920248b2312cf0b21420134bac40af85260c3416f82e305aa19ac061809f04320ce419d81db03d60264312909d015e19cc299845b120e2c04ba994d0920f12049e092c28ce70864312909d052607ac19d830d05be0b8c16a80c30ce6534475089071de119ce10c8625213a0264149833b06724ebc04f82d5018619cc5c290c3250a580c0248ef8970b42741718019019a30ba339d09d018619cc506cf05216a552c84f4673a13a0b8c0669285018648b448092170ad649345c2871b25f902be10c909d0cd607ac0ed95d506764ebc04f830d05be0b8c16a80c303aa4e2407085690ae6454c057964307822834a688ea1120e4ca45808c7f190219cc97f49079f9e3f84b3489069d4300640618ea10b8a3bd6b9486031761283624083908c4b0a4c11b80990432076caea833b06724ebc04f823b253607e4ae7931f261200b4312960d232e28344808fcb2536430a778d59f160119ae16f866a816f02dc0164b01ac8a5694337954b211d19ae17182d501be036410c81eb03b6030c58084232d664c4c11d81f91f86038c07c80f705260c3411b95cf263e1c8c1f7866b1fe616242d0935908b63bd47788ef9009a3db409d94729deb030ca688ef524ce01347a39049230a3ef46b191929deb3bdc31b8ef51e623bac6b18f4a9def3cccaa68ef69e8f18dc7a391871f7e358c825531384322c0404c809f01420b8c16a80df01b2030c9898293061a0cec19195e70092007490794051df2108cb5981eb03b60064b948bb129a2180c78d851509a25c9278dc0c3262a3c6c389850f286259e656e8ad5096a2762af3c0a101be03640ed840500323f0c10580f90ad2485cb7b8fd926814c4e0ed828301ee4c4c11c54dba83a492cad254d180325342580c09f01be086400c842916024c2411b949799de0a4a580c2e305aa037c06c821903b64274a4b8099013e028410c81db06464b0c5fe8b011cf63444aae549784720a4c07b9313995601747e14ef9a92e499c7878edd1df25cf49895159a9b618dc8ac96211e51536ea6d917cab9f1c7411b931ea73318dc13450c380322f1258bc493289239ec58b43fb87f631aa7f8c6eb1fe2432283fd0c10dd2430a29fd085211641fc844853f21193c1e33195cf0e593c069cc939a99f73c3c7858f011e1a14fc7834a7b94f633ea9a0cc3b0e1a4d0456943bd877a572aaf0d6e10a554e269d7972ca35b117423791ac935f15ac4d7528fa3ae59e291ac6d1229f1d2437e45b78b6e0eaa68fcc3b1b7632520d6d38b055a08040d6866a98b31b44a4740918122347c2fb938894f729ec62c50a981ee0a425e0cbc104393c7e78f90a9229d48b68d78f392a96462a8e0c59d251d46460ed806100593d36b2a8b569e8f3d34aa591949e373d1c8c8954b23813a868c68f3d2a9646d2676d6132bc120ae4a08ea110552d5eaf396fe90ef2b6c56c8413159d20a69248f1a8aef0064061857720fa3bf467690888aef15dc5d8460b8b26182c91a922c8b7b0f7ca2c43638a9a0d8a1e5c2bb057e16f443b40fd9052123a049c0fd012613641e54a878b36499a4f6ca8716ae14144f657599e16472486242fd81220bf2babc79d102e51a2baacb4d2ab3180c5a84ef19de255647874cab836a03dca7047cb995632e465a87cb191926de85d90a1136e42b2b52cb43169a2a34b528b40aea719bc7f057518cde4262080c1af020202e2ba7c4fb0a0e2d924aac1b912a954ae1178238856722cc74d82b30585545e1ec90989e433c847954ee987be3ba29eec6a727b91126011844909e14f76337909aa0bb07dc9e54d7b809607c24ebc66f1ed635ec82e4257a616545c12b4947928e275a332c6990cca54aa586d3dd161a33728cbc533232e4e3aba6cd3f04154c86236866e8197071c99080caae970c443d84b0da7ba2c342828d18ae8f4d444e2408d849e0232b8dd24f0b22529ab81d41513bd01ae3b5800b00d50f3e37483ceaa6f2424a9b54e181225382a67c2d7299d5ba602c97468e971b64b74432186421d2a2bcc5792e353b3e9c58eceac670b5400f505f83be) (q (ReplayFast.packedGroup 6 0x8442ea88651362490c039807101b62364016857f0bb6283496d96d9250a22b40128d6509b24992012c9410b0615fc48f818d2442009248fc58300322604adc845b121a23fc491891f0826401a4d8c1df1ca6236696d84c690cb007c05a807101b6008cafe840100e6176c0148865250a527c1c148658e46273c6e04543a8b203b2278d45921f9100606e8845141a007c10882130032150c20094f5178a41c488a8fff21f2441c2ca804f0b5a00ec454823d207218344f28bc68803150c4228019197e32ec00f821100e201cc10993cb016a10041c189b1019a22b444084f110ca0d2c50544f188a2036c04c86a5139213c2432c0191761100620080cd1361150e506801f042201cc10985c3152a4f2c05a80a10a86596c20087230c1e1c5406694fd10ca022c13f48658032286452d819310ca23622a1ca95016a007c10893cb003232fc65d807104260e0c2a18a150696074c9358fc30e2a04b44568da724c92a564228019197e32ec506801f0422084c00f807116ae035c06d924d24ee3f0c9eb8099014208e452d833b152a14cc9c7811b0e4242a25abc01f00e2035c06d8fc3046e3864b504b01846e1802506c0dd0132007c00c8a0d1ca6042c65f4a95942a40d2549d16d22ba0f5c8b44a9187be5b12506ca0d01ae075400f8213147b330c8544a0d8e324c424d8d06b084e2f1a4b1c3db07aa460a473c8e7152a2dac5b084452e9d239e473850709de2d8c2228b6691cf2a4454d8445152522d62d98e6a8d671acc32385e488f711ec2de48298a2a11142e785550e3655f23e5c5dd09591d5e019943e8ce70a24b9340c180a20302312d653281915de4d881e086c74f345cd42fda44a4b0a15aca01177e253a13bca2d291a30f20d6d34b138a4c3a0bfc1bb02d9057690794b881fb02840ae80fd2ce2500445d40fd8132027c07e815d02fe25042ab96f32a66027c4a080992de60b9c06f80d9080a006414982392aca37b413b827505623a7c4b18b5705fa3d342b98091035a11f4214889524ae153459682b4835b0e9460995df239d05fe2ab858505ce027c4a082930b42559413b905682bb03f40ae8557242e08e42b58e9f1bda4aa4173875723e905761498557003202cc51d80990b0a08e4173809f01be4d64ab28275055e0ac4a4d9349279655747a6871d08524cbc05d40fd8aae4ef4196833b05060c3404f80d901be02640ae85a1035a15dc00c836301be03642ab80fd182614cc644862502fe54ca07ec0190852322425685152dee03f22bbc4050aae006424982b5a662567c9a041ad846e4e2cae794f1263e0ad40d68ff282bb026404f8557277a0cb419d8283061a15dc0ae4625916a3a6a0aec55702ba528c5fd8c1323e905762ab92170ae25bcca99856b0c4a19cc90b857102ba01243e580c31df11f2e00c93308ce7006493288e72d49189600c87232c26304cb264577846e026404f8557277a0cb419d830d271653c4b7982012a66057498480192d49155e171806289bf59ec37d432783aa4772031c5770aae083c05782850f960c9c5fe93af04724c0492380992baa250402181150236454c031965509be11f431244df80322f1422d80c309bd189605d8c9f14790c9e1428239248e028404c89410086075407080b122a6046c07a83270ae615ac53981850a620f02193d29b01424ebc19345578aee0b7c05782850f9608e42ab8bfd275e086411c80a10132250402180190186116c08a811b232247540248c9f250a2f14b9784870e0619ca2abd3af0432028404c828505aa25040ea8bb925365c642b9811b064f155c74f838f064e14c22bbc577015e1f2c312820f01b2037c661894110523f0a483cb7d04c23022414c019141a10a2312c577015e0a143e5821901b2037c6618941008602647e18239232207e45d48019274e50422bbc0af01b2037c66182df05aa1f2c4a080430032030c0508fc3023a012422d8577041e4c048e386252e2a0f0c51d91c10032030c4148ef524ce5692414d1c10cde241a312c66f105115de60980a10086026411c860d01b2037c661811d08b625047e180490032030c10c81eb23aa464402e91c70c4a446c5808577281e4f045eb8cbc8aef030c5808941003215dc5d88dc32e2918964a080430032030c24384852ba632f4b8a8c071b861894ae28cfa9b870064b948ef51e3532f600c80c31e3e14fc77a94d097af5c5433791588f970a2405744df9b864924025866f200902be17180ae830b25043a496ae815f02bc0c2801904721f2c26f8cbb1282083c16a8293197a38549e58e9f04f22f5a70ac2930472028400c8cbb1d564c044a08bc5249a385474f82791d0a3f0a305d093214e42e47b890b724e2182a742c04901864ce4b97460b8bd6182a70aca3b26920a0438e89cd271d32f614980191282036406f842901ee2f5e7e18a0d88fa4b0a3e5c4df015e061411c809f1826075400c8cbb12820b5414987cb2baa038493a80b1280e3a7a3e5c09f0132075400c8eab01b2153407b828114760bfc655883b0bde1cb226fc0af030a006498082391976137c3e58557a75e027c4a081d52536155c0708e9f0e2250cc8a944df815e061498084df0f97028438188ba89bf02bc00c8cbb1826493406f80d9030a4c0411c8eab12820b5414980f71f860a0451d8cab0262137c256418586760b7c17180af041e) (ReplayFast.packedGroup 6 0x4e423b810d288103062cd92a280db0d4c72f823b278500060368ffb03e6436c1c890e30b56000478980331241000687288a9006e3e0c01d90d3000200bc26d88b300da3fec1c890e30b5616440f990db1c1a18d42e4884b0eba47e4909823b26fa4354761839921ae0f940458e130182188c0c08e32915301b47fd839121c616ac0f9892121b5136e45490d300da3fec1c890e30b5607cc86d84db1f0600dc490d0690b7b4b243b444db9b4600641c890e303e6436c24390e107821524657863b20d10e461c884db018616f48fe90d28b7b01b47fd897912423c4a1c8c0430721136e0368ffb12f23c4c025839103e6436c2de90d30b3a136c94480c920d125e66048391004a136c5e347ef8f3e1d6a26dc1f321b60f641e690e11222435a1c8c4db08b63e0c3f790d71152434c2cf839100260054238846321c2396486e48a983e6436c5e383db21c91fbe0f990db0b7a26fc86945bd89b6116c97944dba0d216f40f990db00da3fec3f790d30b3a136c7898857804a1d623f7c84500da3fec789804b03e6436c06491c921c916f60f990db00da3fec86a804f20d219bc86988451e26032492443858192499a0f9d06921ca165c0f990d7070a1e54425875b21a64c0474e90e321aa18dc1dc438583e6435c3f790e50b2e01b47fd87a523f2203ca5890d51d3a36e41f690d3206600ec2f682210012003494188a9098a30ac2b184950886437426690e108da16f20f9c7ef21ca01b47fd838507aa434c980804521c6215c3ca879923f21eac90881f3273201246e28f1290af43941c283d521a60f5c8708597298252147c143858fde43942cb806d1ff60e143ad81e521a6000498090e328f248dc9084385a1ca1e6442d947921c64c041c247efa1ca1fbc871863700da3fec2d58597294e39f487247ef80da3fec11e9033047643942cb930121a61d6c3cc885b0fde3c4c06e8237248e435ca5983d50c5e098c42b47ef80da3fec98090d30eb61e743f1823d2066439402587ef1a9630f242bc43312f208dc9584385978e434a036c85721c641a4036863721c901b6872838510ae438c68f90d5197a3c4c020806d018635fa68fc38510ae438c2c885bf00c2347c86b85eb075612546b28f1327ea34c43ca879707ae203c3af935921c2116c2e494850902158c7c1954f21b935961c2806100da030ca914d1f80c201b406190691d3a436c06495231e250e1603680c310ae438c2c890d300761d6c3ce87990f2e1f8c42d875f29660ee486b90d51bca0e1448a83df21b643841f6891125061ea62668fd880db01b47898055003e1ea406e80768f53215c871906921ca18dc0368f1303b6383432687a921aa32244d496271f051ea60368f13041a215c871906921ca18dc02a85910b7e0eac91887a91ac101b670680651a3e215c10e855721c641a4aa590d52d664fd43cb875f0f3a1dac03690e50c6e26a42ad864d097a10844d34d1f90ae438c834954b21aa4fd43cc87ab294608ec9cc90e4998b08ec84e48579a3e331442b8d6521a9352e0198d4a9acb013401990e51a97165c0f287570f3a1f8c98090d31a9605047c182892195215e0308cc50b6a0eac42b820f1ac9215ea5188572a6a370611b91ca9acb48c411b9500998b33141494957809a255a6a5c59d1ba5347e7898cfb8422007a662d0e5198a4c048694cc5978e33041ef90dd281e438265ec5911d924fd2644c5911d92530262ec04d0ead30f692390d6985f13349cd44f38c6e162c27985612215302642290d2980f1b141898d4a8837106c53e4bfb928235e25ebd2610a4e10ac35d9600867f0cfcb3f9358885710ac19f870303162efc6ba92632cfe25042928293132e026c0518c2e977f25043a285d50bb65aba5dcc02d03fa0a024e0c9c106c12e6e92382388c175134926442b867e08e419f87030316498c0509301085614949cd83370dbe10cc8e88d170c151b36ab782e68857006429286cd08560cfc62e46cd867e4b8c5c792610a4e4bcc121818702fa026c30f833f12821b4436684d3173606d42018d792b092e6e05f8dcc971f0cfc0c5870296fb4854b3e4b638b2e521a5b0c59f15c52d5e7bf83d51ef92a5610b801e946b03bca994a0d8c020a3413c82ff1f65138e25384a30e261c6c2718e56893b12740da4a0b8aae2bf410c49c981ba155cb7995329363347c51a8c94923f007c6bf821692030dd466248d9831619e2457c20f2971219e2a985550ea610b2207c429081e10b2214d5fb0851219610893ca8eef01c400f4643803e03822c1c34b069e223a20fc5ed044510069fb9372804b007c03984010bb647ec01241cf84c22e3c321413584c2190c433931c804b0374050802529ea007c20085d5141a084410981350132160a09ad0c301b6035ca35867908b62194803801f00e65b6406b80db218651ac33c8483198601c471881cf026a2504146841f29ce530a09ac01f01b6035c66180710eee00641439243026a394447f9688839f120c3489417286e3f0c48081cf0535219606b80db28d619e422d86a1115e137406b80db0cf2116c00f8071198621940ef8fc2915f3d0c85c9093115e42c2432c0db01ae330c00f80711c621a8492181351ca25a2414d84d92035160e06d80d7048645c414844d98b36078c3cd885d0cf6518432d90d8804b100400f821328d6007c10984010eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1940fa8d990532127e5a685570d290a664d481f583ea127c7e441f585323ee402281f51dde3dec9e7803303ca1e5c3af879910b63f9400c88b30c5e48ec1e883d71fa23f7c9808fe3288632f42ae941b1f8213942d195e30cd60e342408449244a5d0224fc2991f7207d4777862f26023f8c3268cbd1d3a3f0214ccf7b1fca07d477789151fa218bc9e7803303ca1e6442d94b31f920fbc045837f0f2a47e43ae80191b322f1c33783df1fbe134c3038fe30c8e1cb433a8f5b00960a647e088b5093e016ca248908853316b453194cb053119d66cc862f279e3f940fa8eef006607943cc885b29663f2404589151fa22f1c1ef8fdf09a60fbc1bf866f0c0e3f8c323872d0f3a1dac00c84e5116a22bc7e08d211f2d181e22d85c30c961d1c3a987a90a5107d633a81f51fc61ab402a8f5b00ae3f04024862f1fca1644629884b109e1d7442d884d2476181c1f294951f9119d637f86751f711bfea31856b1fca07d400c8d990d5a015c0288053121251247ef83d707ba3f247e8807d07de4934a2a842128865932356c1f515ad19d60fa8fe30b2200641bf86751f8200f4b42803b03ea3f8c317924f0f2e1d7c629855b1eb608343568f968ceb3ee40fa8fe30c5e50620d1ccbd1a62068c7e085eb1f723a747e4461782821d5a14cc3e50c1a3d920fac1f5108a3ee20fac0250b3208441098f7b1eb63e5c3ad879523f25504a6e88571f82013c2d694b103ea532c11d829705323d9400082f91a751666012807c8abb3d6c7f285ab0066493c3cb875f28363dea2a1c5910066012cae2924f0f2e105ca10437d8ea60df2296c52d0a1e140c56c452dab9232ca27ec5ab2e3513ce03b8d8300a2014ca2444e583d60424484805900ba5122233c013011629ca12cd30b04b2166410543d99ac25ac215dd5031fe241fa097c12f057506aea638674834700d4279407b80f61cac0768719034615540d5940f1c1106ae395866f01d901ee0d8872700f6503c25281ab0e320a2466641ab80f6503c39580ed0eb61e743f1859d007601ec0c586170e421c640d583d908ce00047148aa105d6376ca568ed90dfa3a54272852d2aa5119e233866e87b31cac076875b0f3a1f8c30b8eb9051a53142398de51a8a5cec758407b8e56185c076803b00f637ec6ee8df10cba1d8c6fb407b80f60f640c4855d06a20d2c4f68189021207ac1448217042a00946c143d9846e042439580ed0eb61e543d2803b0c2e3b2c7038dd7047a3b1414485ed1c2e088414c800d1b4901ee1ec872b0aba388c30b8ecb0e321c8437f8351069601ec1d386e91d8901ee0508e230e321c8437f834d06962cb414682e300f50f6638c87210dfe1cac076855d06a20d2c4bf854307b20fec050850f16050f6639580ed0a860f7c1ec834b06a2157438c87210dfe0d3c573850509fa2edc08c970315662a9c5668e411615150e39580ed08da150a4bfc97f074e2b9e27f850328b11cae38c81a32db61cac021838d03621c9c242962c8e571c643938ae68abb1cac38c855d0c952bf600f84c08abb006498080ed23821d6c3ca87990f4a216c57e8b2509ce1572592c0190c5e042459294b31d8a37dc4e280891ada3762592c1091d1e3a046f489c5010202246ea823d27c52bf648794ad031208e22aec0ed0eb61e6442d879b10ba470430b80190c5e157476c8e0b164a1c7c2a186eb07a6389c7478189121d1576a5983df0aba48e474a94ad1bb52a56021811d2a82009454a4769a77e08d2318c5910c621da254ac0db01ae19e457e8a94981301dc02a8a94977f02cc3214b6b88ea11b47ba48cf919e2dac27b8b54919f13ac4674bb981764fe25b0c5570439224607b92a117720adc72847518372575a004c0090092088411d820685b71d4416d96e28f5f1ebc4484a678cb6299a543c941052a2a1c14680f3047234d469d8fc303f24d22543c941052a399c14680f31f850b263a0834305921a1ca2d89d293f32efc61949798e8a1f5a466d33f289d1aa62ee92c28c47333c24445cd9bda0b9a2ccc5d30439136e23f859883e7050435685cc83c307840f98ef283c3078426d8fe90723083400f41f389b63fa40f9904700c216fc0f0965f075107ce0f08623207a136c7f48019018601340f9820f16c107ceae2905083c340dc1c88f6103e641440128ef30272136c7f485b50c4640f42cf80370032030c2ef86a103c21e743cd876b0f76019c167804d052e540482341f387223d8481b89f50f3621742e18623207a136c7f481f308b641543548dc91c0640c432d904f01fe1aec09e88cd043a27e2466c1db00aa010404c802c83e741541c88f61206e07cc4668ef283e727d40f9879a919b188c9d6903c872340dc311903d07223bcc0129051275a116c2429055119a413a1c8d0370c4640f41c88979156241424bcc0330b22030c0a094cc924304cca8046238c463bcc49080df01b2167426d8fe903b6030c6ea92672ab619bc024845b02763d8466197110cf12486826891520a522a60618fc30ef30124933462389b63fa40ed80191baa009406e9051204e007c826863b1bca292c050809915b65a240838f6089b7136c779804b20aa030c54344dba0aa009482885ab19ce1e5c3af9027004a41442cd90530c6e4e8a1c8d0550d56116c1c880c10b363d843cd848510ba4be4827439183e61e6c06041f38ef2) (ReplayFast.packedGroup 6 0xf841bf83af076e30fc297814b0d8613240b68b93086a040c2488c3a876f0d34a5e838f24fe4cb467987210a66120c2ab82f8865304840c28a2d003231840e282b501422b042548bb0856b0ce40c282b50676311a15ac185158222dc0c28c37030a0ad4560432583aa1454b4842b5824200640c28c430c061ccc51681b90646221460141858242006447f832503860ad4b0a82cd030a5ca41db80a1065258a444684bb096a1f54b11961d0f122ec428781d500320c940e1809f013205c473d814b24ae2e741308ca8876f048400c8325056a18b4b0a4185830a048400c833b26620c9415a9615019a35d41db86d1229e18b21dbc23900322a1c74f8cbb14150616090801906764cc419282b52c2a23fc11c83b71d3e15cc2b581850c5b12f463043b7867647ac39092d2856b048400c82b526620d1e171833b13f10ad609080192e520ad46308bb10a060d1c19281c311fe4cc41db8339064618b460d8adb0292006404f809906c654b49d087188c5b104c1308603153e301c5bc43b78242006499882e3068e0c9447f889b052a03cc050809f013256e4729836308b61a54316434782420284194c121003257bcb9442b58652048400c82b5004a304c99885db0baa075447f82150142027c04c834706c6082c1db94348c5b439ca9682c72c7d0ede00e81eb02121d3c38d87230d1a47fc4c0855519a65bbc28a85fb045e50121b1c6931fa50d1e0f581091c7e483ca674329824200641719330856b048400c933105c60ad2192ca0104c2292a15ac12100324cc410e8071042e1d3c35e8ceb2b61048631696592076048212fc19711d5051e2838143a6da20e43c18e3a8243048408281431769041609092bf0e7a18b4b2c8d8706861d4cb35864f080a108415a825f12ee267c4af853d0c3214944d68105134a4e3436184f70ffe4e4c1a3870f1316051c4c3425f856a18b4b2c8d870ea60484459825f153e14945d2885706722de40a9837d0bb2174c5e542b58c5a59646c387530c9e1084202966b02420ad4192825f06522e5c5ce8ba509f20ec43da8b791b3a209c99d43258c5a59646c387530c9e101421082b52cd625dc4d6899f0f6a262c192889713490c9631696591b0e1d4c327840508420ad438489ac856b59ac0908105056a25dc4cf878b13490ad6287831504be2e5c4398b9c849b0b5419241218c5a59643578d870242193c3a98c410287050c95f4121acb21abc3168d870242311c3a3864b0bb2174c58a4121880a1abc95f8b830692596431687310242310408284212cd630fc61c85390d8613dc30c938d27261ffc60183470e1e2f4c0a3c68505aa56041b14143897a0ad2090c5470d5e559a082d6590c5a59ac3a988b302860ce41918105131e2e0c5608c03229a4a4c11e87850f021ecc3578d8706fa4acc32794270bb2174c61c84050da60934a864105acb218b481d814306460ca44c5833912be06f4b2c862d2cd6143c4bb88a10e6e0c343a992bf056a0b34010877d076e1f543e681050cda1e243de92b3028e4b344cf81210ea1050eb2c862d0efe200c194814312ed200e4c7862d2cb21dfc95f966b11660ad40e08875158212a44018c0290eb201c08c95ec9007361c3a9925102be49fc9d4874b06fa176440185b08eff17741718671981208720a1c3292cb218b4b358753257e0ad40e182cd1332257c18a850f1e3212ec1db87d10f9a2684338877f0f661ef428a90ed05aa078c4c3969b0f2a551409291e1047a1eb40a1936504e10ca6316875304be1abc3848ba510ae2de493f8b7306520ad2384c33b11291abeb2c903b0c590ede18a873d1e320edc3e8870910ea0df42e186ae90af0ad4b2c862d2cd60c4436292bf038e097c16683292c3e2dcc3ea87cf05aa1e244369293153e074419c885709ce14249b18aff081e2e6242bd0ed15e25662194d6590c5a59ac95f8d8704be0ca442b8b7886530494166825f06522a7c78c83150a1e1f443ea83230f661e249ba944f04da052c1c78b9c8653097c45981530652357c98b8421081e12ec5cc4857acd60b340e3825f0622587c3ea84bb0f122e649499253153d213e30f8428868f0d1c39886870e1d2136214864c8fd7010c0c48ffc8f5306e40dd81bd12991d8e1ff842325da4e6a395cc6f0a0e2b22390c1dd045a5aea2ddc0b31f61128e25284a30b760ea238cd5eb0fb232ba37fc033006e3b9220cca49129e106452546ad8d5a1cec39e8c408d5b32c43a18c448ceb16442ce916a8cd719ac3a0873719b519ae626873318a1181e22d94e88bcf0b8c10b42f985220be448544579fca01b47dc8d99122a3f445e3866f07aa116c7ec8b371f920e6635284cd0af6023c22b922301f10a661f2842e83eb0374279406da6023f8c6cc806d1dde0a640fa80dd086610b42ae8fc10b520f9490b856b11663f942c880412a8201dc6c184f301720124029817b03a23f7c0da83991f522cf43f586ed1f92216c90c455d81ba1476020937c85333f447f282991f920f447f1863503ea31f214ccfe31fca01b47778041242e4eb42b58571249a4994045863503ea366463e83dd1fbe14746d885152a6e32bc464889f034739eca90406d9ef60a640648fd101863f8c7f28637008a01940fa9359085a10cc0198cbd03463f0474e83f3169a3f2434a806d07ae18b47ef92730bcd0a667f18fe50c6e)) (q (ReplayFast.packedGroup 6 0x107c174879910b61e743bd87e701da165c03e854f1ffa124492a917301d2434422a890b03b3126c9e3407d8bd614cc29586df098a18141dd862f053101a67da847722d603747da80ed00d2196c32e917321a201f453c89b92086020442087950f4a107c174890b2c660a5419690971776402415b8ffd0a9e076203ec0ff22d6037445980ed02fa061c6a4809b005901a601b8069031a35c48964069806e29e48218d6328d250f411d85a3212e2eec80491350d5643fa004c11d07aa0f4403c916b01da019c0fa85eb0b2e03b40c5839b2912120c8b9865b08b60dcc7948033212e07943ca879d0f361e943c9876b10ba168c913912d046e410c0418221047608f4804807d01862d84004806880fb2424634820680f304741e8806700f246dc2cb9359090e12047e68223235501ae01b884128e601ac3ce407980ce165c03c948526b201b4240807d237d0e2e1cd95b880fb01f47a5813b08c603aca39407d9daa07d203cc06700f20e2c9d6848100fa037475884f2871701e4033807d0b2e0e2c2648f40871711dc18dc8410f3a1dec09d810d0ead0bd609d800480fb165c11140798b2e019ca428d8d00f2485c9ac856d08b612047ea81f51dd601f424a92252546196c3ca879b101e2174a36843f244e3e040718fa506460a0203ed2170ad2363402283ab074a006c02d805f289202945b08c132dc901e62cb8067290a04742f583731f7a01f477593ad01ba116c2408fd50cb639f43ca879b0f2621742d68f5900f20834a408f9280fb165c03394851f7a011408e804d06360bd422d848100fa3f5218dc0330b2e17ac0118f7724ce0794925879b0f32058c0c687c910b63e9492f86e904ca0c6a17ac067243e165ca4282f502c606347d292a50dd21e6c42e87c908920c647ea82e925a24f1c20342f580ce0e2c2b4921f0b2e52147de8045023a17ac17a8495278e013401981e524961e54040801b01121e943ae8f63044248ac11d820b1eb10bd60268597023a4b447ea8de100fb196c24b843b0f2a4a8a033c11d07ae0f448d783d522f2019c8e180c71e8a00cc03e8141223a0a2471e92a50dd21e6c42e828521be197438f84bb2379031e26193ac80fb04741eb83d522f2019c2cb807d18ba463a03eccd1203e470c2df935908b612148dd865b006607943ab879500160124407935d0755019e08e83d507ae45e47ed807d275a3d1409d91c308ee019a03ec11d07ae470c22d811d07ae3f6c1ea917907a246bc063813b1e8a037428e8d8300ee01f420780510e0a100cba190be818f04741eb8fdb006e0f448d7859700ce03740f2879d0ef600140b18d8280cf165c033800b28e5019e08e83d707a23d1403383d522f201142cb862d006e3af476085eb03ca379c3ce879b0ef62174002867d0abe058c32c86570d460294044905b16c6358c30a826310bd019e01b811d07ae0f448d786e90dc2452c420879d0ef604dc341800d0016039c07490df0d2e00140b187911e8a21043ce876b0f2a1e948a580371d7a3b0411b905b1ac6107c85f823f05ea1f0c03380c703351a5e09e828322391a0e92a810f1e8a058c3c8443b8eba203c1cb83b1087519ce293851f132d112623093fa84471244420411d88924664111916107be46848b0811d22c23f1423a93de8cdb04346f3411d9d12010c0c5839b068204721cdc0f1146a35ca111c4492332088c7e29359090a467424391a1234a116c1cd8f310987037408c8d8287371b9c6324223889246649ac8223098646840b191a5006e116c37388410f2a1e743cd875d0ef621740878005247a157c005813b0ac612d4798839b01ba14748c244c382c612040c691a5233a130c89d42238892466411187911e61088e2cb935908b604ec111862d8186163e6f3800b19e1088e09d8449234a165c9ac845b008a3a1c74580a501020224420881520a21e543ce879b0f3246742f687a50ef6217442d84810446088400291a10476143c0b4923d0c0a157c89d86c70d0618bc39c861506760cb41d3885e88934e942249358899312049ac44918f3621743ce80370cb6205c533444987a24e941ee91a1234a12048ce865b090e3f1422d80372eae210221ac07b2d110f8e2c783b887c30f6c548415d8e4e05721dbc01508910ebe34b8a1e869b01ec754434980f638c20c2c3530309055e0ab88f2837f06fc4aa408d80b20232194c0fb29c10bb61bf9270856b060403d91cc836306c4a83429f802a59b2120c2ed053d07364a08bca8247073409141c58b363682090c15f0db622f2057c185015e05b415a812100322e0c9988bb10142565c61f8ac1029628b400c8c43038a27341208c3908124e343fe878321ee2e4c61d42418ec608e20e2cc3f01422b040a58a2d0372026429c80191886185447f8c470e6612a43618c03069a090461c8c1324165a2412681c4848310243c541c597a60d245168c450d0e23e444582410f6e509a057c12102da075415a8185145a006499880a115822ec40dc8895188e12a4601834d297a0e3c0af927f0e422f0433980ae82db06140b68c47038a1b3c090801918c228b46b3955e838b06140908019266202845608c3f029631842778c430e7e0ad45168d9724da040ca1c829482db06141948c030dbe0484516801918c20714621873f056a4cc40508ac10a0e2ec46cb854b0c0620e43c187f907c6) (q (ReplayFast.packedGroup 6 0x1d54af8849f865a02ba150c0af05422cd4b38964a85430a840578b352ce2280a150c0af065a127c131896d015e4ac41508950893f130c057849f13e22d5459a8b58898759c4057449fa85602ba1b4c07b128210d406b836889370c8ca95438f864634d4a95858704f653cc9a5829285d7510c091417f8032048cadb833b294a1c6c3808d350f6a10ac6b989c513720a2c10a82b90501048e03d87472e46192a069c17f1e1a034c091870d26be00644d08c9b080a127c06785190ee62b4c3e9937311c630ea0bfc49b1e11034e63a81231936101464a85031e1214cc2948f0d19361cd463a85030e1a00644d09059039230ec2a592ab107a0c341888773182a034c090838f05fe2a945cc4123824610142928ad309363c2428b8c930296127c60984211342325c06795e90ee21dcc61d87830fa60bac0bf813d1485127e6498c7519064a0c1d88f02893731d49ac84c31dfd048e63a849b26b23bfc64a812308660dc424f84c387be3c3224fc07b093610144d080cf0ee620f43a381c91226152c39d8743193230ec325971d1a15048e03d8c9518ea126c48980d90956127c64984eb1e1214aca2481310245127e255849b085231d49ac8eff12263c341ef83d51e123c0c04f8099099a0fb49e0449b9e0a4d6463a8eff07b63c3203ec07d1eed118e32691d288ab52acb9c407d80fa115a225c47308ea115a1f0c3e123360f4c8d8441f8af64cd470f41f38c3e4fe4aca40c5818a3e9420f93011f3103167d38455018a3b8422b86a72942156a062c5c3083e3e647d39463275a15ac22b844b1f361a9c06284811f42159c24b8c7f0dae31da062c457083e3e640f98fa71f461c0c37380c519720f5c7ce8e1324ca5a749b38d111569115631b8f688897107c7cc81f30a3911261ed86352de911063d291f9276510ee2608964883f01ec7d38bc7198219bc1ef83d507b63e8422d8fa31f3a0e647cf41f383e63e647d3841f1dc2037448a8f9e883f08e40f98f991f4e165406189151f3e58847cd8db924fa3e720f9c1f326023e920f9c07b128207cc770809901ae007c1b4c0db06d2394a0f9c41f1f3e07cc7b48fa70c9200cc2b085bc883f07cc0618fa701ba3b84aa593f51f361e6474e885b1f3a51e47b441f380f600647d381f31f3a0f447cf80dd1ed218dc24f41f3818607cc74e80dd1f36552c77041f38132027c0f99539078d07ce7d38f9f07ba02d420f80b51f4e3e7c31a80990142006421d8ee124ba304c0f98b3b13ee2a5c5b481730f061f3c0a087d883e701ec7708f690aae07cc7c2443b80f6250400f80db1ca60834b40441f80f602644a0841f1dc2007c06d8e5301ee2e6a20fc5431ea5107698f80ae87c7551c1f1426fa8ea0fa425a920483b319740ec826e8613089c8e5825503f21c7448b830882df514c0b7887d02061ef4b90829087cb0cac91a43b383f223ea1d5cd3513710e9620e8bf914d90e762cb859121890dc6427843286a31e6c42e8a66869f00cc5c8434b88b6157a17ac59b00d5090e3d4895d128d04261db8fc280f70d441a580af1bf601ec6b4859b0212377c1a7834b08ee090c6f988410f3a1e6c248877b10ba37bc5ed8ddd01d2518492a86a11a5a084c173424380f635a42cd8037249e1e6c248885d1bde36f45ed8ddc82130b1417a8df3073a160c121810903d60dc21cec2c528d50dc6422821485eb170c16294710212170c16281eb042e160a121c07b04850bae3a0970c853331ec63a84b9147d09c66c388a6840f1ba4103423f8032179407e42239e5a116c1118ee6840f0bac10342239ab60f6c1ea8f3f07323cd2110c04d0b5a532a047c187011613343528399011e15ec58b42078f8e09c2075c0eb0881079e0de8e7083b3038c01641a58dd63f720b3c371034905961ea8b40826f141457b411d85ae228a076c34f0d3a224a03ec07d2de23daa03ecf7908ae01f47ba86e711ee1a9c2b8856b01da0f741eb8f711ede01149ac808b24ca493468e848d08960f947b6802d009236dc90440ed88ae1a9c7bc85c300fa3dd437380c59902137c63f407da6b2115c7bc85c30d4e01f47b8864d0c6a2d3480e8cb480fb115c2408f730cb61a9c22d85890cf635a4438879f03ea4fd476e40798b2e079a034c39d0ac648f2033c13b009a165c3ab402f801200bc08e83d500f2010c7da917f007a019c896859703d21e6442d85eb24be1ba43cd885d0f3a1dec79484770276001409b8165244e157c0b386590cae1a8c7948e4f1c96165c84b86330cda03144244067801200bc2cb811d07aa01e40218fb503d21e743bd917f007a3ca47278e4b07ae0c3411b90972086358c11f847724aa04ec002813701ce19b40dd88cc801304741ea807922fe04741ea807907a2019c0048fb500d23ca423b807d02c64a943ce877b05e901f608e83d500ce01e41e880091f6a01a423b8f290b2e21043ce877b00fa030c040c13b0cd901f608e83d500f200247da806707a245ac03484771f6a3ca403e88410f2a1e9405280810112410c20f82e91ac60214043879910b61e743bd87e701da165c2f5848f027604dc92a8005021a039c07490d111de242c0ec8207036a06dc11083bb098a14bc19d823884430f946e3842f0f8618bc9668604840f3ca47da82af076643fa0ecc48f1ae6153ca0681d91ff901f642087950f4a029404080892086) (ReplayFast.packedGroup 6 0x71c72241598da2359a094c9951789018e03d838a8027004c011858280430a8409486210042018c3028c57003201da031c07b054204a4310802116824e2c0ac8ecf23d20ce48f980630c9650942e992d880c704a40ac82a10042028c648938b00c61c4c3a98bab076e331a0accb41041e0a84094862100c61b5c32541298c6600840509736824f16448bd4123844e08e2031cb4105c600845a082a125821962010c06300420b745ee402183fe018c0ac8123003218cc094866b054206441548345061606e40a482bd17aa2fd45f9812717d61b14010853b0d0a1f543e6819b28ba1ef499342bd83fe18cc091801902520564031819105520c2c0dc866b16820a8482e81f72692183c15e87bd0f7e1f341788c4f06ba0b14431866c85e30d141788c511892312c362853d0d0a221a178c2cd2c3d0af609182a1168207dc9a4872329e2087c1548633003204a40ac806303fe0644185814905e209b416a82bc861719ac5a082a115d62b0c5778aad15da2b940e1905d059a587c29d868515c2508c3e642a9832207fc0918b4105420aa40fb94f1044e309425a8c208553018c0918b4105420a8c5e6419180c6048c5a082a103220a8c5a082a10b5a2f320c8c34d0c6607fc154806302b2048c00c81290cd62d0415081911586070c1ae8aad0f9a07dc8ba87bd06ee53c20c8c34d0c6607fc154806302b2048c0c8830a869b018c0948b41054216b45fa430b80c618cc5a082a10b5a2f520c8c14916820a8478c87d50f9a1e243de878f26ca087c984931f29e21c8c38a862903ee2fcc5f484bd17de173c5f681912b650aa65a082a1058a547488141ff80c6048c00c8633025219ac5a082a113b629645178a1714ba0d0c82e81f705ba2944a788a4d0a7a184c10f822714461b149b287bd0f7e1f344438f190d0a0b14a8e8a5280c718cc091806313b619240948a5d145e006452c81590cd62d0415082a3144607fc52682e3069a57ac3ea87cd0f121ef49b2821f1c220a940ea8a5683ff006452c82970d0e22fc0ff87cd2bd50a8e191830883ff1ef41509365043e4c2498f8a510c1e5682031c633186e0a841548229043e2d0409182c7003218cc094866b038605641ae87d10f6607fc3e687bd00c64e2c171868303aa16f4175934903d607e4151826d0522046c2998da3077e12e427842eb803218aca72964f004a085a154c2c70246006431981290cd6070c0ac835d0fa21ecc15094f103d60a8c1368b4103f24c7c38e80b3024a1a04031938b013e026417186b7052216ec08d8b88854b0b8c26f41ffa716089c9a294f10e3a07ac0fc82a304da245c1854159824618cc5a082a1061a0c246ab4063858e070c09180190c6604a433582a106ba1f343de8063279653c49a4821f044e183c0ac8687190207fc55b95a115c107fe9b28c1082b32bb466e93651849018e1638123003218cc094866b03860d743e887b30faa1e240f587b105462bb466e826d00f60a8405980191682159c6128e1119aa0754341820d00c504a6091863316820a849c582eb1aae07fcb6f856f043e07ac0fc8fc3068e04a44ed8ac30f622bb2094c29714b6006434d8a59145e293451186492bd61a1c0a487d10faa1f3415487b30f121ef408f8129054a05ac99e8a5304da040c52a844f02b11a6e14b8a5b003206e40928c370f621a6c61286a382920aa234dd5eb0d450aa63e887cd0f661ef45bf82a883ff18cc1508b4102460bac6ab833b0ade07dc1a38a5b179a2ab45ea8bf3037a587c3ea87891b3a139c38141238c665cdc5a082a12716188435e86c703fe139c35781f702462d747679297293606a40d7802b00f6174c2ec864727561a6c78396968d5f2d043618753054207fc27386210d5e1b0c3a982a10d7a188403d82a124e635cc9a596cc8d5f192c1078a0f23d107fe36386af16820a8436184210db607dc76781fe8b5b0b54a8e41ff85422d045ae81af271616b42ec81fe8db71b6c31986bd1aae090c3578a5b0dc2276c51788b114451b863198c370c661abc52d86db0d8e1b0c21086bd1aae090c1a1961f0faa26745ee8c11159e31cc09281490a7a02ac0cd46db8d5e31fa36bc7532d711b1e15086210c9e1d4c361c6af2d711af651d82a08d5f2d0496082a085d70cac184412383ee3b3c9c5862105d6048c2ec869a8c9306f451742dd96820a8416e81f70d26218c9ad866d0c9118ce150858505422d0416f8632861302cc9c583088d472fc43d88cd88d0701ec150864901662d043418a3d0d2f08a49c58e532c9e027c2c146839682192415084df80f602cc12a81f9263e4e2c04c809f1f86273ca69434d854219245a084df06da07543368a5b069a4c7c39195be869b01ec26f82a1168219240ea80b3271608a41a68a3d1ca50d361508b4124ea027c11b821503f233bc1a6828a8cdb02cc9c593b903ee4f5c11493491ca6593a26fc2a10c9202cc5a0938b09be4ee482e81f710c64f5c11484291ca649d226fca3f0c92137c1638bdc89bf137c150465981421926b9b8b41054218ce48c898d065a477c9a582948c5b07dc9dc822904fd18166c98b410b7f43ec10a45bd98462ba49b28cd68b5b0df44264583ae8a49e22b3c3230f5d156e2cf92ea8a83141c2a045438d224f9a26fc585186d0a8605782a109be5b04057967116a9137e05784df166a517a26fc0af0542)))) (q (q (ReplayFast.packedGroup 6 0x23c0368395040e35dc23b853b0a6e21043ca879d0fce208c1bd89b9101234da1bdc08b01121faa103d40f021f01b41ca8e550b26390c3ec87df101e21a40878e4d1c41043e1ca806d0fb2390c3ef88130fea39540ca82371ba2389471a808b108634dc0198078811f0e540368e550b2614e40c5818d1aee388423b86e9011e390c1bd891a811f0e54036818d1c42062c6bb8e5502c611dc0878dd1040e3804051809b014225040be8187032a023c07f8e35005a389427280030fe636b471787e91005043e374853d0a7200dc9818d550f2a1e743cd8e430fce1dec42e8c2f021e489c71a800d250d0e56b78806c87130eec3f89552832b01b40ca838908e6250a1c4c19508b64d620cac39500da0e244a187e112061f7c40c879f26b2121c42081948fc30e541c484c912850e261ca806d1266164c01d87e107121f963f2879f26051f863f0890307aa24c426686a50af64a2cb3481948fc300ec405439580da24cc49a87ff103a250c1c0c3df072a20bc3f08380903b24d43ff893300da1b9c90b859f126e1a9c29d8537097e208440e885110d6480a1dac3b51081209e2428da2902f1e7c420480b80f21f7a401c53d0a7626123ffc46f00d91ff629d85370d4e214c6d447f9890a398a3f7c06d0fde3b44239853b0a6e4f543ed87e10eba20840b484bf1ab21aacb9d8e1a8fef11cc03647ef88e61bb23f5cdd11c4a38d2376c53b0a6e1bb218dc58d0635163e09d858e8fb3118472147cfa7aa48fc6d446eda5324f52248c59b09211afe3ce843d9062144a1dac79f10650e5e58c8b3880db3b6c0368dfc82d314f429d96ca80db23f40b48e5b076a1e543f383bb1d2e01b42cb83971cee0fb4010928307be3b342668cc11d750eee1ea880a876b01b401990e882d301b401985970d7e23f49808ed70a7a14e429d875d0fce203c9198e771d3a3a5c9ac85eb10160eec22d83d7001a3b3421e84811d7501b66ae88fd076a396c9d680c700da05a471586ed1d2e1f3c76683d70fb11f3e0fa88fc8ddb23f406e87cf2a6d05a601b845b0b2e14e429b81e90f2a1e7440788312daa3aec2408ecd0dda05a428943b5807a23f406e88b306fe0ed474b808b2a6e1f641ef8ecd138a023c22b8ebb0eb611a43ca880f2da91f660108dfc876b14f429c85eb07aa0ed43f787f6872f00ec29e853b009a079468983968fa718dca0c47cf91fa4c0476b8e9d1cee06246fe84570c6e3222328cb63138518a62de86290c26560c32846298a32134448486288e7301740fe87388e3f1b9c237871e870b01341c247c7805e46d23dfc4e905211c7638e83ef138d064662f8d03032233923dcc9d32bca36d2068c1c701a11ede3a9864a8e1b5584465823b026d1a5e29990748b0b15143468dca8adf361c32744df800651da226c12d1f850e962b78a9d067602cc05081d5112a19e437c8fc301ee0a4a09bc137168901ce05981f7269253fc391807285d703dc1484137973216141a98137061a0c240508ab90ade026404f957906d2083c3b8425581664d24175825480e701c403996fe826f2e64059858500321e3c050844d2dbe15bc19d81eb068e027c09b81d50cf2525a09bc353074a2aec6808bab2bd61f5441f84df026e2fdc3d88cfc826f12f409b892c89bf29a44ee85051259113600c8c970b0a2e6426f878f089a290c1638bde889b02841a98abb0546113434b8c74889b028422646978e8257ac3ea87cf107e21b44968af519fe30a461344df81420a8c3c7801909be31d434b957b14d51a5e1a983a50d2e29bc4ee8a250c06568a34bc1c32bd61f3c4368ad30e1a305464d850f1a0d137e05981d505c6137c34b87af81ee0c2c14847a98e664f6a331c6610cc51e4600c80250aae179237bc0b32d6608cc9a4912b044e1bdc62a4585987616145cc478f816607dc16a802b26920954012964e8f1b0b144f9951d07491e2e4228055042d0e6610c909d043901ee03d839883eb01ec0fa423f80f608fa047c07b011d0e6e03d839a8f0b01ec3f5478180f64a823bfc07b2aed1df603d96f884b301ec12c477380f622423b8c07b16c113ce03d84f28edb01ec46c449d80f612723b1c07b1391138e03d84e28aaf01ec2ab45b780f616da33cc07b0cf1189603d862481fb01ec07e475180f63c1a39dc07b17810ace03d82b28e7301ec655473180f649ea0bcc07b02f11cb603d95508e4f01ec664472580f652fa390c07b2dd51c5e03d94488e1f01ec9bc428f80f60a3a380c07b2ca11be603d87b88def01eca9346eb80f65bda07bc07b01ed1b8603d936882f701ec0bd46db80f620d22f8c07b0be11b5e03d96408ca301ec32846c780f65c72361c07b0ded1af603d96528d6f01ecaae46af80f6522a34dc07b2cc11a0e03d95328d0301ec88c466b80f61be2331c07b2a15198603d920e8cb301ec392464980f61c5a001c07b000518ce03d876c8c5301ec73c461380f6395a302c07b1c39173e03d88c88b7b01ec72845bb80f619822d6c07b1c7d159e03d8da689e301ec97444e980f6198a07cc07b01f10e2e03d8d6e86ef01ec6a4434d80f634e21a2c07b1d490c2e03d8cc285e301ec39641b580f606d216ed3e7088a57ca15ec64d0bba2cca154c07b02ee5c2c0c08002854313a4a1688d319f2141c67b41ff837602ac378878d068a2de20dccf6d1eee3b741ce8d2a8323) (ReplayFast.packedGroup 6 0x28540338f95296e4402033c1831f0e3c5403390f483070f5433784751f1503c600c84e52d6617742ec96a70422174c92692830c1a1b6c2bd84cd04b2383c2d8405980b21ce2042c0af1275001e00c80071212001c00c934b000e17742ec96a70422174c00c88b3010a022412c818308ce20140788883030602242ec80191166022cae580852616001c2ee96a70422174c22d83af0c664c04b24836d07a50ebe22d808501124c2c2ee85d92d4e0844ad383af033e1b2ca54930107a702bc21295a50282291a0c1c5d9003222cc045808701e21774b5385d3030615ec33491f1281e067c1e987150c8a154496143d39106177400c92b910ce4b0a0c1c855299103c600385dd0bb25a9c10880f10342060c1e9808904b2595c91843d380324d2a0c1c00700322422078c007008617742ec96a70422174c00c88b30306069c0d480f1010e1df48c8802d1a224a0424d86f88307010c00c88b30cc2060c04280890b7a04cc12c41838cc239ec82f802d036a48c407a85ad017e128a003c0430bba1764b538019116606240c081770cc20f4c003809b1af208e407a9387030608ac1ec43d3831658f435443bf80421fea1dac12312c90ac615882b904290e5605480d0871312f45104381803222cc59041ff842e087402a974c806300c40ff42c980620b221bdc0310de10906018824086ef00c4a2e433f8062211a0cdc03103350cf60188764866f282410a431b880a118a16ec03b006e3daa15ac2b5216e545c86042b5856a424c1ee9094856b0f6c95a41799ed63dbc1ea8f7880eb01d45eb4117852a0a348f9811702f213a412d91cb00ba07dc5064075867e149403a973100ea0ad42929586856b1494b5a807585c601d2159c6610411063e5be8e3680eb01d408ec33d0856529203ac33d171e0a4c9308673030e149c5eb807501420cdc29286df02c629946ba833f0856026c11c91c10b42063c159948f0da21e049bd96e902390ace19b807505ce2f5a08ed611116608ec11593cb0b0e10bc2d185c1023a232cacd8f571dce1bfcb0c418f8aea4544173411d9ee25d2485c4075867a028445982b5023a01d414a8085067a062cb85939100b209fa03ac11d056a02140d081a9067a028445980750316044c14291f3272202e4159407585ae047415a8085034206a419e80a1116614941498075031e0ac413a851f0a4e00b402d9572823b0ad40d781a103520cf419b852500860a4cab2818f052a19cc08e852711b90ad605088b30136028c9308e9b0e2d081e1df8cb315b2143464a41ed8e2e14ba0cac717121105a62d984dd0a69043ead59500802f03d40218d05002e05dc0c0971122a604c40da40eb87fa49cc8c840d580be0074021817703021c3a047c1ed27b101a6414871300d101b6b7788110a9e1534001868080d31c4416e40398a9a0bc2018c039008a5b5c01c8045071a00e4018848100d2023c036882510b1023e03680390062120403487fd0d4e023c01c8031090206540368e9d01aa35346a182b51ab1035601c855d0329023e0ca806d0a7214dc69e8e691ce6037437382b51cba54dc2af8163087a21ba034c069032a00e4980806d0a7214dc7688d8f1d821b9c15a8e8b1d3a39bc0478d5301ba54dc0b186bf1081023e29d853702761f740b4403180d200e4980806d0a72023c06a8d8f1d6600c409d80ea81ab01a403688591036203c3ef831b1b09023e034848d032a023c0fa8d46811f065403687df101e21a40fa806d0cb601a401c93011aa6303c6914069832a00e4063930100da01a4047810f1da211843ef80d51031043e034803900da368c22d9138811f01b432d80391aa6356423086a70fbe203c4349485293a3532034c03900d21d7441381950072031c980806d0a76351c75b8eb328ea399474e94851b4639fc756845b056901a601c8195018e4c043ca80691a8e4fd47594069904e00e6036808f007236543fb80398cde043c047806d0a7214dc72a8e470dce0ad471a80390f2a20b42898163121e21046bb403980da39540478e47056a38d4373810f0a7214dc01c851302c6243c6bb8069102e21c201cc06d1caa00e441980d58f3e4a92034c06d0eba065472a808f1c8e0ad471a86e7007214f429c85371aee01a471783ed0926338c670870919c901a629e853b009a01a201cc10f1166023c03685390a6e00e472a8e471a6e1b9c10382b51c6a54dc0b180d50a260ed46bb42b587ae37d206ac5390a6e058c0bb81810a260ddc41687e7101e0dec3ef80d51c85081e01c808f0fc100e60368473007107b60298051056900e608788b3011e07b47638d4d0072362401d83891d06022c48781770302044c1c54039811e3b1c0ca806d00720e24741808b293239a43e78ec119f636fc401875d0fb6136a0f6c19500da081c6ac803b0dda3b443f78e7303da51641e98e90840f0e04036410f811e043c10383950329043e08787d91aee1fa472a806d011e391c37385930cfa21c43cf8e55254a01b233ec67d0abe19743558df88fd3023c3ec87e19b2a01b23ecc06d07774d5ca62439581ba34bc1ca8020821f040c04781950a7a14dc59b8493021e32521cacd4d07be3562103c19501ba34da087c4231905023e0ca806d0a7214ec29b8395021e081c6bb8477011e037469b813b077629a453b844514e10eee29e85390846298428a8a5e811f)) (q (ReplayFast.packedGroup 6 0x1b1c1a68493091e1b4c58881ec80cf1d342608dcb00c21c6c36b405b8032016c6b9801d06720eb4a379395293d016e02d874d01a61ad402d874d01a6599c1788067046e4d6400c88b3080a001c2e885d728ee48543698dcb04664d7c29482c505c22cdc10d89b080cf016c3a680d32cce0064459810d11da019c088c605052504363a6805b2cce192a02dc05f0032242402d87170e9a05ec02b806126b2130498782d711660dc4214869f07460a4c30281530e9607348f785a0820300f4b4240d38e361a442db408d91aa47ba033c69305ae372a028c051080500c65cf8395134d001e033801900621d4c00380f1035900c601885dd2d71019e01880210062177480b85dd0bb2485c01896b90ea6116c00c96b924a6360c51f9459252101361d4960502620652018c0310bba2ff42ec9217009a01d42ee8031258604342e980191166026c0518d7900ce0e3c19c81192c1e0a4ca3e860480cf177401892c30bb2485c03387130c8e4bf49f382b507c249c2026d6c10bba00c4ab385d30bb2485c00c88b3071e447c0df92c308b6043403386ad2ea202343ea804d24e64d2c06984470b0d034e76796a703ee2854212408d803222cc4e0835f058a05fc1e1404da23e1e243ba808d182e013460e408d8a0a0f744d3936f173d01365c58389146100c62ec921700321d4c0469253009a148422d810d00ce174c4598031047234d406989c50d7a161a018c5d9242e00643a9808d24a600c46b9810d02020a2400341018ea61892018c5d9242e4d7c00c8753011a494c4849477009a1454941852108b6043403385d311662ebc2c384f301a65244250928b006205e2069c237045e4ac41e194de80634f1c22d864f080a006445986d5222e129c08f81af238256947d889d70276278c4a780311481023600c87530bb2485c086864f26be01342a7840500ce174c45987cb011a24246b9947700ee56e49e3843d0b0e040425195b3023e069c0d78fb10e760444a489283283a4b1452189a11732034c569951f027e0dec0a48c14822317a490b80191ae656e416e890900ee22cc317860d2dce14c436f865105ba290cba8861d2521040600c88b30b0e35cc03d86130da613441788d41046212741159606811b22cc0be818d29762fec051809b0c921c5c39393c1011a3b3c314404d8ea6019c2ec80192d924c3c21092171212360ca3b804d21324c84860404d9afa01341ef90ab0cde243c5b5404d9dfe42448478597121e0134948875681db0b7c05740678202019c21c811120b2028c2ee8d8701da00742c180ae81db028c04d8019116600b482c94bb031a01d42ec9217041e174c16a8259052609f46c0848f0b0e4b7c0768ecf26be1c8212cc5dd1b0e045eb4c80ae8223176490b810100ce10e42ee8d870ba600646b9811105aa0a4c11c80191166360458a848f0a661d4c34f86052a56161a088c067041e08dc94b849e8203019c21c8019138a03c61448d3480cf04042ee80670ade1d4c6c392f527fa001c2ec92170872174c0788111052a0a4411b85fb2b5d04469cf8f01297504062ee80670ade1d4c6c392f5000e176490b8439091e03c66c9853280cf17746c38019116605fc32380070bba361c3df8066800f006400340ed82224902033c43901e203b432385d9242e17746c385d3003222cc2c38067116605f40c3818b2976028c04d85f704560bc427985ef042a1cec38b970105620402078c6470bb217746c385d3003222cc2dd858701e205f40c68187031652ec2fb822b05e213cc19b873a81e317746c3864701da03c400c88b30ba617642dd8587242e019e08b85fb0da614bc9af84f300ce085208bc0191212022411b85f7045629e44e282f1042a0cdc10540f1803222cc0bf40ed8c8e176490b85dd1b0e00640fa808b042a1394078935f07e2045c26693d3185e16eca5d82591ae64e7c0768458822f4d7c10a808b09a60bc400c89110bb2485c2e988b3077a08e496f86bd09d2578408b8ba8877b4d7c00c84e51166063411b8259077a123c2954439a60210e410785dd1b0e0b7c231849308ce022ca6a80ae88cf17746c380190f962ff43a9935f261e15544848d73033a067ca3b84e288c70a241428b9b1a6a0064459934b2e160aa4b1e811302ee0464961813109c510e600c8439000f001c260808f811e360a21ec57b0cc910e6249843900321d4c9af96c9261e03c46c184c0887317745fe43fd84720ce46c1410d8bba1c54322861f02190fe6019911287c3022c29783c507f21c5a088c5d90ba6006445986d3022214a21e9c03707a50f6679f86e71e790f4e420879d0ef61e54407892f123613ec91443af80a205ea0c1d045208211ac7af410d8ade193caff9270820b0f8454940f180ce5acc00385dd0bb25a9c10880f1006604142cb81e50f3a1dec3b581830282185c690810d178e52dc1ef8fba821b455c7d584710219060e019859703ca1e743b581831f0e255c87a41838066165c0f2879d0fc62f1c6e983df1f21041608294930cde4402082c033020a3edc8ad87670871041633794b708da3f72078c0f11dda52dc79540f181e23c5c78a847b1dbd03c60788bc7296e3ba2078cf271dc611c409e84931485019e2ee85d92d4e10a41b6801900ce07dc08240678bba1764b53842906da006427280212d66191c6c380070422174c105927301e2) (q (ReplayFast.packedGroup 6 0x1824077843e85430adc07786090521082602e841e83631a840d880ef00ba18240d7819f034e0a4414a82b701ee2f6419c83230676260448586550cce41b42998209137a1384150420981d614cc01b84e1054251a489041b181de017430485b5036250ec10441b181de18240d7819f000e06c421e81f7052203dc21fceab130110f630480ef033e069c2da843c836303bc30485b5087e4c042ed80ef00ba18240d7819f03ee3ec434688ef2db206c221fc19f034e10f6a1d85ac887302b499b441f800e4cdc30480ac82db16d41c440ef80ba05b499b8609015a010c077805d0c1205b499b915f25b617920b6c05d01de076c0b68043005905b6693816d01de017430481af033e069c2da8349083e10f421c85ac887b022c003805d0c12076c9848fc3004210b44f24439856e07dc057926f06da592220fc921110505b610886090b6a3bec0198af90b3e2ac43fc838920f6121c83986a10b3641d40f2946502d9100e93583650e2a37021fad08120fa0f5484540698a2a01a21f8c5730ad60e221f0d5ad0cd90f5e3a28a0487a7163435385c72b1600640618cb504d659cc0c243bd9872102c4c743afa16a1f1c01043a3a1f647cc12d4101919e2d4c0808b66872f518c2b48676871f24a425f43898bc6001c2ef422f846208ba1bdc04513110dae8d691a908c246ca0d2c1a50dce0f4c8a441a5818a1ba40d242c1a28a1b9c8a042b9910608520d0c2c1233d02b6003801f09820cdc05687130ea616d415c8233000e007c2608337015a1c4c3a985b5057206845fe42b98cfe4b0a0d0c007003e1304b598007003e13048f680ad049e191c970939b272e2ee2056c2b9034202b411b828c834300649858239034206bc3c242b9852202b60038621015a0ae41b5801d2d5213021b5c4e914760a0215cc0070b3102b600385990982001c19b86210ab60adc15c82f104ea507c056823700865592056c275066e08cc11c84a7050e02b4256433780b65a8a165c4a5094204c4a3b41f58082247a075c2cb1f0e4c0419b81f51f1a0b2c7c38f93099203aa165cf9506d60b2c33743379f220cdc7c38f9507be0daa19bcf91066e3e2c7ca83d706d50cde19b954924c90cde0fa8f8d26023e4c7c8935908ae3e5437380eb088a1aec3538cb90e124b0a0fac1f51f0e4c047c984051f2a0cdc22b41f59ece3e541ed802081d73e540758edf275a07d424640eb9f1e115c1bd8f89295e3a747c585eb26b2116c7c7865b06ea01142c5880f0f2616ac7a895e31106125421f80e301d50dee1bd875d12c10dee42596251ecd0dc6a7f94d4866f1aec19b436b80423d9a19bc5c30d4e3e3431a864d19690b2e22d935908b63e1c674847907aa0f6c7c5807b1f190ac6064955a851f0c4496342598c06008212bc04306164642118ca13059a0b2a117ca291819086e8d886e92365081600382c5040a0ce410d822f003e559426042058bae001c1628019116608141188585164108c63a68e3700b64ff2102c5d70e9a08bc1628007003e13042da801911660814ac685fd04560ce41478586845f001c00f82c521f6130210dc2c5065e223a097c1fd025d07b6003864c839b304c56841bf872e25c2035c58d00d506b6353803710824e143cd856310ba303a0b6c46525f104360038218810f037c00c8025010e05fc2f28afb023e10a4315816d023e037c00c8025010e05fc2f28afb01422aec4e684050c1e170c08696c32c5e5c542969322821b0064012808702fe179438a87230d72047c21483f30c56037c00c8025010e05fc2f28afb01422aec04c809f11322734202860f0e460b14a1896c32a7a2ad44448541021905ee4f582c7163d021e08f950f03b6037c04386830cc21a6c095c12b1f85021e0bd80250aae578c08f8723010e027c96d92fc82f7047ca8780190bca16bc70292da823f009400c811f03aa108c38a8019014205ecb59819519da1bdc2aa4195804a05fe2ab821482f7026404f80d903aa108c3918025003205fc96d8cbf0bca3aac41d9431042a08ec0fc817b06163f0a0bfc0d9084602840ea8715004a00642ab879111321514676813f047605ec144806306d654ec51d8325165a5a920bdc1d502f604dc375940c82f7116c3708fd8827f01bc098844c823f591cb1c855725b5043665785c30c7e073c6338603154610ac5e141018a062d9206ac90900a60eba02dc05b000e43cc171805b8202016c3a68019116615e46cf85d70c8a035499a841f15fa04342f885f507e24b7c34991cb2e110436201870523cd03560808d9f0852191400c8d9f0e9a50d434980d50c1a4a0c2fe89992a6e1302080c3ad05c20b5c3a68019116617442eb93010c8a0d3435886c70daa1b4c080810d023e0ce411b825725e1047e11c875105250436021828900c64d44089823921f632449bd4101803222cc363834d05c20b5c0808043051204644c44101803222cc2eb85d10da61d3424986bd23de17dc12b94bb25e103562eb801911661a3475786930d6257041178b0081a70804a6740678d265c2202dc01900b6023c02180d3000e191403380d501e303c405240d581a6006402d85d1116606040bb80d50c920fd4185968681a71d3400c805b0d6a22cc34780d301aa242202dc57900b6006408093c508422e32080c57900b61d3400c88b306e210a421b945507ea175c980810100ce) (ReplayFast.packedGroup 6 0x42422d93ad2d050786004808b2a6e007c02b820d29aa033405741dd901e04220c1c45b275a060a0bac23717510426a3681ef092a1314b83867680af036c012808b28f60a8421a8290809f09ac134823b030900266c1801f007a01c406e80570c4e3a4c004838d242e15c4084400981ba00940278009212e42d44df90ac80130374012803d004200241d7405781ba0094027801f007a596c02b8127875e002401093f318e5002600491a3079a45f202bc0dd2cb6009400c803d071a0ebc5e283c1262215645b684810e2a26dc01080af00124d241069122809f360c027801f00ae049c0ba81dd137e42620eec01f009e015c093817501ba00841e689e5041a402c2d5863082eb03740028175222243e422d8a95081d05d606e820d019a02bca788013046e4512093c05701ba466c02b801f009e049c106910e824f007c03880d70b86085c06690af0c7602bc11d912b22c640541f1918680af037406b8019009e007c02b81270c6a31f44f283db18c6083406680af29e2004c11b9126824f01c4884915d000a083406687d3004202bc895896280af036c06e801f00e2035c00c804f024e0014010863713ca0f544918fc3041a03e418580f7200a459c7d790cf0b5600dc800404f803e013c02b8d830032035c03880dd01b6485c2b88127000a3f0c04c830b01ee50ac1b48291015e08dc5d9412787a236aa02bc057009e049c00c80dd2cb605d48c690a3232a2f1431d86a7021632d20bac5a9007a0e3406e85910b86007c0328175041a03340ee80052372406405786a704761e820eec019178a0f9c0858b6d1482323425a8c8482eb00640ba9079224a1aec8f28cb4824f2424a91404f8b86007c0ee81e1072e26e40449187221e414c106837b215e4054144804f047a3f1c01b8126872f170c06e919b230e443c85791a70c7616a410683d283c300f41cb838d242e15a42b894d903c242bc119851d01ba5d0c45641dd83ba015e28e92170ae200f41c6839700ae0374749810883c3015c01e8a79011214440528e93076d077600f803d03c2077404480a5046e036c21a82a10525078600f803d1b06035c06e80db01320e3490b845b0ae210d41508e5301f2078488491051bc603aa0f0c1e1041a2dec67387950f2e11043af901313fe403a207c47501d50fde58482cd13c10fcea2c8efe874b10e4260437d8be617dc1a6435184861c344ba835106fa2a2c54b826512b50df6286935486a3259c5948265165d0c6eac083232c7505ee0bd8b28861350bc7db847723010be694290c285a30334546801305a10bb687b83a485a302cc56082c500322b6c47a95eb0fa21ecc46882d1046e027c04c8233239653c439181eb03ee2aac345943115a90b4604c83690aad004e186830907860b8c4e6879100260da43b842aba86e1d1419d96d2848b001c1be4225819a0fda073d7551681039620280190c8602d499540cd819a0cb495882df1695033606682df13dd033659a82df018312f45a740418c1a17e4396400d801a023c0068041003d003642293ad08b6039c00680dd01c90036066839100320034422840521864c4408592b10e2a03049a480ae81cf4eb4073822527fe0eaa112d3ad001a103c1d540e7801a21149d6845b063610a4072c0c5251e451c8a19377006e15dc2b19468819b211435d884521de03343c58b4e819b0a5400f93d90083250469a8434801b518c2b580cd00824eb406380dd00ee360c28e94dd00a600341e48d11100e10cc02d92c2819b518c315804107e6007c2cf94f7019a03940629089035a4232072c59f29ee03343918827094214fa020c0410c3e18ac90b859f29ee007c06680c1a51e5cfc65a4041898e01044a094630ad6030402b8397005a39ec28e80b5115a036c2b392648183250494295412e6501460108004802f0d44420400d80ae0142002d0b9002e171400b8f71006e0304838813d0b361aac54090b1052209b423b8deb10820b44a3987950f3a1e6c00680e701ca1e943bd885d0f7600142af867b059e10040de93730aca195c14b87d10faa0be43d9819b20520aac122822481830bb40608f0485db166c00b8f7110821e6c42e803708ee211485a86a7088e157c84186e9216d030600b8f7100d64c0485a406b827611dc0354017802e030485a859121721a9c176906128c221c43cf8ce685db005c85a90b90d4e42dc060828721061ba4b1b8e7c8183030485884612171030685c846f281e42ca00bc0172162030422f845d089a424a060c01721620bb483890b90cb6166c35580c10cf63c1443788450fc61b94849445380c2254a226d47f21650bb617690b9002e42c432d973b1e0a113491390b6889b166c0198e2c8183166c35594670181005e00b90b3216e113483890b908de1aac373855f10de1f8c22c84532125116601d8e6c889b005c85c84532e763c1401990b3216e11bc226909288a71214558444d8fca1b92176c2892105005e24180171562424a00bd0b9090603d4239945905da114c00b8910888f493c3cd885d28c20a0c83044458b660e2221fc03b118910f61638986883f26ac65a826518890bae5ee8be308262f8215bc89f147d0a8672980d701ed06c600a91fd123a06c407580e319e203ac09d866f1e29082611b82948363116c00a897301d63c9407f829081df067c0778609035e0bac15081b10412))))) (q (q (q (ReplayFast.packedGroup 6 0x1794057815b06360eca0adc1db0866037c06c809f1d4e36c40ad806112490fe6368832b0df90c6e1078d6113f208e41f8831b1d3d0fb679788e51e410f9e5198a25061e27721f1c33b2ac9063e322801911661d1c003818f066e1b1c2cc92cf09810f66932818a85df072417743d38e6a140c20642f5816a07543b6408981120f4c8b78faf1e4611dc17a43d3889619ba1d9c12700090e0e516840114410e0620a80192c2106a62cf844481f706a40ce830b01f60a4a090c21f02410dc61ec8f38857b01a49798b37103e31d42f2878d041e114215cc0af16a22ccc5a580bf26863a34963427f83524e020dfc383057102f6b9d8025011e364c6c14089837e0ecc044801f007a211401282132d1e022c05e827f031a4b2a13fc025065a0eaa044c03d037e0ecc0128089000a007c10882130bb609fc97380a529fe272a13fc08f0411022667d802507fa0ecc0df8025108a022411b89b904fe0fc404783892b8e16cc279860b017909fe00f8025011226e41d981bf046e21142ea827f017a0dc42fc8b3d093109fe01284f2837f00948e84105837a13bc308401b8022006c100827e81af339c3ad94511f6901ce06b80db1f8603e403940bd800a04140104095800e02f40df8337012a5aacb2493bc812b02f40df833707e2001c98493f92402025460282891bfd02f605e800723e902f605e82bb000e1d342e885d7243a193c69a82390252186c1c09301249a08d40028af300420404b7288d50a525b1a0dfc283000e0cb40df81f3057a1d3490e42bd9b9e0b9a0f9c007294607ca0dfc019065a0c340038129000a00840df83d3058a001c15e81011b650f4e00396cf05cd0f360108d5720450e2e05e8429066e08e41c58227000e4f2cb53922f05250e2e69a800700320f549a540bd87164f2c19b8007248a4dac5dc80bd017e2ffc53a86212d32006425283cd2ba21aba1e6d0fb11bd0e2e5ff83370c425a64b55964c857716042148075003234d41bd934b04720fac1f887470f6a1f5c7808e9f0e0a4f2c2298292853b0df41f84273a24a1aec5a7426b8b2e471212fccb5059a310a126c0192a3506462879268831744dc96b913d079a44ba080c18900ea04042848b5082032d140c484e70316040408c87072dc9062e5a8818909ee2d249e28b4f00d227bc25a8b4683132a340c4850f16a10626546850b168a2a3427c8b4903120f5c0c041898a0a2a320c0cb4b04d656ea0bbc73504be4fb2097c32304e609345c3812f0086056c66590cc821b143c78c8315274103c6063804301e1031e87d83d505be031c17183d4818f0464063809b07ce0f541e98189128205dc0c081132e160e2c086842f08fa29f2063c3d507a6062c98080c70431062e0c581810aaa4d9c04d83e707aa062411c81912796023c10c83f1046a0a148ec4191831658f40c085550e2a1c4c9b3809b07ce0f4c2028189128206441f183a30539064603a82c502320aec474819087cf0f541e983db81ba155a1eac0a107aa0f4c02d818b26ce10ca1eac18b07aa075cb5a43d5813606040bb81891282062c02182e72de60a1408c970b07b619845838d8b0e264b5498788dc85830b048a343d382320f9c0c4894107a635e40c4894103020f5403743e7aa222ff21f1c1891282010c154943087b706244a08181278e04cc1eac5bd05510f4ea8884aa832306444dd425d866e02ba053c0a7032e4a5412e43cba3a20012129c02d03f249e20aec15d04a50ede36c93ea8767009421941f3800e07ca1d7c01107650e76066940281ab1ddc06a439780760fe2014c029076d0dd60ef877286df2efc1e542f98032504214fc023053d0afe47388d684a7094c3804085942a021215ac55705cd0a96281965c84d701a45a441e1852a010cabc41dd8d2201fa0c1c433000905d69808167004226cc63f4127880a049c0944167a6021aea093d28523a104262cd8597237101b61f6806d085103de30187a880e7007c00482c5004a51ec07b8073013210d207bc2c5004a51ec06d807101ae03dc7e1407381320024162967500e6007c00482c5004a51ec01e8217021e049c74d82bf0e461c4cae180dd0212037498882f8824f037400f8009058a015c0128217021e596c039803d00e2082c2b485a323f6446ca1581e30f2e1d7c50a86a10b96049a084c0af000901ce00f8009058a0094a3d80db01ae01cc2018109054a2852084c2c52ce9015e01e808b2a6e009406b807101ba036c0b3947b042e00b421a8057273618340ba8567025a2ee202bc10f00ae24e48e5405780ae15cc2bd8ea7135e0dba02bc02d078e220494292ef0b71002600f803d0012022ca9b80d700e2037406d8057041a53540b381750472060c14481088307033407c8fc30afe15c435291fb015e0ad4486416781b6077c1504109801254dc045801f00ae0834a6a80dd004a05d40f08005073a059c0848f5d205e3f9c810902b006e530422493830f2a060c0ee902482130e7401e826b1ff23d3c7f58ff50c6a17b401b94c127061e546a88fef101e0f6c08496d71fd909ae1ce85ab06ea5304135879520c6419c480800086eb3de42248f6b00fa485a135c5ab011653043ca880f04d642f41ba865f0f2617a41e484c503de116c2348369a75a4262135c0370c6a13f20b3c39d218a40b47fb906521763ddca2885ed0cbe1e540b3880f2142) (ReplayFast.packedGroup 6 0x528c21d40db865a0234162832f03c20a548b78365033e0d9c3898b351a1e0db46858025000a0fb435584a527ce120ca779168811b023487c80ed00090236002806f2946401458980af047a156481f91f5046e353a040c64d00de00943ac80db046e44a4046822722d600147f08b4d010245b42c5823b1c723c8c10c8ba700664a8c0f58d290f2e0d5c3af85c9058a15842d385a516c61b8c188833f144e4dfc5e740db80de08cc0464081800a45ac87c806f011a3f8411d80811f5e27d43cc87ab04ce0d548948237046502068b58ce7011a1e543d28081008601bc01288b305520292046c08d00de00943ac8398811b0234002406f800a036c037864d011b3f845a6406f81b601bc012800501d201bc00280af01b60094459887b0ab2186c30f96e523ea0234afc40e9abb225aa06dc1ed00de001405780db00de4554012800501d243e4109820d05ca3f848b58675200a0ee4425875d0ab248ac24a84b081d301bc162832d2be20d94389819f094e0db401283ed0009036e8b68597000a3c8c01981e50f3a1dac3ca91f901b645540748237207e0884802820f1a4243e2074d16d0b2e0014791803303ca1e6c3e480db000e01bc0129129047234d407490f922de1ba414e823505d20c5c1a983a705c60f944e540e98b2e00cc0f2879d0ed634848aa40db800a45ac79191551fc232f2040c23b0452022c074406f80de08ec8aa802501b602046048039042226448024081a1f23c8c019808081d340fc43f915c81b74554002916d0b2e036c79192a30f2a1e5c8fc875f29625894802820f22d5036e8aa80052e760e448b58fe12ac64012037c01f1e4600cc03790f922aa02068b685971a664a8a037c0811f5e010c00f8f2322da45540028597254645bc11d879523f252c480287ad004a22cc03780db05ce0a5c15682010512433c69a81d881b70cdc68b406f84764554002801f1e4645b42cb92a30f2a47e4a5890050f2e1d7cb12916b0c1229d406d806f0ab25b9206dc5e522d5020600f8f2322da165c951879d0ed645544ab8f22804b009406d80810aae02640408f23004a07540cf809f0032087410a80e9037e464487c916f02821aac0448a4d01ea4c1a074cf2322da165c061962122a90096074808101420026004802481d3001493a807b015d0096050802500e251ec03940c9a75e49d439d408180f60064002801f2baa026404f808121f2032494d81d513ce190c09c80b120be0dbc085888e8193001400c8b4d1fc200e404090f9000a0084050801f1e4606248b48019169a575403d92a30f3621742f2916d0d42180c06488a315c6056c8b7834b0a6503261558b2681072c8c45482751939020600c8005003e3c8c5a6802122da3f842cb860325461e743bd916f22da165c06187910d42071486782851f5e0f34040407b819a49da01cc59722d9003e205939c8003116c7ec80012c660574b5e890b050603fca05899702be56f4181874b0105000659b8fd908b6000401c83cd00f6003a01cc44b00023b8c22b91c107661e643d583090c720e140648fab23c209a46628f548003112c8e0847700023cb41e6813b0561000659b8fd908b601ec01c800105aa0a4c48580e9253e265a0aec94900130b1400440e9966e3f6422d8fd701da00e2041c1df007a1444a1886992e76168201cc44b00020a4c7ec80ff0cd2003c23b91c1006e07a43ca91f901061e743b58309004245941e883cd166e116c4cb84cf0472564469a803901d2007c11140e988ee04ec3ab89590092080c8064083847628ec14082972c660ab47968d7b2019003e59b8fd908b600041498997099e134411c821f0cd203fcac891310612112c01084571f5a17ac1e883cd001e020c51d828105ae1a7416982af239e1a0c28c8517136a0d42041cfd906120a4c8988457001e1ba459b845b132e133c11c95911a6a020c01cc2d70d3a37b4b058039239d020e149890b003e0ba48e0839707662d8c3cd862f0f920c5c1a983b5163a523c15a400f8dd2116c4cb823905aa0b7c1718e7d12161e6c3cc82e9253e1f2442d831924be058c3178a790aae17fa000c30908962cdc7ec91c108b600841628283031a0cec11b85330a621344267800108ae2d5c7d68f5f0cba0f4400483b3079a0e5c3ca854f0a9a50f43d285a310fe08ec11e8f552b3a0572000cb371fb2116c0c6833b0a62133c2688533046e0a0c184844b23820084162847722ca0004822837307a203a400483b301060f3479687950a9e153400787a5201a21fc0ae8d3f047656721fec14902190fe622d877d28390fb6b6e84b083030604b5b43e395b6257c1328ac0879b112c8b784771f5d0ece1cb81e887070e0c527432b8d0a29120e7ca83039e2842075c13b01d50c8647092828637478c79e41399e4604e47d7424f8b6a0e240adc33b02b615b42b5953b1aea093c10782391a6a0c6c74f424f86421c0c11c856b02b63a7c1278d351aea54ec2b6842b06361824917829300860e6c4e2915f0d6e146c398431b8c024fa418d432186421c0c0ad859f0ad6162421582391a6a02f474f828d0526503c4e292ad25360f3419586cf0a36523c46e432b938a030c0ed939b0a560fb43bc811a864335d40ad856d0ad648bc30082391a6a3a7c100831b87c6010c866415b953a0cac2da83f923b61c0c368856b291e54ec19083e50f6a)) (q (ReplayFast.packedGroup 6 0x4adc07c832500de1c32048c4c300bd02160409671083a017a040c0630d06013402f8055013e59c400c8ac5005e0264b7987232aa9018e02a804d00be026405080192ce22b1401780d903aa108c0d3808105120c2c14280630b4208e4306808505ce024c391809081270134017967100be006456280a1013201540ea80d901020c2c03185a108460a2411c860d010a0b9c04f941f015d021619295db29ee0edc0b0408180aa03640ea8081011a02143a78d9b0d7a1bacaef4091a9ca0b0a046c7150e46015435a8085805e013406e823e8103006402f9671009a1c34000802e80df02144e14055809a017c04f809901420064b388ac5005e03640ea8423023e1acca2b85450bca4c042aa834d0d62015409f806f0d06135c32c806d04720a24361892a80df047c02f802f2ce2045a02fc02f058a03640ea80dd0186017c98080a1013e0fe48e0806f0d0603bcad291e12e5501be00c804d00be179444c842303aa00bc08f86b3069a1ac404c809f00aa04fc98080d901420fe435085550a8a515c26b806d04720a243618b3f12dd01b600c830101221b749a4815b1a49015644c945709be14d4b59931b05961c9cb8f82fb00a9017e06e806d005e0b1402696710846101400c8b4d13de017c0738075127a2a340318b45020e06e2036c405084659c4026802f058a0e4c050809f01324c6c341814500322d3402f8019169a2ccc54689ef16862d04073874124b6040475f87d5061a1e2440090f717264d4c09b405f966627bc5a181c3114900be03688c300da0134037808100be43140178b4080bf0204036806f08464c04046805f009a01b408f874f2ce255fc591405f81ba030c83c906b0b2a017a040c06d00de013406c9671003200840508081023e4c0404980af26865c7c98f8ae3046e056c1e1899281270134036811f013e0264b388019015e2c8c069971e811b41b429a4081804200bc8918ceb164501be3a7804d2ce2108c00c83ef01165bf41e3806f1c6e515c0578b2320ed01b604f8099010201bc026967100da02bc9e8907880db01345a0806f2ce2108c05783c70ad647ec2bf83c527a241ac1ef907500da145426697248103006402685e503aa02049ac8175238e2d34aac827281030134b3893d12ce2013404080190bca023488780bb221902362119671009a0204010854716860ec40c04085817600ba040d3d120d641e40b2906e80df108c1f7944680bf3bec83594fb20f1013606e8557009901560488238809b037410e809f01b2075400c805f00aa01bc755804c80df017c02a809f01b2075445c804c80bf037410a40558846037410a96b3043a047c34a95dd013e026405080d903aa018c1cd811b04a60684330805d00aa145402f95f7050e08e202ac1d52ce2108cb48944b00aa024c50a90350109017e28a893f0df10156050848900c5013614a829106460dd2023c081004a011c02a8d2700dd011e6d1848700aa011c22d8485009a03a46938703000a193402f91b7237218dc65b405f81d2023402f8109106d02362c886a72be9017e8db91af25ba46aa026c00d1e3a451c8a29003228244fc2c986e70cb60234002805f25460134899408da28e4ddc8a181ab23ed011e04691f5008e47f435080552cf6523c6d1848701da003478e9143069e400a076cb5101d34f9410d408d808e47f40469485103d02365a7805526ee52142ac87030aa6486c0ce819f05ce0c1c5964055811a368c02a80051282121c69a80e9090a03d2074c81f0ab20f04b6482e71a1a2592046c0551d46155c0784055808e0e3402380e9011a2d3c079821d022a0154a9189411f85023635080ec8103009404680810d420a24076c0f312f50206076808081eb31c4b7240819b46121c24280f500aa548c1e082870102046419d8b0c81eb0a2406d80f38b3e05b2076c047051203a68fe86ba810302048d940db843a2d3a046c08d004902ee31b8b4c811b4c04144806e8113193410c8f49169902061b584d880df1aec4bd8217169d017e0d4816905ca4f2c057404d8f2a1d7439440499e7a5c4c78e403989020dc42af402580de00e4acd8f23011a08ec04085b3046602ec113804d0b1215b48b7916d00664a8c3ca879b23f2217404485e50d421a4401296b307525814802804900be07c414b9117219e1c7c6c8916908b61cc41e640258072001403780810b6602340268089169a17948b6802529da4f2c16d815b04b225d2044c06f0072020404696ab066e4d7c8fa404d8bc20cdc1c4404b8086417a01cc081007243e4107808d00de16cc9e5960504b608cc1138089200a036c791804b04764a34951879523f207c414b879b10ba45bc8b6802518aa242c867871f009a45a2044c08d010200e487c820f00de4f2c29a403980de020416281bf011a03b49848229240201bc04080db1e460b14074803925461e54407849522de02248c880e3027203cc07a90cf22ce197422184c50fd904e616280e9011a03b4984822900de02248c880e30102036c7d78139079a33c2044c06f010202340769309045645bc1149201058a03a406d800700863ebc09c83c9102a459c9e98089185a0af2076c06f058a5acc074c06f0102023410a80db90ca53d2046c081017a036c002802500de023416280e9042a358414b80391e464a8c3cd87bb01da555c16740ed811a050479140e9ab36) (q (ReplayFast.packedGroup 6 0x7405080dd01b2037c001802f0cf208fa017c09f003a004402c800300be2734a00894101321d8c07d941f2de61c0c0208d75014200bc00c851b0d6e55b4a5189248007016411c801101be03640208d75128227340508055005e00643a28979291e36bc1eb837d0dd62494365806d00063f0a020c01100b21c0c00e808b2802134ca47808b01be250411c809f2de6010202cc0590556004202cc05d003b004406e833b068e0264050809f0472037c06c8941005e4b0c5fe8e7b0e0606d42ab851b2bee0a3200dc3f52045004600d80110132027c11c80df01b22504017842900b20654043820f052a0c2c1a4825704a6007202cc01101ba1dc200ec059175900460508a8d16a200442028507011a0c5498c8021080a00440468541058a0c549b6883d10c20284017801d19ea2aec030873f0c060a9438588c30c79023600e8cf5166502163159344803b004400e8b4f00f655a200ec02f16de0284017801d062a2a6200ec35300222d3c0508405003212f44e885410a0e0b144f4931913ce00743b78092803b004405083530161006e18680a1005e0cb455d801d002210140308323003602140468090816300bc55d8405169e12f40a389d0803b006c008801d018227ea00ec08500360c34030801101ba10142ab821d0b8604d40588bc9150a1e3c503801c816303742ab821d0b86021400d80a1005e0cb455d830d0022101400c84bd039e1e3c50e801c8123024c0488c35097a28aa049c0c113d502460488abf0a82141c11793190f1e2e02048c4bd13aa1504283823126321e3c13089fc8037006c042c32d188e018404280a1005e0cb455d830d00221014046c6c5054a051c5674085865a0c8c601401b814200bc1968abb06460c34030801101ba1014042808d0a82141c162931904c2050c00d80d3042a03b44fe82c716e1006e2028011061a0214046850726320284017832d1576050c0308261053615041628323161e05ec349801b0175023604280a1005e0cb455d8323061a0044030840501222a24362808c81230c3403080110142037420282e32d3e08542e180ed026a2a7a042c30d00c2004405080dd080a021454d82e32d3e08542e180ed026a2a9a042c30d00c2004406e840501220b14049969f01a608542e1813501da02145084093861a0244191832d0022018439f80a1005e10145938b31029227ec09e96fb0966489415f88f0812300442028db30a0a14045ad805505c60efa030c011014200bc2028019169a50ac55d809301e60c34191806101a602c40488cb68163006456d4091803215042838143180101860178abb080a006403083f70122051c00c8a27097a30c2030c40501620182079c019169a03744a080d901be027c04c823901e6087410a85b501ea0a8c0978ea706520a3207ac019169a03740798215043a16d404c809f01be0364049801128562514050802f1576101455e80f50a9636cc41c878301ee064c1fb878f02e2051475340f7a8560064069952c81eb00645a680dd01e6085411c80a1043a16d40088055005e139ca0a8207097a2c3406985db1136360424440b19b6612f405840f380320f6c5a64093802200645a6942b014200bc55d840518de28e456489050e56050c60580f305c6024a079c32301ba08e406f82a300220064a158945080a087410a812f0d36051419496ed24d902c60178b0c812712f463640618032278454185411471004603d8011005e2d2a02ec02f23e9004604980a1005e2aec06e84050032017453f8c6b00c22f0c1fd861500220f6c68c821d059a2272030c0dd0161017604980dd00ba0184058c0b102fe03b60fc80ec80c3028401789df158e2aec06e840500322a8c581861500c22c14b4f80d30b862abc16388c680c300bc4ef8405059a19043018ace80bb024c0508055005e037400880b107b60874aee82150b6a0174105812b00c2036406f839b053e159c07c848b08350186049801101620f6c02e80dd2bba3f0a02ec02f01ba08540fe8a1900c2017410e80a11576037c341808707e210a417c872d24ca25a40af890701df03dc01040b1805e03743c78a190aae007606e821503f208743c7938b005e02645fe8fc3023606c2008c0dd05c6577410a8011033e06bc02e87af1f85004606e969f010e0b8c10a85db014200bc0768011003a02c40fc80610d060be407783232a56057c93240ef8d06037c02a802f01ba006435b95d109aa188c182877d14d229ec95e40ed81a60374b4f82e3042a57742ea85db0142082c0598fb10d1a3f0c00a827d05220454b6c8b8881a7037417182152bba07f405dc12b193a09d47e14093803200bc65740918032346c25e8a82811b0a945674085858e2dd2040ca4f13b228b42a08a4880df432486281ad1ef1017e06e94010569015602f805505ae03742ab9359242e15a42b8802f08520374b7294b500c7496423e8fc280bf0154980802f01ba017c07e8da3090a0bf202fc055019a037415a405581ba4c0410e802f02ce47d2026c01d025a128a017c1d500aa024401787152db60232017c055242e15a4017804d2ce24d6404f8099014203649a49343263e542411b868301f60584a0f832505cd015602a804d00be027c04c80192ce22b14010802f01b2075421180630d063a6cb79874f0102021411b860d01224d249a182ed0cc20acc3318fc30692) (ReplayFast.packedGroup 6 0x2bc51d8c03002e107c4c7804700a2311c19d956721ee0162028c1c101dd005e01a8d1705c600d468b80af002e07ec020806100a2311c19d86bb02b620aa028c03500ba0f8c020802f131e07040288c0301de011a030c0351a2e01040238347188e096402380350082345c1a38c470e66017402883c309ce0f8c4c7802f038205bc601405d802e0ce402bd0fb0529014601a8a3b015d005e01a8d170bce00d468b82e3002d013e01a80af1a2e07dc01582d5002d00d659a80352b25011e0208c43006a2d32020c8b306a6061468b8051038e0994027804700ae017465b806d00821ef43e6888d010e08ac030802e808301b4028826506a6345c0c28079010601049dc92db14350106b2782510081021e1a98086810722cc0c283531a2e0144132806d00f2013c023805700ba32dc0418087a77254b2041c6c5043e08dc9b282f315b609b41d1828a80f30d4c028804f008e099402e8cb70d8a015c0c2807905ee087c9848c8b015606141a98d1700da0144027804704ca015c02e8cb70d8a01e40e3873706ba1f541a18083005d01e6036805104ca0d4c027804700ae052403c8adb195e0ce4730843321d5020e0cd82f7024a087c9dc8be280f301b4028826500ba32dc1a9804f008e015c0a4814d15b632a419c8519100e008487681190a125c5a036c35300a2013c023826500ba32dc362873700ae071c68b818506860b1416a82e306ba00bc5f1841f0faa1f3409286870f621ef41bb81eb2af6546425a860f1942029c034819b029a32a2030d52d04be00acab58cde80bb0d4c19d805104ca345c02e8ca9068e00bc44a951880bb0d4c028804f008e1b2403a83e302920cec13280570472087c17b93ef0f8632bc3c490f71b3a13d4b8b405786220c3c65b807515b501460c280511476262a028c35300a20f8c02e89a900ae03bc4d6405786a601441f18149061e00bc02e89a91a2e0cec02f82c505aa0b8caf5898700ae04949f082a680bf0cec14a8043131101461a98d17030a22cc028898b00be0082028c0a300a1017e4d48075135a180c1a9833900ba345c17486c50622017c16282d505c61d84377805709ce142420381a480bf01d44d683110d8a26a43018353005e017468b81851b26010c08981190b065c5c39185090c5a10f43b0405d86a6070c017405786a6107c02181031a2e0614459805100ae011c0e38265143601741f1830f0292587c3ea878902d5015e1a9841f130e252c02b895f00bb046402e4057916606141a98d17008601444c5841f0d0e58ac0de830f2c3e1f3402b8583022a0176017805989765c5a02bc60f06ee27344d64051844e0c8c0ab83af016d013e19181230309011e60182651835010605e8216807300d40578007005600e416282e30c9a09149038a3b080a02bc0108429279607acab3804119622f846598a492e963062020c041097a30741478cb8808328841478a4e8073001c3384035806a00e41728d0e807300d40038270806b010401a933323a500d601a8039009e35ac023403580724eec16c836d0069013e18e831f0069011e01c80412a8610c460c8cb1123256a416f832d22ee2b64659831321d500e659a80410072011c68a40398a8e474c18f8039129e28840e489192b52013c4ec40398a8e474c18f89192b520b7c19684bd007253ac56e96bf1971013e0a38a4e80832464ad482df06da2cd40208d15006a011eac7804704c6544a023c4bd135501069db8041149e483465c4041a612087c9e581eb20ba01046588c1915b229243e08be080834c2410f91d100721f145bb8adc8073288425e8c1c806b32bc4d38263173d00be5168a4b04ca253a00bc0bd0429004600b80650006030c020802f046e0014008803b004a1674b108039006a05fcb5980b524ba02ba01ac041002e0194001801100760094061859d2c4246341ef8963006a0c842668cc1231100e60018233263e4c248c695ff12c500460018039260200943ad879d0fc616741ce801700ca00144f78011015e12e494d8b4a807300645a6801700ca000c01795d5000a028404f80c30072009488d875b0f3a1f8c4f788db151a00440838fcf051254a4196808327a100e61bf9217071a011c01c402f8082000c00c802f009e2d34028805580064a3a028c10122824c04a2b802507b2062c2668cc1227d013e01780410132027c00b80650006030c01d8005004a16743ad96210f2a1e64899880f0f56013c2ab8195037e08e40c59191092a17e41e480e3098a113c8a3961b227d013e947804e805f005c01780a1013e014403285572af10146001801700ca00bc01d8341004900ee9808770807316247e7845b0b1d00be0018017014200bc03293af044a02bcb378d0917c9005e001803b004a011c9ac92172602116c2c480511dca1bfc79f8f3b03ca1a9c00b879b1e6e217401c40518006009490b857101421ddc039403b801200ea024c0f900ad00260508009003d010600180508077000c79f809f014211cc04c803b1e7a0104002802111ca012479b80551dca0a1c7888079087e07bca3686a1098a125419083c911060fc4044405589222102024c003000a008418d8f3f281e59a477240419e7a3cfc2ce803b00924c0c3cd885d1da63cdc337845b08fe341477240358006030cb10918a805f000c002401d8c560de2008c035070d000e008833b00b2)))) (q (q (ReplayFast.packedGroup 6 0x8c61f4071838228b2036d0990dd2426a01cca4b00d201b401d8039192e41b42578ca080db00e45de4069949632bc01c84b9192d00ee01c8a4b2af60b8c5a64039807201c40008039007601768e881828077310c525803b195202840368cb715b6052c01c9665195e1d0c02e80011d7e0c34381405d8072017465b8069149601e4621806d02fa01ca03cc03900e301a40668b1b049901a601c8001079600e4219405d8072017402fc0030865017601c805d135200440948a4b195e248c4e68127049a12cc65094b507423f0a02ec039195e00047308004807301a465b852100d232dc3a48c7d0aa20174b388c43007632a402f8adb09f232d40008069196e00e40f387d50eea1e240a58405000626a4a27830f238e4dbc60d819d1a122e82034d6711886017c56d803b19520004653405f80be02844d4405f80ba32d4b388c431496070c00080391ce21f543ba93ff080a033c525813b2ce2310c2928cb70a46074408c80270672306c18880c480bb00ec6548001278a2b6c02e8521196e329cb388c4280bb4f140eb8a4b188601740368cb680bb1d3c98a89a903ae310c40f8405278a2b6c01d8ca9000231f427c805d058a43dc18692690faa0d6202ec6bb286e4a74980868d130500ee01d851500be32dc36786fb0076292c034805d1941017e01d80691942017c9e2805d1495017e525805f00da310a02fd5250077017c6578e61018600ea02fc9a9000601ec621805f196e0c9c038405f9352292c008800300be05544068073949600444918caf02521dfc04e8097034501c65258caf049a12cc0ee8ca080db000456d805f03861cdc36f83532e2a0d7c3ea80111352064463e405f83861cdc00086df06a65c541af87d50f122b6c4918b8500c2325c02f8caf097a141c3978cb5096605cc0cb8ca1027a04eca5a8543019604c47e189a880c31434ac4405f80020d4c36f8b85080a01a428a8ca1103e017625a8cb480b30e0c4ec40578002422202acb4b16665c145f2931880a304a42148014809f00d4003967d03fd012600c88b306fa47ba023c0e9058101063a99244807700040c140398056585a01ac00725f500ae01a8277006a4b0c00c8aa9005e28549e8802b1746001c16296952c6a1864ab881eb043a0194125402b800e00aa01ad52f27a2001c01c969515961ab450a82c52a3a2e8c00c8035155202a40e3802f02661a7400083d3269a0bbc5fe830d09ce13ac9f38703195900e650a82c52da100d650a82c52da24f4400396952acd00be0178acb27a2101401a82cd007207b49f840398032316a01ac02f056e00bc9e8840503da1062017c035059a10149e8802f03da292a017c02f006a00e4166894f082e54ba01cc2cd149e23049e88a15058a00e40978a2080730b3400c8a4b142a4f443c78ba30c2a1cf416280010622028447a89d906be10043e6826d06ee48c41954035805e00045268cb9038600d44d58019196a54bc3018039183a0c4436293610a1e028456e4039942a4f4449382c5025d00d652693d12a5e101420b840b04be32340039692805f4f44202802f26e22aa2017c02f2a5e105cb0b402f880a07b2011cc3900020ef49c6930d001d00760dd81c71581005e05480ab172d005600080048027166c1354001800200bc10f8015128208940578017002202cc00180a1003200d416282d1007207ac1c880e1253606dc01182b71b2e0e0400e820f00260bac02a8719024a1a8c60d40398022000c050894100324f2c011932b253601c403940358002005411280af0022006401a93cb04aa4caa01ac001002a08940578021013e00bc114822b1282005c00880030142006401a8023056e365c1c0920117720f840fc88811cf60bac2e782c70076087487883c313f2093a01ac02f0002005411280af04522504059800303aa4a6c5df971906920a84145402f80020054112802e802b08dc0008015005f02bc001931f26121c5498880238252004200bc01101664d14042822729e204a400181d50de65c647e140158002502438a80cd06da074c001801900220394199809902524c9445680b501c201247294001802e00046878017004600043aa8015256210da011c0f1002e00041709671065a0aec98080170002416445d4015865a000600b8035002a00bc00084050129000601a802f002e00e40578337002a0e2c14486212d320b9c1418b5f0b3e0cec0118001168a124c273830d008e0b140408db32abd00be0118015008e005c0578035066e0b1431095b50c9a00bc20295670a82447a011c015002e047419c8040802b00d400b8039015e0cdc17386210ea61edc9af93011c3e5aac07893c7009e0054011827512fa0292027c6250c0e2d12020c017007200d401082c5015e18841c5864d080a0ae42144001800200d600b8039006a01048fa4047802e00e45a5404184ba005a01ac0af002e1d4c05692fa805f005c01c8b50802f014400b807500bd005e01a8041015e28ec601802f131e07040238c47002e0ce402c4017806a010462380af1476300c4c7802f0382013c00b8a1500a2011c02b805981de0f8a02bc021082e180c88a842d00ae4f2a028c041006a013c5e98017083e1a1c68b80af008e22cc51d8c0300a22b0403a8339188e008405180c70136559c0e88807187e13dc2658c39017e4f2c43c81f9068901460208035005e) (q (ReplayFast.packedGroup 6 0x7619c8237051200740008027006e4c0410c921700fa1624046802e806f0a0c0458001051200da046c2d52a01022e000801d2382083c1448027283a19bc0454037a83a59149ee896e805f078c01780370f3a1dac09d808d07d24282046c0370f2e1d7c3ce876b0f2a1d74035826f2149022e77f8fed25223342017cf0f035a3c2a00ec2c506460cb419d8b41005e2a345a88b2b166600741fe405da1924264b348f788007000c02e4089800607d2043c0032e8d021600189888107000c1bd40818006023a004c0092d0d01fe00183aa80f7000c27240798006302203bc00310cd01ce001851c80e3000caa0406980064742033c0030821018e00480b880c3000c54740578012054202ac0031211013e00494308077000c03b4035800635ca016c009005900c600189ac805f000c4b54019800610b2008c61f114d002645980038006006401d802e800700c401a80090006180c02b4009809e00c400880091826018a001c0310006042c03380350062000c1e093110a2a1c5402a82f507fe4d6403084cd1386290a02ac031006a000c1e08515101a00442048055005e0b1400c8c8d15a21bd4641406180aa000c0188035101a23d41e085150022002400c8061062a0732030c001005e0b145e887d50f1200242ab8a8d00c22d12033c031006a015e001810b121a28fc0ea8009000631fc25d809f18ea038428a8e98806b01540278011006a018c02b8011009e00d40318055000200642048c87194e02845684063991e10246404057814231e40008ca7159d00d601a803080ab00c401780cd0022002461b8409182630e2027c00326e200c600881290022006499280b50012000ca71802f019a004400c8d97006231ec39f80b5000200bc0088009000615245678c1705325ae4b048c11296a0664b3182e300c500c601780cd0022328c1628001113e496c3e687a70faa1e2420980a1009e2e7c30a8019002221dc0008030809f006400880a110ee00040429309183228c411b830f07ba422a018c031183228c4187852d07ba0cec8454031864600640088877000600249d78011113e070c000802f019a0b1411c821f048e09240f5819702fe04346598c590d9900be93b8031002200640348001014221dc6cb8abb0e82013c01783610faa1e2402a8c7b0a92367460881592d71015602a80010012000c34a8426805f004400c8d97005e0d1cb08404f802200c400c93251b2e0adc04c809f00aa013c01782c706c60baa027c05500121a54000804f08b6109202ac01100620e02027c0a1000200c410386968063013c01881db03aa002400193110e26027c04c8fd30191013e0ea80e5002100c60ea80110062039201ac009182500c600482148057002427940278012360a011c0170071006e3a693b525764bec0334007896e001c19a8d0b25620aea003c4b700ea00644848007003e1604202805b001e0b9c1d24015800e13c4028400fad1a003c00b8b32801f005c0118b4b001e0b14000802b0062006c39e80d10056009c00a403185ae003a015c011002e25aa013c017084202ac5a1400f802e008c5a580150842003c00b86a12da256ea00dc017169d003e00b8b4f1b96005c1a9869327a21a743898001002a00449618421004e2d3c00d84ad24a6090cb3c8e71062a1f543ba802b001e0644a22402b929e12d44d140278d261a7496184ad0a424b92011c027002a008c013803100ea072c3a1800100560d843ea883f1b76009c2a392c317fa447c03f81050a0a31e2018c001005636ec27392e5004d00ae0138353002e005416293d1031e5ab2013c01b0a8e0d4c00b8001004e4f4402b4027804e1a4c01582c5040a4ed2015c01b000236ec9a784ed18f2000400d8dbb09fe4d3c2a38c75272e5822013c0010a8e0d4c00b80548047063c0d9400f800232140078c7680372d4400bc01b0d1240ec65c801706a600ac0008019135a071c73887d50eea07b42028007288659f49b78ba5136a4834527401b800e510cb3e801700321cdc01180310ea61edc4da801b061a08e469a960b006a57340a9899b03a2013c14280270cd613cc10c403583da101481d801706a600ac00c800112be0e5454f401b800e00c43db861b288659f44da81ed2d2a008c00b8737080a0064926801b0672257c9a68a9e80371d4c00c800100364d64929837a8063005c39b81ed080a40ec1a9802b0032000401a8a3b0062015e9a796b8806300040184035802e008c01a81ed080a40ec1a9802b0002015c18880711821015e00b873703da101481d83530056001c317800106b6422c02b87cd0b1639f43cb875f0b9215842d385a51aa20ddc038d34f183100d681d8339223d008e00b81ed080a40ec1a9802b0032000418a93730a821f5401189a7032231ea011c01703da101400394432cfa40ec1a9802b00321edc4da860f062a1cdc011899d269a2e52011c001194e4dcc3e687a70faa06f418a87370a1e04340c88c17032e25dc4d2898b0242092200bc6892d82008c5608019131e30dc623850f000e00040f6967d2886101401a830d064605dc6018c4102925a544da80170f0d00d6003967d0d125b040118ac10032263c61b80712076311c1d584a9043a08644848c0305aa28ecba687532acd008e01196c12076559a011c0072d2a0064b608c37077a00543a980351706263c03887b70e3a) (ReplayFast.packedGroup 5 0xb7c5a84009802a32cc1b680151966002401c8c4700622b7c0148e49191d00a656f80310072311c4e987d50eea1e243a081c10002320402b80cf26de034409d8ba5032e05ac9db83c2802b151c00a400980ea010465c806100ea00fc25d84b51936329492987130136028c02780290742002201fc075000200fc00c800480c301d45274041a78a000403a8c9b00c20104a0e808126090186032806105c60ce411c821521f60822033c0010015018603a8b50800f001c0344039800e00e202fc00701cd01760038eaa80b7001ca984057800e0182028c0070e19006600380188093001c02f4041a602000a01bc31905d2242a001c003006d00fe00380668007001c0228003071a47ec042801d0ad615b4041852329065a740e89253091a01dc0da814f0e2a015c1d0827e806f022435d89b301b5007e31a800a802f0cec00b401b800e000a00bd0f7002b001c01b400f83a24f22005c00f1e1a005c84c800b00e6428a005c007001e3c3400b9099108a431486486a7002a16a400d845b090a42f432d800b0a8e000a005c497071e12fc00595051035006e0078f0d06d2005eb7890c8801f003c0328015010a0874139400f801e349c00ac05d219200447868f79260201ac86240119ef201bc42294b72131003e86483bb2131001e00b801f0022016c202801b000e007404c4007800e025c00840078036003c00893010c8e191402d8017000e00741c584212562494cb558085006a0b9c9e38624800f006c00e800f0022016c00d83f1002e08e474f8007010a37b403e4007801e004402d801b26020fc411c8e9f002e387c3238645000e021424982931bda0bfc17885b1011e504a008c01b003a0044020801b0716003a008c0110036005c00792cf055a07cc0038239218e2d44000930124e2408c0008bc700d9004600d800f0022156404a40118036007401f8011002a006a01fc0110036003c00b83f105ce4ff45ff838b047200fc74f40118036003c00b87530ca606740cf801107e20b9c1838239248a3a7a008c7530ca6067400d800f2d4608e43278d350092582c13d8c9e801f1934007801100a1003e00d805b080a003a028c01b003a016c202805101334ac4007c017001e0b9a00dc09900b613043a68017248a006cb7192ce8133005c455409780b62ff2042c0c700860a240424069a75a4ffc0344093aa76024c03a87450e064ec40ac82d7010e00d408840938002025ca528092812f00041f58093a1ee000a048d30507e5012e69a804a811f41641ea83f10b9a3a7a046d0fb0109022e00e823880fb007495882e6806f00040014015875a175c02d857927fa0052017c0d50075))) (q (ReplayFast.packedGroup 4 0x2c00f8008801b0a0c0008005257a0cb419d802c800b02040024007a8b2002c84d83cf2e1d00160188017041a001400380490032518c9e5856b0056009c017808b001e3a7a003c005006258cc05e93ad0026078c3cd87c9004e00bc015848d02c6001c4a4800d008e00da002c031002e02f406b879d0fc608340388005009200649e58e75007a00ec015808b004e00bc031805303a2003c22a40058002001400882dd254e005401c4031817a01e200bc001002e017c00540178676007c0498017239d00b6148826d052a00046c9832300b100263018008805305040754025845a00b200fd677004a007c04340258a4a009419d8082804b1d24292802506620e7c14980310df90096014801f0e92149419d82930dfa00940289575006300d497b40258a4a007cb3b851700520cec91a8d750e9231d403f872507ea05e401295a4805359dc28b801f1fb2265c19d8292804b04ec1f3401f8a4259da00ac0251fc2425c31d801e8013293c0048015196600a451b963116a21a4cadf4029802a32cc2be800996a200241718031007200a462389d30fa21ecc0e08cb9096a00fc5f381252a8a50a40f58041174a1e8c9e587b9191d0106018803913a61f343a083430c2a02a495782c9067a087c12086c1028a22f460f403f96a20b5400440298012) (q (ReplayFast.packedGroup 3 0x1434a4007810a000c00e82928007005c001800726020014a9f4003802e001c9ac80072602001410c821d055a004400682390006011414282e3091a03fc485808329ae003c02d400d847234d4022808300f6061c0068cef0ed100460039301000a3ad2006c2790049001e00b800d000e004410782d505c60a1451d890b091e242c00393cb00ba0a0402684ac801b003414a800d000e001410a81f90095004600b80071476001410e8285000e2e9c4858fd9091e002c63a4007802e0044142800d05be02bca0e800b000d004600b8013002200142df40138022003402a804a80230a54006c2870019002e00080390036) (ReplayFast.packedGroup 2 0x17001e4c04005802100020014048400180ce001c0088001000a0854021808c800308dc19d800d001200cc874879d0ed6001c00282150066000c000810f12763484b4540098012008a008c00b000e00a451f400f800e001410e400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35352 : (runProg 6 (evenMask 217) (s35352,get4 s35352 0) p35352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R Z7341 u118 118),(R u1 Z3 1)⟩,⟨Z960,(R (R (R Z4956 u36 36) u76 76) u100 100),Z960,Z960⟩,⟨Z2028,Z5652,Z2028,Z2028⟩,⟨Z2761,Z6411,Z2761,Z2761⟩⟩,⟨⟨Z194,Z3875,(R Z7514 u88 88),Z194⟩,⟨Z1287,(R Z5054 u76 76),Z1287,Z1287⟩,⟨Z2167,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2167,Z2167⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4516 u36 36) u100 100),(R Z7650 u118 118),Z455⟩,⟨Z1493,Z5186,Z1493,Z1493⟩,⟨Z2361,Z5850,Z2361,Z2361⟩,⟨(R Z3227 u118 118),(R Z6797 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u70 Z708 70),Z4811,(R (R Z7768 u118 118) u122 122),(R u70 Z708 70)⟩,⟨(R Z1733 u36 36),Z5452,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2537 113),Z6143,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7104,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R Z7398 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2064,(R Z5674 u102 102),Z2064,Z2064⟩,⟨(R u127 Z2841 127),Z6495,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4011 u36 36) u100 100),(R Z7536 u88 88),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1356,Z5095,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R (R Z5776 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6643,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4576 u36 36) u100 100),(R Z7684 u122 122),(R u15 Z513 15)⟩,⟨Z1530,(R Z5236 u20 20),Z1530,Z1530⟩,⟨Z2386,Z5958,Z2386,Z2386⟩,⟨(R u127 Z3256 127),Z6840,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4861 u36 36) u100 100),Z7812,(R u79 Z744 79)⟩,⟨Z1809,(R (R Z5470 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6238 u88 88),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7447,(R u65 Z65 65)⟩,⟨Z1135,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1135,Z1135⟩,⟨Z2108,(R (R Z5713 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2883,Z6546,Z2883,Z2883⟩⟩,⟨⟨Z349,(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z7562 u88 88) u118 118),Z349⟩,⟨Z1392,(R (R Z5138 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5797 u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3124,Z6691,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z585 44),Z4688,Z7714,(R u44 Z585 44)⟩,⟨Z1553,(R (R (R (R Z5268 u20 20) u36 36) u100 100) u102 102),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5998,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z6871,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4892,(R Z7849 u118 118),(R u15 Z763 15)⟩,⟨Z1913,Z5504,Z1913,Z1913⟩,⟨Z2645,Z6280,Z2645,Z2645⟩,⟨Z3593,(R Z7144 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7494 u88 88),(R u65 Z130 65)⟩,⟨Z1191,(R Z5031 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2139 44),Z5739,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2952 113),Z6576,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4238 u20 20),(R Z7629 u122 122),(R Z404 u88 88)⟩,⟨(R u90 Z1433 90),(R Z5157 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2344,Z5818,Z2344,Z2344⟩,⟨Z3182,Z6737,Z3182,Z3182⟩⟩,⟨⟨Z669,Z4762,Z7745,Z669⟩,⟨Z1631,(R Z5299 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2514 49),Z6106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z7074,Z3323,Z3323⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4918 u76 76),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R Z1948 u6 6),(R (R Z5613 u36 36) u100 100),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2696 u100 100),(R Z6362 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3637,(R Z7170 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,Z7359,(R u1 Z8 1)⟩,⟨Z967,(R Z4960 u76 76),Z967,Z967⟩,⟨Z2033,Z5659,Z2033,Z2033⟩,⟨(R Z2777 u22 22),Z6438,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3881,(R Z7519 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1326 90),(R Z5061 u20 20),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5764 u36 36) u100 100),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3036 63),Z6618,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4548,Z7660,(R Z480 u26 26)⟩,⟨Z1497,Z5190,Z1497,Z1497⟩,⟨Z2365,Z5859,Z2365,Z2365⟩,⟨(R u63 Z3237 63),(R Z6802 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4836,Z7776,(R u70 Z714 70)⟩,⟨Z1737,Z5458,Z1737,Z1737⟩,⟨Z2541,Z6155,Z2541,Z2541⟩,⟨Z3456,Z7109,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7404 u88 88),(R u65 Z31 65)⟩,⟨(R u86 Z1052 86),(R Z5000 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5692,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),(R Z6530 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4024,(R Z7540 u88 88),(R u15 Z308 15)⟩,⟨Z1366,Z5116,Z1366,Z1366⟩,⟨Z2241,(R (R Z5780 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3086,(R Z6651 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4584 u36 36) u100 100),Z7690,(R u15 Z531 15)⟩,⟨(R u86 Z1534 86),(R Z5247 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2395 u102 102),Z5968,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),Z6845,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4865 u36 36) u100 100),Z7819,(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5477 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6250,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3546,(R Z7127 u122 122),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z7458,Z88⟩,⟨Z1153,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1153,Z1153⟩,⟨Z2113,(R Z5717 u102 102),Z2113,Z2113⟩,⟨(R Z2906 u118 118),Z6556,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z372,(R Z4100 u76 76),(R (R (R Z7566 u88 88) u118 118) u122 122),Z372⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨Z2318,(R Z5805 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6696 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4736 u76 76),(R Z7721 u118 118),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5272 u20 20) u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2465 44),Z6008,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3293 127),(R Z6881 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4899,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),Z5508,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6291 u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3602,(R Z7151 u122 122),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3842,(R (R Z7500 u88 88) u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5038 u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2145,Z5748,Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4362,Z7635,(R u1 Z414 1)⟩,⟨Z1447,(R Z5161 u102 102),Z1447,Z1447⟩,⟨Z2349,Z5827,Z2349,Z2349⟩,⟨Z3195,Z6744,Z3195,Z3195⟩⟩,⟨⟨Z690,(R Z4773 u20 20),Z7750,Z690⟩,⟨Z1655,(R Z5307 u20 20),Z1655,Z1655⟩,⟨(R u113 Z2525 113),(R Z6114 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z7084 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4924 u20 20) u76 76),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2001,(R Z5618 u102 102),Z2001,Z2001⟩,⟨Z2700,(R Z6370 u88 88),Z2700,Z2700⟩,⟨Z3644,Z7299,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,Z7363,(R u65 Z19 65)⟩,⟨Z1006,(R Z4965 u76 76),Z1006,Z1006⟩,⟨Z2040,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2040,Z2040⟩,⟨(R u63 Z2811 63),Z6454,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7523 u88 88),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5067 u20 20),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R Z2187 u122 122),(R (R Z5768 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3050 127),(R Z6623 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4560 u36 36) u100 100),Z7669,(R Z485 u26 26)⟩,⟨Z1504,(R Z5211 u20 20),Z1504,Z1504⟩,⟨Z2369,Z5865,Z2369,Z2369⟩,⟨(R u127 Z3248 127),Z6811,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4850 u102 102),(R Z7792 u118 118),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),Z5462,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6160,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3464,Z7114,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,Z7415,(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),(R Z5004 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2081 u100 100),Z5705,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2860,Z6536,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R Z7546 u88 88),(R u79 Z331 79)⟩,⟨Z1371,Z5125,Z1371,Z1371⟩,⟨(R u44 Z2248 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3106,Z6662,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4630,(R Z7696 u122 122),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),(R Z5257 u20 20),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2399 u102 102),Z5978,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3265 63),Z6860,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4873 u102 102),(R Z7828 u118 118),(R u79 Z752 79)⟩,⟨Z1873,Z5490,Z1873,Z1873⟩,⟨(R u113 Z2622 113),Z6260,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,Z7131,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,Z7465,(R u65 Z115 65)⟩,⟨Z1168,(R (R Z5021 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2125,(R Z5724 u102 102),Z2125,Z2125⟩,⟨(R Z2910 u88 88),Z6560,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z377 u6 6),(R (R Z4150 u36 36) u100 100),Z7594,(R Z377 u6 6)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5149 u36 36) u100 100),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2328,(R Z5810 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6703 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4742 u76 76) u102 102),(R Z7731 u122 122),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5276 u20 20) u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u108 108),Z6018,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3297 127),Z7056,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4904 u20 20) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1927,Z5596,Z1927,Z1927⟩,⟨Z2678,Z6311,Z2678,Z2678⟩,⟨Z3616,(R Z7157 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3849,(R Z7505 u88 88),Z173⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5043 u76 76),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u44 Z2149 44),Z5752,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2976,(R Z6594 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z4454,(R Z7641 u118 118),(R u65 Z437 65)⟩,⟨Z1468,Z5167,Z1468,Z1468⟩,⟨Z2353,Z5839,Z2353,Z2353⟩,⟨Z3200,(R Z6779 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z695 u6 6),(R Z4780 u20 20),Z7755,(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6122,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z7088 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R (R Z4928 u20 20) u76 76) u102 102),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2007,(R Z5622 u102 102),Z2007,Z2007⟩,⟨(R u113 Z2738 113),(R Z6386 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R Z7312 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7381 u118 118),(R u65 Z23 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4987 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2050,(R (R Z5668 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u63 Z2826 63),(R Z6486 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z3998,(R (R Z7529 u88 88) u118 118),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1343,(R Z5071 u20 20),Z1343,Z1343⟩,⟨Z2229,(R (R Z5772 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6631,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4568 u36 36) u100 100),Z7674,(R u90 Z504 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5218 u20 20),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2378,Z5871,Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z6827 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4857,Z7800,(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),(R (R Z5466 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6166 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,Z7118,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7427,(R u1 Z44 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5009 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2086,(R (R Z5709 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2875,Z6541,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z341 79),(R Z4070 u76 76),(R (R Z7551 u88 88) u122 122),(R u79 Z341 79)⟩,⟨Z1382,Z5131,Z1382,Z1382⟩,⟨(R u44 Z2255 44),(R (R Z5788 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6670 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z579,Z4652,Z7708,Z579⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5264 u20 20),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5992,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z6865,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4886,(R (R Z7832 u118 118) u122 122),(R u15 Z759 15)⟩,⟨Z1894,Z5495,Z1894,Z1894⟩,⟨(R u113 Z2633 113),Z6270,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,(R Z7136 u122 122),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7473 u122 122),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R (R Z5026 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,Z5734,Z2135,Z2135⟩,⟨(R u49 Z2917 49),(R Z6566 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4210 u20 20),Z7612,(R u70 Z383 70)⟩,⟨Z1425,(R (R Z5153 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2339,(R Z5814 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z6710 u118 118) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4749 u76 76),Z7738,(R u79 Z657 79)⟩,⟨Z1627,(R (R Z5283 u20 20) u102 102),Z1627,Z1627⟩,⟨(R Z2505 u108 108),(R Z6023 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3316,Z7065,Z3316,Z3316⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1935,Z5605,Z1935,Z1935⟩,⟨Z2686,(R Z6342 u118 118),Z2686,Z2686⟩,⟨Z3620,(R Z7162 u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3866,(R (R Z7510 u88 88) u118 118),(R Z190 u100 100)⟩,⟨(R u90 Z1267 90),(R Z5049 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2153,Z2153⟩,⟨(R Z2988 u26 26),(R Z6600 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4482,Z7645,(R u65 Z447 65)⟩,⟨Z1478,Z5177,Z1478,Z1478⟩,⟨Z2357,Z5846,Z2357,Z2357⟩,⟨Z3219,(R Z6793 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z704,(R Z4804 u102 102),Z7763,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6134,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R (R Z7093 u88 88) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z949,(R (R Z4935 u20 20) u76 76),Z949,Z949⟩,⟨Z2016,Z5636,Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,(R (R Z7318 u88 88) u118 118),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7346,(R u1 Z4 1)⟩,⟨Z964,(R (R Z4957 u76 76) u102 102),Z964,Z964⟩,⟨Z2029,(R (R Z5653 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2767,Z6414,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R Z7515 u88 88),(R u1 Z213 1)⟩,⟨(R u90 Z1315 90),(R Z5055 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2169,(R (R Z5761 u36 36) u100 100),Z2169,Z2169⟩,⟨(R u63 Z3019 63),Z6615,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,Z4538,(R Z7651 u122 122),Z459⟩,⟨Z1494,Z5187,Z1494,Z1494⟩,⟨Z2362,Z5851,Z2362,Z2362⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6798 u88 88),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z710,Z4812,Z7769,Z710⟩,⟨(R Z1734 u36 36),(R (R Z5454 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2538 113),Z6146,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7106 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,(R Z7401 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4993 u76 76) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2065,(R Z5676 u102 102),Z2065,Z2065⟩,⟨(R u127 Z2846 127),Z6518,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R (R Z4012 u36 36) u100 100),(R (R Z7537 u88 88) u118 118),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1362,Z5098,Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R (R Z5777 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3083 44),Z6644,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4578 u36 36) u100 100),(R Z7685 u118 118),(R u15 Z517 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5237 u20 20) u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2387,Z5959,Z2387,Z2387⟩,⟨(R u127 Z3257 127),Z6841,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4862 u36 36) u100 100),(R Z7815 u118 118),(R u79 Z745 79)⟩,⟨Z1810,(R (R Z5471 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3764,Z7450,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1136,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1136,Z1136⟩,⟨Z2109,(R (R Z5714 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2884,Z6547,Z2884,Z2884⟩⟩,⟨⟨Z353,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7563 u88 88) u122 122),Z353⟩,⟨Z1393,(R Z5139 u102 102),Z1393,Z1393⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5798 u102 102),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3127 63),Z6692,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,Z4710,Z7715,Z586⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5269 u20 20) u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5999,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6873 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4893,(R Z7850 u122 122),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5505,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨Z3595,Z7146,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7495 u88 88),Z139⟩,⟨Z1192,(R Z5032 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2140 44),Z5740,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2953 113),Z6578,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4327,(R Z7631 u122 122),Z406⟩,⟨(R u90 Z1435 90),(R Z5158 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2345,Z5819,Z2345,Z2345⟩,⟨Z3186,Z6738,Z3186,Z3186⟩⟩,⟨⟨Z671,Z4766,(R Z7746 u118 118),Z671⟩,⟨Z1645,(R Z5302 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7079,Z3324,Z3324⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4919 u76 76),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R Z1950 u6 6),(R (R Z5614 u36 36) u100 100),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R Z2697 u100 100),(R Z6363 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3639,(R Z7171 u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R Z7360 u118 118),(R u1 Z9 1)⟩,⟨Z969,(R Z4962 u76 76),Z969,Z969⟩,⟨Z2034,Z5660,Z2034,Z2034⟩,⟨(R Z2778 u22 22),(R Z6442 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3882,(R (R Z7520 u88 88) u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5062 u20 20),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2184 u108 108),(R (R Z5765 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6619,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4551,Z7663,(R Z482 u26 26)⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨Z2366,Z5860,Z2366,Z2366⟩,⟨(R u63 Z3238 63),(R Z6803 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4839 u36 36) u100 100),Z7778,(R u70 Z715 70)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5459,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7110,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7405 u88 88),(R u65 Z32 65)⟩,⟨(R u86 Z1053 86),(R Z5001 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5696,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z6531 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R Z7542 u88 88),(R u15 Z309 15)⟩,⟨Z1367,(R (R Z5117 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u44 Z2243 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3087 44),Z6658,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4588 u36 36) u100 100),Z7693,(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5248 u20 20) u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2396 u102 102),Z5970,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3261 127),(R Z6846 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4866 u36 36) u100 100),Z7820,(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5478 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6254,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7128,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7459 u118 118),(R u1 Z91 1)⟩,⟨Z1154,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨Z2116,(R Z5719 u102 102),Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u118 118),Z6557,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z374 u6 6),(R Z4108 u76 76),(R Z7577 u122 122),(R Z374 u6 6)⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨Z2319,(R Z5806 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6698 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),Z7727,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5273 u20 20) u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2478,Z6014,Z2478,Z2478⟩,⟨(R u127 Z3294 127),(R Z6882 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4901,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5587,Z1923,Z1923⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6292 u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3613,Z7154,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3843,(R Z7502 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5039 u76 76),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2146,Z5749,Z2146,Z2146⟩,⟨(R Z2961 u122 122),Z6588,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4428,Z7636,(R u1 Z415 1)⟩,⟨Z1452,(R Z5162 u102 102),Z1452,Z1452⟩,⟨Z2350,Z5829,Z2350,Z2350⟩,⟨Z3196,Z6745,Z3196,Z3196⟩⟩,⟨⟨(R Z692 u6 6),(R (R (R Z4774 u20 20) u36 36) u100 100),Z7751,(R Z692 u6 6)⟩,⟨(R Z1656 u88 88),(R Z5309 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2526 113),(R Z6115 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7085 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R Z4925 u20 20) u76 76),Z917,Z917⟩,⟨Z2002,(R Z5619 u102 102),Z2002,Z2002⟩,⟨(R u49 Z2706 49),(R Z6373 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,(R Z7307 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z7370,(R u65 Z20 65)⟩,⟨Z1016,(R Z4979 u76 76),Z1016,Z1016⟩,⟨Z2044,(R (R Z5664 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R Z7524 u88 88),(R u65 Z238 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5068 u20 20),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5769 u36 36) u100 100),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3051 127),(R Z6624 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4562 u36 36) u100 100),Z7670,(R u90 Z491 90)⟩,⟨Z1510,(R (R (R Z5212 u20 20) u36 36) u100 100),Z1510,Z1510⟩,⟨Z2371,Z5868,Z2371,Z2371⟩,⟨(R u127 Z3249 127),(R Z6817 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4852,(R Z7795 u122 122),(R u15 Z728 15)⟩,⟨Z1765,Z5463,Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6162 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z7115,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3749,(R Z7422 u122 122),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1063,(R Z5005 u76 76),Z1063,Z1063⟩,⟨(R (R Z2082 u100 100) u102 102),Z5706,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2863,Z6538,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R Z7548 u88 88),(R u79 Z334 79)⟩,⟨Z1375,Z5126,Z1375,Z1375⟩,⟨(R u44 Z2249 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3115,Z6663,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z4634,Z7698,(R u79 Z557 79)⟩,⟨(R u86 Z1540 86),(R (R (R Z5258 u20 20) u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2400 u102 102),Z5982,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3266 63),(R Z6861 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4874 u102 102),(R Z7829 u122 122),(R u79 Z754 79)⟩,⟨Z1874,Z5491,Z1874,Z1874⟩,⟨(R u113 Z2623 113),Z6262,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,Z7133,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7466 u118 118),(R u65 Z116 65)⟩,⟨Z1174,(R (R Z5023 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2131,Z5727,Z2131,Z2131⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6562 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z378,(R (R Z4152 u36 36) u100 100),(R Z7596 u122 122),Z378⟩,⟨(R u90 Z1421 90),(R (R Z5150 u36 36) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2329,(R Z5811 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R Z6704 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4745 u76 76),Z7733,(R u79 Z647 79)⟩,⟨Z1606,(R (R Z5280 u20 20) u102 102),Z1606,Z1606⟩,⟨(R Z2502 u108 108),Z6019,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3298 127),Z7057,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4908 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,(R (R Z5598 u36 36) u100 100),Z1929,Z1929⟩,⟨Z2680,Z6314,Z2680,Z2680⟩,⟨Z3617,Z7159,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R Z7506 u88 88),Z179⟩,⟨(R u90 Z1262 90),(R Z5044 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2150 44),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2977,(R Z6595 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R Z7642 u122 122),(R u65 Z440 65)⟩,⟨Z1469,Z5173,Z1469,Z1469⟩,⟨Z2354,Z5840,Z2354,Z2354⟩,⟨Z3201,Z6785,Z3201,Z3201⟩⟩,⟨⟨(R Z696 u6 6),(R Z4781 u20 20),Z7756,(R Z696 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5433 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6126,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7089 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z4930 u20 20) u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2009,(R Z5623 u102 102),Z2009,Z2009⟩,⟨(R u113 Z2739 113),(R Z6390 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R Z7313 u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R Z7382 u122 122),(R u65 Z24 65)⟩,⟨(R Z1021 u88 88),(R Z4988 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2051 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6487 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4002,(R (R Z7530 u88 88) u122 122),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1344,(R Z5072 u20 20),Z1344,Z1344⟩,⟨Z2230,(R (R Z5773 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6639,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4570 u36 36) u100 100),(R Z7677 u122 122),(R u90 Z505 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5219 u20 20),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2380,Z5872,Z2380,Z2380⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4858,(R Z7801 u118 118),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z5467 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6167 u122 122),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3493,Z7119,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3760,Z7437,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1129,(R Z5010 u76 76),Z1129,Z1129⟩,⟨Z2104,(R (R Z5710 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2878,Z6542,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z343 79),(R Z4072 u76 76),(R Z7554 u88 88),(R u79 Z343 79)⟩,⟨Z1388,Z5134,Z1388,Z1388⟩,⟨(R u44 Z2258 44),(R Z5791 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6671 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4660,Z7709,(R u44 Z580 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5265 u20 20),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5994,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6866,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4888,Z7837,(R u15 Z760 15)⟩,⟨Z1897,Z5496,Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,Z7141,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7483,(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R (R Z5027 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R Z6567 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z390 70),(R (R (R Z4214 u20 20) u36 36) u100 100),(R Z7617 u122 122),(R u70 Z390 70)⟩,⟨Z1427,(R (R Z5154 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2340,(R Z5815 u102 102),Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R (R Z6711 u118 118) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u20 20),(R Z7739 u118 118),(R u79 Z658 79)⟩,⟨Z1628,(R (R Z5284 u20 20) u102 102),Z1628,Z1628⟩,⟨(R u49 Z2509 49),(R Z6026 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7067 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4912 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1936,Z5607,Z1936,Z1936⟩,⟨Z2688,(R Z6346 u122 122),Z2688,Z2688⟩,⟨Z3632,Z7167,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3868,(R (R Z7511 u88 88) u122 122),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1268 90),(R Z5051 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2154,Z2154⟩,⟨(R Z2989 u26 26),Z6603,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4498,Z7646,(R u65 Z449 65)⟩,⟨Z1483,Z5181,Z1483,Z1483⟩,⟨Z2358,Z5847,Z2358,Z2358⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6794 u88 88),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z705 70),Z4806,(R Z7765 u122 122),(R u70 Z705 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6136,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R (R Z7094 u88 88) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z950,(R (R Z4936 u20 20) u76 76),Z950,Z950⟩,⟨Z2024,Z5647,Z2024,Z2024⟩,⟨(R Z2750 u118 118),(R (R Z6398 u88 88) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,(R Z7331 u122 122),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7355,(R u1 Z5 1)⟩,⟨Z965,(R Z4958 u76 76),Z965,Z965⟩,⟨Z2030,(R Z5654 u102 102),Z2030,Z2030⟩,⟨(R Z2775 u22 22),Z6416,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3879,(R Z7516 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1317 90),(R Z5056 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2171,(R (R Z5762 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u63 Z3024 63),Z6616,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,Z4542,Z7652,Z470⟩,⟨Z1495,Z5188,Z1495,Z1495⟩,⟨Z2363,Z5857,Z2363,Z2363⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6799 u88 88),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z711 70),Z4827,Z7773,(R u70 Z711 70)⟩,⟨(R Z1735 u36 36),(R Z5455 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2539 113),Z6147,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,Z7107,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R Z7402 u88 88),(R u65 Z29 65)⟩,⟨(R Z1049 u17 17),(R Z4995 u76 76),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2066,(R Z5678 u102 102),Z2066,Z2066⟩,⟨(R u127 Z2847 127),Z6523,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4018,(R (R Z7538 u88 88) u122 122),(R (R u70 Z295 70) u102 102)⟩,⟨Z1363,Z5099,Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z5778 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3084,(R Z6647 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4580 u36 36) u100 100),(R (R Z7687 u118 118) u122 122),(R u15 Z518 15)⟩,⟨(R u90 Z1532 90),(R Z5245 u20 20),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2390,Z5960,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z6842,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4863 u36 36) u100 100),(R Z7816 u122 122),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R (R Z5472 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2595 49),Z6246,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,Z7125,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3765,(R Z7452 u122 122),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1141,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨Z2110,(R (R Z5715 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2891,Z6554,Z2891,Z2891⟩⟩,⟨⟨Z359,(R Z4096 u76 76),(R (R Z7564 u88 88) u118 118),Z359⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨Z2295,(R Z5801 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6694 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4716,(R Z7716 u118 118),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5270 u20 20) u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6006,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z6878,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4896,(R (R Z7852 u118 118) u122 122),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z5506,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2668 u36 36),(R Z6286 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,Z7149,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7498 u88 88),Z141⟩,⟨Z1202,(R Z5033 u76 76),Z1202,Z1202⟩,⟨Z2142,Z5741,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4330 u36 36) u100 100),(R (R Z7632 u118 118) u122 122),(R u1 Z408 1)⟩,⟨Z1438,(R Z5159 u102 102),Z1438,Z1438⟩,⟨Z2347,Z5822,Z2347,Z2347⟩,⟨Z3188,Z6741,Z3188,Z3188⟩⟩,⟨⟨Z677,(R Z4769 u20 20),(R Z7747 u122 122),Z677⟩,⟨(R Z1653 u88 88),(R Z5303 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2518 49),Z6110,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7081 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4920 u76 76),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1977,(R (R Z5615 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2698 u100 100),(R Z6366 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3641,(R (R Z7172 u118 118) u122 122),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7361 u122 122),(R u1 Z12 1)⟩,⟨Z1004,(R Z4963 u76 76),Z1004,Z1004⟩,⟨Z2038,Z5661,Z2038,Z2038⟩,⟨(R Z2779 u22 22),(R Z6446 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R (R Z7521 u88 88) u122 122),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R (R Z5063 u20 20) u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5766 u36 36) u100 100),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3045 127),Z6620,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7664,(R Z483 u26 26)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨Z2367,Z5861,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4847,(R Z7780 u118 118),(R u70 Z717 70)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5460,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),Z6158,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z7111,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R Z7408 u88 88),(R u65 Z34 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5702,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z4038,(R Z7543 u88 88),(R u15 Z320 15)⟩,⟨Z1369,(R Z5118 u102 102),Z1369,Z1369⟩,⟨(R u44 Z2245 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3091 44),Z6659,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4594 u102 102),Z7694,(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5254 u20 20),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2397,(R Z5974 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3263 127),(R Z6847 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4867 u36 36) u100 100),(R Z7822 u122 122),(R u79 Z750 79)⟩,⟨Z1817,(R Z5479 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7129,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7461,(R u1 Z92 1)⟩,⟨Z1155,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1155,Z1155⟩,⟨Z2121,(R Z5722 u102 102),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u118 118),Z6558,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4114 u76 76),Z7581,(R Z375 u6 6)⟩,⟨Z1413,Z5147,Z1413,Z1413⟩,⟨Z2326,(R Z5807 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z6699 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4740 u76 76),(R Z7728 u118 118),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5274 u20 20) u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2494,Z6015,Z2494,Z2494⟩,⟨(R u127 Z3295 127),(R (R Z6883 u118 118) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1925,(R Z5589 u102 102),Z1925,Z1925⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6294 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3614,Z7155,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3847,(R Z7503 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R Z5040 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2147 44),Z5750,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2966,Z6590,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4432 u36 36) u100 100),Z7639,(R u1 Z426 1)⟩,⟨Z1464,(R Z5163 u102 102),Z1464,Z1464⟩,⟨Z2351,Z5830,Z2351,Z2351⟩,⟨Z3197,(R Z6746 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4775 u20 20) u102 102),(R Z7752 u118 118),(R Z693 u6 6)⟩,⟨(R Z1657 u88 88),(R Z5311 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2527 113),(R Z6116 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7086 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z934,(R (R Z4926 u20 20) u76 76),Z934,Z934⟩,⟨Z2004,(R Z5620 u102 102),Z2004,Z2004⟩,⟨(R u49 Z2707 49),(R Z6374 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z7310 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R Z7375 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2045,(R (R Z5665 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u63 Z2815 63),Z6460,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R Z7527 u88 88),(R u65 Z239 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5069 u20 20),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2189,(R (R Z5770 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6626 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4564 u36 36) u100 100),(R Z7671 u118 118),(R u90 Z495 90)⟩,⟨Z1516,(R (R Z5213 u20 20) u102 102),Z1516,Z1516⟩,⟨Z2375,Z5869,Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z6819,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4853,(R (R Z7796 u118 118) u122 122),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6163 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7116 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7424,(R u1 Z39 1)⟩,⟨Z1075,(R Z5006 u76 76),Z1075,Z1075⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z2871,Z6539,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4054 u20 20) u76 76),(R Z7549 u88 88),(R u79 Z335 79)⟩,⟨Z1376,(R (R Z5128 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u44 Z2252 44),(R (R Z5786 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6666 u118 118),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4638,(R Z7703 u118 118),(R Z562 u76 76)⟩,⟨(R u86 Z1541 86),(R (R Z5259 u20 20) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z6862 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4881,(R Z7830 u118 118),(R u79 Z757 79)⟩,⟨Z1892,Z5492,Z1892,Z1892⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,Z7134,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7467 u122 122),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R (R Z5024 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,Z5730,Z2133,Z2133⟩,⟨Z2912,(R Z6563 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u6 6),Z4158,(R Z7604 u122 122),(R Z379 u6 6)⟩,⟨(R u90 Z1422 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2330,(R Z5812 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z6706 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4747 u76 76),Z7734,(R u79 Z648 79)⟩,⟨Z1617,(R (R Z5281 u20 20) u102 102),Z1617,Z1617⟩,⟨(R Z2503 u108 108),Z6020,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3299 127),Z7058,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4909 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R Z5599 u102 102),Z1930,Z1930⟩,⟨Z2682,Z6318,Z2682,Z2682⟩,⟨Z3618,Z7160,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3860,(R Z7508 u88 88),(R Z188 u76 76)⟩,⟨(R u90 Z1264 90),(R Z5045 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2151 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2986,(R Z6598 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4464,Z7643,(R u65 Z441 65)⟩,⟨Z1470,Z5174,Z1470,Z1470⟩,⟨Z2355,Z5841,Z2355,Z2355⟩,⟨Z3203,Z6790,Z3203,Z3203⟩⟩,⟨⟨(R Z697 u6 6),(R Z4783 u20 20),(R Z7757 u118 118),(R Z697 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6130,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7091 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z4933 u20 20) u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2010,(R Z5624 u102 102),Z2010,Z2010⟩,⟨(R u113 Z2743 113),(R Z6391 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R Z7314 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R Z7387 u122 122),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4990 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2052 u36 36),(R (R Z5670 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6491 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z284 70),Z4006,(R Z7531 u88 88),(R u70 Z284 70)⟩,⟨Z1345,Z5091,Z1345,Z1345⟩,⟨Z2231,(R (R Z5774 u36 36) u100 100),Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6640,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4572 u36 36) u100 100),Z7682,(R Z507 u76 76)⟩,⟨(R u90 Z1527 90),(R Z5221 u20 20),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2381,Z5891,Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z6832,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4859 u36 36) u100 100) u102 102),Z7805,(R u79 Z742 79)⟩,⟨Z1791,(R (R Z5468 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6168 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3495,Z7120,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3761,Z7445,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1130,(R Z5011 u76 76),Z1130,Z1130⟩,⟨Z2105,(R (R Z5711 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2880,Z6543,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z344 79),(R Z4078 u76 76),(R (R Z7555 u88 88) u118 118),(R u79 Z344 79)⟩,⟨Z1389,Z5135,Z1389,Z1389⟩,⟨(R u44 Z2261 44),(R Z5792 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3122 u108 108),Z6689,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),Z4668,(R Z7710 u118 118),(R u44 Z581 44)⟩,⟨(R u90 Z1545 90),(R Z5266 u20 20),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5995,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6867 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4890,(R Z7839 u122 122),(R u15 Z761 15)⟩,⟨Z1911,Z5497,Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6278,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7142,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7491 u88 88),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5028 u76 76) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2137 44),Z5736,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2921 49),Z6571,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 Z392 70),(R (R (R Z4216 u20 20) u36 36) u100 100),(R Z7622 u122 122),(R u70 Z392 70)⟩,⟨Z1429,(R (R Z5155 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2342,(R Z5816 u102 102),Z2342,Z2342⟩,⟨Z3175,(R Z6734 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4757,Z7741,(R u79 Z659 79)⟩,⟨Z1629,(R Z5295 u20 20),Z1629,Z1629⟩,⟨(R u49 Z2510 49),(R Z6027 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7068 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4914 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1938,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1938,Z1938⟩,⟨Z2691,(R Z6350 u88 88),Z2691,Z2691⟩,⟨Z3633,(R Z7168 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3873,(R Z7512 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1271 90),(R Z5052 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2155,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2155,Z2155⟩,⟨(R Z2990 u26 26),Z6604,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,Z7648,(R u65 Z450 65)⟩,⟨Z1490,Z5183,Z1490,Z1490⟩,⟨Z2359,Z5848,Z2359,Z2359⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6795 u88 88),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z706 70),Z4807,(R Z7766 u118 118),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5450,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6139,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7097,Z3420,Z3420⟩⟩,⟨⟨Z951,(R Z4954 u76 76),Z951,Z951⟩,⟨Z2025,Z5648,Z2025,Z2025⟩,⟨Z2755,(R (R Z6399 u88 88) u122 122),Z2755,Z2755⟩,⟨Z3682,Z7333,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7356,(R u1 Z7 1)⟩,⟨Z966,(R Z4959 u76 76),Z966,Z966⟩,⟨Z2032,Z5656,Z2032,Z2032⟩,⟨(R Z2776 u22 22),Z6434,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3880,(R Z7518 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1320 90),(R Z5058 u20 20),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2180,(R (R Z5763 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u63 Z3025 63),Z6617,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4546,Z7653,Z472⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6800 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4828 u36 36) u100 100),(R Z7774 u118 118),(R u70 Z712 70)⟩,⟨(R Z1736 u36 36),Z5457,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2540 113),Z6148,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z7108,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7403 u88 88),(R u65 Z30 65)⟩,⟨(R u86 Z1051 86),(R Z4999 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2076,Z5689,Z2076,Z2076⟩,⟨(R u127 Z2849 127),(R Z6526 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z4022,(R Z7539 u88 88),Z300⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R (R Z5779 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3085 44),(R Z6648 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4582 u36 36) u100 100),Z7689,(R u15 Z519 15)⟩,⟨(R u90 Z1533 90),(R Z5246 u20 20),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2393,Z5966,Z2393,Z2393⟩,⟨(R u127 Z3259 127),Z6844,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4864 u36 36) u100 100),(R (R Z7817 u118 118) u122 122),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5473 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2596 49),Z6248,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R Z7126 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7453,(R u65 Z70 65)⟩,⟨Z1151,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1151,Z1151⟩,⟨Z2112,(R (R Z5716 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2902,Z6555,Z2902,Z2902⟩⟩,⟨⟨Z370,(R Z4098 u76 76),(R (R Z7565 u88 88) u122 122),Z370⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨Z2300,(R Z5803 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6695 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4733 u76 76),(R Z7717 u122 122),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5271 u20 20) u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6007,Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z6879 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4898,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5507,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2669 u20 20),(R Z6290 u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3598,(R Z7150 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R (R Z7499 u88 88) u118 118),(R Z162 u20 20)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5034 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2144,Z5747,Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4332 u36 36) u100 100),Z7633,(R u1 Z411 1)⟩,⟨(R Z1445 u76 76),(R Z5160 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨Z3194,Z6742,Z3194,Z3194⟩⟩,⟨⟨Z683,(R Z4772 u20 20),Z7748,Z683⟩,⟨(R Z1654 u88 88),(R Z5306 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6112,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3352,(R Z7083 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4922 u20 20) u76 76),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1978,(R (R Z5616 u36 36) u100 100),Z1978,Z1978⟩,⟨(R Z2699 u100 100),(R Z6368 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3642,(R Z7293 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,Z7362,(R (R u1 Z18 1) u17 17)⟩,⟨Z1005,(R Z4964 u76 76),Z1005,Z1005⟩,⟨Z2039,Z5662,Z2039,Z2039⟩,⟨Z2806,(R Z6447 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7522 u88 88),(R u65 Z233 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5064 u20 20) u102 102),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5767 u36 36) u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3049 127),(R Z6622 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7665 u118 118),(R Z484 u26 26)⟩,⟨Z1503,(R Z5210 u20 20),Z1503,Z1503⟩,⟨Z2368,Z5862,Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,(R (R Z4849 u36 36) u100 100),Z7791,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),Z5461,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),Z6159,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3746,(R (R Z7409 u88 88) u118 118),Z35⟩,⟨(R u86 Z1058 86),(R (R Z5003 u76 76) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2080 u102 102),Z5704,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R (R Z7544 u88 88) u118 118),(R u79 Z328 79)⟩,⟨Z1370,Z5123,Z1370,Z1370⟩,⟨(R u44 Z2246 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3093,Z6660,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4596 u102 102),(R Z7695 u118 118),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),(R Z5255 u20 20),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2398 u102 102),(R Z5975 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3264,Z6856,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4872 u102 102),Z7827,(R u79 Z751 79)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,Z7130,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z7462,(R u1 Z104 1)⟩,⟨Z1167,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨Z2122,(R Z5723 u102 102),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u118 118),Z6559,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z376 u6 6),(R Z4116 u76 76),Z7590,(R Z376 u6 6)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5148 u36 36) u100 100) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2327,(R Z5808 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6702 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7730 u118 118),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5275 u20 20) u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2495,Z6016,Z2495,Z2495⟩,⟨(R u127 Z3296 127),(R Z7054 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4903,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1926,Z5595,Z1926,Z1926⟩,⟨(R (R Z2673 u20 20) u36 36),Z6310,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3615,(R Z7156 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3848,(R Z7504 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5041 u76 76),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u44 Z2148 44),Z5751,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2968,Z6591,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4438,Z7640,(R u65 Z434 65)⟩,⟨Z1465,(R Z5164 u102 102),Z1465,Z1465⟩,⟨Z2352,Z5831,Z2352,Z2352⟩,⟨Z3199,(R Z6747 u122 122),Z3199,Z3199⟩⟩,⟨⟨Z694,(R Z4777 u20 20),(R Z7753 u122 122),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5312 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z935,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),Z935,Z935⟩,⟨Z2006,(R Z5621 u102 102),Z2006,Z2006⟩,⟨(R u49 Z2719 49),(R Z6378 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7311 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,Z7379,(R u65 Z22 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4982 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2046,(R (R Z5667 u36 36) u100 100),Z2046,Z2046⟩,⟨(R u63 Z2824 63),Z6478,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u70 Z275 70),(R Z3982 u20 20),(R Z7528 u88 88),(R u70 Z275 70)⟩,⟨Z1341,(R Z5070 u20 20),Z1341,Z1341⟩,⟨(R u44 Z2191 44),(R (R Z5771 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),(R Z6627 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4566 u36 36) u100 100),(R Z7672 u122 122),(R u90 Z502 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5215 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z6825,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4855,Z7799,(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),(R (R Z5465 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6164 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3489,(R Z7117 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3758,Z7426,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 (R u70 Z1110 70) 86),(R Z5008 u76 76),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2084,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2084,Z2084⟩,⟨Z2872,Z6540,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),(R Z4062 u76 76),(R (R Z7550 u88 88) u118 118),(R u79 Z340 79)⟩,⟨Z1381,(R Z5129 u102 102),Z1381,Z1381⟩,⟨(R u44 Z2254 44),(R (R Z5787 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3119 u122 122),(R Z6667 u118 118),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u44 Z569 44),Z4646,Z7705,(R u44 Z569 44)⟩,⟨Z1542,(R Z5261 u20 20),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5991,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6863,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4883,(R Z7831 u122 122),Z758⟩,⟨Z1893,Z5493,Z1893,Z1893⟩,⟨(R u113 Z2632 113),Z6266,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7135 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,Z7470,(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R (R Z5025 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,Z5732,Z2134,Z2134⟩,⟨(R u49 Z2914 49),(R Z6564 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u70 Z380 70),Z4168,(R Z7611 u122 122),(R u70 Z380 70)⟩,⟨(R u90 Z1424 90),(R (R Z5152 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2331,(R Z5813 u102 102),Z2331,Z2331⟩,⟨(R u127 Z3164 127),(R Z6707 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4748 u76 76),Z7737,(R u79 Z656 79)⟩,⟨Z1621,(R (R Z5282 u20 20) u102 102),Z1621,Z1621⟩,⟨Z2504,(R Z6022 u118 118),Z2504,Z2504⟩,⟨(R u127 Z3300 127),Z7062,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4910 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,Z5604,Z1932,Z1932⟩,⟨Z2684,Z6334,Z2684,Z2684⟩,⟨Z3619,(R Z7161 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3861,(R Z7509 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1265 90),(R Z5047 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2152 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2987 u26 26),(R Z6599 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4476 u36 36) u100 100),Z7644,(R u65 Z446 65)⟩,⟨Z1471,Z5176,Z1471,Z1471⟩,⟨Z2356,Z5843,Z2356,Z2356⟩,⟨Z3213,(R Z6791 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4803 u36 36) u100 100),(R Z7758 u122 122),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7092 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z948,(R (R Z4934 u20 20) u76 76),Z948,Z948⟩,⟨Z2015,Z5634,Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,(R Z7317 u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,Z7392,(R u65 Z26 65)⟩,⟨Z1023,(R Z4991 u76 76),Z1023,Z1023⟩,⟨(R Z2055 u36 36),(R (R Z5671 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2840 127),Z6494,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R (R Z4010 u36 36) u100 100),(R Z7532 u88 88),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1355,(R (R Z5092 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2235,(R (R Z5775 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3068,Z6642,Z3068,Z3068⟩⟩,⟨⟨Z512,(R (R Z4574 u36 36) u100 100),(R Z7683 u118 118),Z512⟩,⟨(R u86 Z1528 86),(R Z5235 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2384,Z5915,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z6837 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4860 u36 36) u100 100),(R Z7806 u118 118),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z5469 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2570 113),Z6234,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z7121,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7446,(R u65 Z63 65)⟩,⟨Z1132,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1132,Z1132⟩,⟨Z2107,(R (R Z5712 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2881,Z6544,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z346 79),(R Z4080 u76 76),(R Z7561 u88 88),(R u79 Z346 79)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5796 u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6690,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z583 44),Z4680,Z7712,(R u44 Z583 44)⟩,⟨(R u86 Z1546 86),(R Z5267 u20 20),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5996,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6868 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4891,(R Z7841 u122 122),(R u15 Z762 15)⟩,⟨Z1912,Z5503,Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6279,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7143 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R Z7493 u88 88),(R u65 Z129 65)⟩,⟨Z1190,(R Z5029 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2138 44),Z5737,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2932 49),Z6572,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4230 u20 20),Z7627,(R u70 Z394 70)⟩,⟨(R u90 Z1431 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2343,Z5817,Z2343,Z2343⟩,⟨Z3177,Z6736,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4758 u36 36) u100 100),Z7742,(R u79 Z660 79)⟩,⟨Z1630,(R Z5296 u20 20),Z1630,Z1630⟩,⟨(R u49 Z2511 49),(R Z6028 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7072,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,(R (R Z5610 u36 36) u100 100),Z1941,Z1941⟩,⟨(R Z2694 u100 100),(R Z6354 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3635,(R Z7169 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3874,(R Z7513 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1277,(R Z5053 u76 76),Z1277,Z1277⟩,⟨Z2156,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2156,Z2156⟩,⟨(R Z2991 u26 26),Z6607,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4514 u36 36) u100 100),Z7649,(R u65 Z452 65)⟩,⟨Z1491,Z5185,Z1491,Z1491⟩,⟨Z2360,Z5849,Z2360,Z2360⟩,⟨(R Z3226 u122 122),(R Z6796 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z707,Z4809,(R Z7767 u122 122),Z707⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7099,Z3434,Z3434⟩⟩,⟨⟨Z952,(R Z4955 u76 76),Z952,Z952⟩,⟨Z2027,Z5650,Z2027,Z2027⟩,⟨Z2756,Z6410,Z2756,Z2756⟩,⟨Z3684,Z7336,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35352 ok35352)
