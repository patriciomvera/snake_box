import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087211544) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 9298239962830412316700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 118753631862854) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 972878680487854136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403029131) (lf 117660831105108) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 131956025983066) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1044909887320539144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 990899676335620164) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 963849490866536464) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 8855301948771138011194) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 882786895523250196) (lf 7852597349) (lf 7852597349)) (lf 3326251)) (node (node (lf 33537050976269) (lf 1135020364117164056) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 105013293342740) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 884796) (lf 16040911023) (lf 16040911023)) (lf 3490139))) (node (node (node (lf 1204363) (lf 12080930868) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 131953475846196) (lf 15771984011) (lf 15771984011)) (node (lf 48933972369429) (lf 6272559592575707807752) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615723) (lf 1044936275599605816) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731940491) (lf 819734300642705424) (lf 9731940491) (lf 9731940491)) (node (lf 65424633258023) (lf 9297978767246163886132) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 7231790286609372577804) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 9003002007648207601732) (lf 17249050865) (lf 17249050865))) (node (node (lf 98966046916740) (lf 900805692213133336) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581247) (lf 927847084408291392) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 8117513229723985657876) (lf 16040911015) (lf 16040911015)) (lf 3309885)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 127557845983368) (lf 9396019212) (lf 127557845983368) (lf 127557845983368)) (node (lf 1990771) (lf 16375513158) (lf 1990771) (lf 1990771)) (lf 3260781))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (node (lf 1581231) (lf 119859250413626) (lf 1581231) (lf 1581231)) (node (lf 102762974726248130400518164) (lf 118756383326216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084829) (lf 9003002001051137835064) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 8043708256622689763380) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 9002839847275296391180) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 118754504278096) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 819754091852234776) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 981894675970031688) (lf 680003) (lf 680003)) (node (lf 131957033566408) (lf 11408998442) (lf 131957033566408) (lf 131957033566408)) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 8855247889082935050268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 778300) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056519836713138) (lf 14093746258) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 900827140340645946) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816485367955) (lf 13422755912) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106603545) (lf 828737105475076104) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609606975708) (lf 111056043720764) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805715081) (lf 8043591143241168617488) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 7600923349557583544374) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 85232590957988797898440714) (lf 927847081589604376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98530627489893313900199942) (lf 1135020364117508174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639371844329750628) (lf 12348604472) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293521)) (node (node (lf 4362346521) (lf 9298023790048298139676) (lf 4362346521) (lf 4362346521)) (node (lf 15973605578) (lf 1564780) (lf 15973605578) (lf 15973605578)) (node (lf 138554908754100) (lf 828755797172748330) (lf 138554908754100) (lf 138554908754100)) (lf 3441023)))) (node (node (node (node (lf 90119) (lf 878301993364799516) (lf 90119) (lf 90119)) (node (lf 819750800901554310) (lf 109962840309806) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 111057922941002) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077785) (lf 1098979471933276216) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624270987) (lf 138551552344148) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 138554572243056) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 909801898767892488) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 8117477227315245695044) (lf 2056383) (lf 2056383))) (node (node (lf 46731190542357) (lf 8043744265628499492880) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221977629) (lf 981886979388637242) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 7969876226739257507860) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 85835946946058649289785356) (lf 8053751832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 105015709261880) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 13153992772) (lf 62129856946281) (lf 62129856946281)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 12885450816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 7748299118475156291592) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 990893079265935416) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537279629) (lf 1080943082922508304) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 7600923348458071916596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287716436) (lf 97865930522636) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3162371) (lf 1098993765584617542) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 12080021528) (lf 1677910035) (lf 1677910035)) (node (lf 1581121) (lf 105561170018368) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 9003001981259928535060) (lf 66528037642343) (lf 66528037642343)) (lf 3408193)) (node (node (lf 990879889489084556) (lf 117658213859356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175256455500754599946) (lf 12819005460) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896979) (lf 120959835799626) (lf 7986896979) (lf 7986896979)) (lf 3375473))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 1581201) (lf 109964048269376) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 134149546344456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 107756837699644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 105562780467216) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 981883680853753908) (lf 66524279136281) (lf 66524279136281)) (node (lf 14765719712) (lf 9002893890470824935436) (lf 14765719712) (lf 14765719712)) (node (lf 3326221) (lf 127550597431376) (lf 3326221) (lf 3326221))) (node (node (lf 84626873552489231146975240) (lf 98961684070424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 981894677983346760) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 115460130095146) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 1564833) (lf 8043600157037493141532) (lf 1564833) (lf 1564833)) (node (lf 120959836651660) (lf 778310) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727597867061) (lf 134155183489116) (lf 68727597867061) (lf 68727597867061)) (lf 3539321))) (node (node (node (lf 79174032212100) (lf 981891933633462330) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273753084066) (lf 119860592590926) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426865737) (lf 972852292208787464) (lf 66526426865737) (lf 66526426865737)) (node (lf 139105000128732) (lf 120952453726268) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1812111379) (lf 819734305072136208) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 9298023804341949300790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 801722101559345172) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 14698127515) (lf 105561169854488) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 1135024762163740756) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 118759604551736) (lf 1957999) (lf 1957999)) (lf 3342675)) (node (node (lf 1319069) (lf 9298059818845317169180) (lf 1319069) (lf 1319069)) (node (lf 130855776895118) (lf 93465736896554) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023543) (lf 1044928579286925354) (lf 2023543) (lf 2023543)) (lf 878287698908119056)))) (node (node (node (node (lf 1106053) (lf 927848736091652124) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 119858445107246) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 1098993765584617535) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943320) (lf 7969876246530466807864) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7453250302387237781643) (lf 119854821228579) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152768102578) (lf 7084387489496965791790) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855771) (lf 74774039101448) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058960071049406) (lf 107759387934788) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 83417800140907063963435012) (lf 981863891657768976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11658630518499585720348) (lf 1135009369001230394) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 134155989721284) (lf 1098959680724058132) (lf 134155989721284) (lf 134155989721284)) (lf 3309875)) (node (node (lf 85837127663780156267462668) (lf 1135024762163740696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99135754527527676485861384) (lf 9127583752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722695761) (lf 127556503011396) (lf 62129722695761) (lf 62129722695761)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 688163) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 97865662087176) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315739) (lf 8117513249515194957880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286285) (lf 6641530507245635469328) (lf 1286285) (lf 1286285)) (node (lf 135801968418983) (lf 9298023803242437673012) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 9395896332) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 1098989367538090058) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 13422362648) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 9298122889031309770816) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 107763280150566) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522881)) (node (node (lf 270359) (lf 138548935098396) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 945837291984273428) (lf 14698537163) (lf 14698537163)) (node (lf 16846332147) (lf 14093533264) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 11208302727) (lf 98966985932852) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660560) (lf 119859653066816) (lf 131954281660560) (lf 131954281660560)) (node (lf 135254427492562) (lf 9002812823478508863496) (lf 135254427492562) (lf 135254427492562)) (node (lf 114852675792889672658419804) (lf 990899676335603772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023577) (lf 8855401024664405458996) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 1098955282677628940) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 9003002015344788996178) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210760) (lf 98964099989528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681115941660810297348) (lf 981897974504915022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 134151828045866) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 1237135) (lf 837755298235498524) (lf 1237135) (lf 1237135)) (node (lf 14765555852) (lf 1564752) (lf 14765555852) (lf 14765555852)) (node (lf 112434676557187077582258228) (lf 828753598149492774) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3391869))) (node (node (node (lf 109960827576454) (lf 1080969474624847936) (lf 109960827576454) (lf 109960827576454)) (node (lf 1482805) (lf 14630469716) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495457864) (lf 882780299124572168) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1056863) (lf 972892974139195452) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 8855301925681393827856) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 8043744286519220420662) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 7748461254658811691028) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 14698111115) (lf 963880277192015896) (lf 14698111115) (lf 14698111115)) (node (lf 40136939708425) (lf 138546787582036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 13153894460) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 352291) (lf 927827293198991388) (lf 352291) (lf 352291)) (node (lf 62127843385361) (lf 7248535612) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896983) (lf 882803388063383602) (lf 7986896983) (lf 7986896983)) (lf 107212852920344)))) (node (node (node (node (lf 1597573) (lf 1080953531236483100) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 105565196386356) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970752647314) (lf 1044956066809110620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 9002893914660080746552) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1206980094371930122) (lf 1135039060579942512) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 134152768102548) (lf 9298140893534214635566) (lf 134152768102548) (lf 134152768102548)) (node (lf 1126020867820241050) (lf 972852293551194120) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067521) (lf 9002956971651933814852) (lf 8658067521) (lf 8658067521))) (node (node (lf 99516339626117) (lf 10469212184) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 9298059838636526469184) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 972858889278717972) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 121506572230797) (lf 138546787581976) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906121) (lf 1044909887320743944) (lf 128107668906121) (lf 128107668906121)) (node (lf 13577380161132323209296) (lf 14496235590) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 14631067738) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 9127378952) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 972878681830260792) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 702640712344371216) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 8855337974269622157364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 9396125708) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 9003002010946742485066) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 14630469656) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 8043708267617806041160) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033582820) (lf 127554489745446) (lf 131957033582820) (lf 131957033582820)) (lf 3227973)) (node (node (lf 516123) (lf 7600869292068403839004) (lf 516123) (lf 516123)) (node (lf 14698504331) (lf 12819185706) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 884816) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 1122313) (lf 107214598209590) (lf 1122313) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 113263120072776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135254360342678) (lf 828737103596027912) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852565098911132447113276) (lf 5369282620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035389081661512712200) (lf 7379508356586416799760) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 105565532897460) (lf 7084387493895012302902) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 9932603412) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 6107144219) (lf 100061195714584) (lf 6107144219) (lf 6107144219)) (node (lf 125907571875973) (lf 9298122896727891165262) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930667) (lf 115460666966066) (lf 68727060930667) (lf 68727060930667)) (lf 3178833)) (node (node (lf 2214830105) (lf 7379562406379015110684) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 14765514844) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 7231952432688632627242) (lf 139104664576181) (lf 139104664576181)) (lf 3539325))) (node (node (node (lf 5033271307) (lf 113262784577614) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 119861129461846) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 882780301003620360) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 1098997064119550012) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 8043681215233716191248) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 1135007169977974838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 9002839851673342902292) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 33537051025429) (lf 113255335444504) (lf 33537051025429) (lf 33537051025429)) (node (lf 57730333745223) (lf 9298239994716249522262) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194287) (lf 14093533244) (lf 16175194287) (lf 16175194287)) (lf 3211609)) (node (node (lf 1466531) (lf 1134992876326518812) (lf 1466531) (lf 1466531)) (node (lf 1513271052884049936) (lf 1044942872669577284) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577781975) (lf 101159767867448) (lf 16577781975) (lf 16577781975)) (lf 13086916632))))) (node (node (node (node (node (lf 90117) (lf 138551552344088) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 1134992876326813724) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757748243) (lf 120952655151174) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440393817) (lf 990893079265771576) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11476770955) (lf 119859854393428) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 14630715482) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 74774039019528) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 1044942872669372484) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 981863889644453904) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 9298059835337991585850) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 7453367392674450538516) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 51129237020685) (lf 117653516222488) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120437257) (lf 1564767) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040714415) (lf 16375513148) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 12080578612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 6789068426640514777096) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 7969903268128231079992) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155211) (lf 864770297587499024) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 8855274923874838855732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 666609716033650700) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105597) (lf 118753162035270) (lf 2105597) (lf 2105597))) (node (node (lf 810733704834072708) (lf 927827290380009496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564859) (lf 9298086860234290741312) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 8560235087493820203028) (lf 16577781927) (lf 16577781927)) (lf 3326269)) (node (node (lf 720662262378037388) (lf 109961632350236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1044953874296242312) (lf 882782499154460684) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8255348851) (lf 13556645962) (lf 8255348851) (lf 8255348851)) (lf 3309933))) (node (node (node (lf 13221666949) (lf 1335416) (lf 13221666949) (lf 13221666949)) (node (lf 1433745) (lf 131953878499386) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 120955406614536) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 1044936275868319800) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13892706443) (lf 98965710602256) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 8855364995867386429492) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248788697) (lf 76971183144972) (lf 17248788697) (lf 17248788697)) (node (lf 3326217) (lf 1098997064119550032) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 864790088797028376) (lf 48929945329673) (lf 48929945329673)) (node (lf 1614019) (lf 109959216529480) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 107763548586026) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 1319067) (lf 9297969746852769595420) (lf 1319067) (lf 1319067)) (node (lf 14832722061) (lf 13154902084) (lf 14832722061) (lf 14832722061)) (node (lf 2007157) (lf 134154512400466) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 9740205143286557491204) (lf 927848738104918074) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213615283) (lf 138551887888456) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882121) (lf 9002839845076273135624) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754468946164) (lf 972888576092618812) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 720655664502898824) (lf 8855247882485865283600) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949035) (lf 864791189650931766) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 9932996628) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 10537361555) (lf 105558753935384) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 981902372551442516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600868458) (lf 111063023042616) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342673)) (node (node (lf 4362346513) (lf 7600959364060951412764) (lf 4362346513) (lf 4362346513)) (node (lf 13893189774) (lf 884831) (lf 13893189774) (lf 13893189774)) (node (lf 134706416615604) (lf 972870983906623530) (lf 134706416615604) (lf 134706416615604)) (lf 3473791)))) (node (node (node (node (lf 155655) (lf 837759151358033948) (lf 155655) (lf 155655)) (node (lf 1035927981531652258) (lf 113261375242286) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020455122562727954) (lf 118753162035263) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 882806686732550200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476885643) (lf 981902379597906006) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 16912449656) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 9002920909869565952008) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023663) (lf 9002920942854914785348) (lf 2023663) (lf 2023663))) (node (node (lf 46730922074117) (lf 8855401004873196158992) (lf 46730922074117) (lf 46730922074117)) (node (lf 68723839311925) (lf 1135009369000935482) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8117450179329202356244) (lf 16443580645) (lf 16443580645)) (lf 3522863)) (node (node (lf 85837127537679366701088780) (lf 138546787287064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333810761) (lf 115461539487826) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856946257) (lf 115461874925636) (lf 62129856946257) (lf 62129856946257)) (lf 3195235))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 113261912113206) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 7969660047360073564168) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 1044936275599687736) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 79172890460176) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 864790090139303988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 101164465455116) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 1044953867785797702) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 12214255640) (lf 3691192343) (lf 3691192343)) (node (lf 11806208975238779568160) (lf 1135012667535818816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 9003056024455457079316) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 119857237147676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175328513094792527882) (lf 9932890132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332435) (lf 127556905664586) (lf 8255332435) (lf 8255332435)) (lf 3441009))) (node (node (node (lf 4765048839) (lf 107214061338670) (lf 4765048839) (lf 4765048839)) (node (lf 1974465) (lf 113262583201856) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 765686710691774472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 107757508788284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 109960827043856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953542169) (lf 1080962874132299828) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752254075040) (lf 1098955282677547020) (lf 140752254075040) (lf 140752254075040)) (node (lf 3375377) (lf 1099005860212703312) (lf 3375377) (lf 3375377))) (node (node (lf 84628054144109948558278664) (lf 963869282075574296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940565910847266882) (lf 9298140907827865796680) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7181262891) (lf 118758665027626) (lf 7181262891) (lf 7181262891)) (lf 3539273)) (node (node (lf 1269911) (lf 819740902141902876) (lf 1269911) (lf 1269911)) (node (lf 13557596300) (lf 13557555274) (lf 13557596300) (lf 13557596300)) (node (lf 66528305913909) (lf 15570141288) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 1080966176089964602) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 13825409102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972287513) (lf 1044909887320457224) (lf 48933972287513) (lf 48933972287513)) (node (lf 140754468896988) (lf 127550328799292) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3422724115) (lf 7084387473004291375120) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 8043681236124437119030) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 828743699323617300) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 12550627475) (lf 1135012667535654936) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453701) (lf 119854821228628) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 127555697705016) (lf 7584211023) (lf 7584211023)) (lf 3375445)) (node (node (lf 1319057) (lf 927827290783072284) (lf 1319057) (lf 1319057)) (node (lf 62127843434569) (lf 909832140437930040) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147507) (lf 828760191998033970) (lf 8121147507) (lf 8121147507)) (lf 10939924496)))) (node (node (node (node (lf 1138821) (lf 107212853379100) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 131953073193006) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113218) (lf 1098993770618060882) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943288) (lf 8117450199120411656248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1155085) (lf 119854821228611) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 837765196256067630) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407790235) (lf 1098953083654373384) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 1098986069003206724) (lf 2105473) (lf 2105473))) (node (node (lf 83418980840614172431630340) (lf 9298140877041540218896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11658900736126696767540) (lf 7600959383852160712768) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892455) (lf 7748542319452104507412) (lf 1892455) (lf 1892455)) (lf 3326259)) (node (node (lf 85837127663781805736230924) (lf 1080983764853276696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107668906181) (lf 882780300131205128) (lf 128107668906181) (lf 128107668906181)) (node (lf 70926084186193) (lf 13154222148) (lf 70926084186193) (lf 70926084186193)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 1335380) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 131953610063926) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610181) (lf 101164197019656) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315707) (lf 9002956965054864048184) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 6862891436130552741904) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 7600959377255090946100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 115458116829196) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8117513259410799607882) (lf 3260675) (lf 3260675))) (node (node (lf 14429642899) (lf 13825064984) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 11140644902) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 270351) (lf 6862999529118679597084) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 990873288258060308) (lf 15772278987) (lf 15772278987)) (node (lf 16443662547) (lf 14496235600) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 98961684193332) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 118761685926038) (lf 828737102253850632) (lf 118761685926038) (lf 118761685926038)) (node (lf 114852675792889672658419772) (lf 1044942872669356092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389073414974177288) (lf 9664659472) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288719541) (lf 9298122882434240004148) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 9002956940865608237068) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 9003056058540317540434) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107194376) (lf 1135006070465789976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953940565910645915652) (lf 113257751412814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 101167015591986) (lf 16846250155) (lf 16846250155)) (lf 3293515)) (node (node (lf 1564815) (lf 8855274910680699322396) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 778320) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 91264163217446) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 109960827576452) (lf 1135012670153392192) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538930286643) (lf 16107044948) (lf 33538930286643) (lf 33538930286643)) (node (lf 103972048106303450790821912) (lf 7748515291257270468616) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007735) (lf 115455969345596) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 864770301345923088) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 8855401025763917086774) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 8117396136133673811988) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 14698373275) (lf 981894675969933336) (lf 14698373275) (lf 14698373275)) (node (lf 48933703852103) (lf 981902374564741206) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 573500) (lf 16175194347) (lf 16175194347)) (lf 3490135)) (node (node (lf 417827) (lf 981870486714220572) (lf 417827) (lf 417827)) (node (lf 1513271052884099144) (lf 107758515437636) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7986667575) (lf 1098976173398392882) (lf 7986667575) (lf 7986667575)) (lf 107214866432024)))) (node (node (node (node (lf 1138823) (lf 1134996726765027356) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 109963242962996) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056095482002) (lf 120953527591004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 101160439038008) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1206980094170578948) (lf 702640708586242064) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1499191) (lf 6863008549512073887796) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 9002983960264349253640) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034801) (lf 8560262135479863541828) (lf 8658034801) (lf 8658034801))) (node (node (lf 810733704834072708) (lf 810733698323546136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516155) (lf 927847081992372288) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 990873288056635412) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 88521223348365) (lf 98966515908636) (lf 88521223348365) (lf 88521223348365)) (node (lf 127557845983428) (lf 74774039224328) (lf 127557845983428) (lf 127557845983428)) (node (lf 16175194345) (lf 14764703814) (lf 16175194345) (lf 16175194345)) (lf 3178861))) (node (node (node (lf 10000343173) (lf 14631329882) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 109963645616186) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 111059801817096) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 9002983986652628320312) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 8043483056850111528976) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 9298059832039456702516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 134149814779916) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1044946171472969802) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 16107044888) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 927851482454802504) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 11140956198) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260741)) (node (node (lf 778267) (lf 810733700471226396) (lf 778267) (lf 778267)) (node (lf 15772246155) (lf 12819251250) (lf 15772246155) (lf 15772246155)) (node (lf 16846315731) (lf 16375513168) (lf 16846315731) (lf 16846315731)) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 963877534855512118) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816619602099) (lf 13422461000) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 7748461248061741924360) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 118753161953340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731956873) (lf 7600869285471334072336) (lf 9731956873) (lf 9731956873)) (node (lf 12886417590) (lf 8855274924974350483510) (lf 12886417590) (lf 12886417590)) (node (lf 942115) (lf 107762072190996) (lf 942115) (lf 942115)) (lf 3375385)) (node (node (lf 6107127827) (lf 981884780365135896) (lf 6107127827) (lf 6107127827)) (node (lf 1026930679425286276) (lf 8855419053356566134862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 134152364916786) (lf 68727060930661) (lf 68727060930661)) (lf 3211601)) (node (node (lf 2214830097) (lf 7600923335263932383260) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 14764728412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 828755795293700138) (lf 139104664461493) (lf 139104664461493)) (lf 3359103))) (node (node (node (lf 2885902347) (lf 963883583041880142) (lf 2885902347) (lf 2885902347)) (node (lf 64325524299827) (lf 131955757547606) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 9002893888271801679880) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1099005860212703292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013723795) (lf 9298059812248247402512) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 7379562422871689527354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 81369229656084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 33537051025421) (lf 963883575726948376) (lf 33537051025421) (lf 33537051025421)) (node (lf 48933166964745) (lf 1135024762164019286) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 14496235580) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 1368103) (lf 8043744272225569259548) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 107759388057668) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 909828284765143096) (lf 16577781943) (lf 16577781943)) (lf 117658683621400))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 127550328922182) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440295513) (lf 1044936275599523896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624254603) (lf 131954482479188) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 138553095848026) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1098953083654291464) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 1098986069003124804) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 79172890951696) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 927843783457488954) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 882786896194338836) (lf 7852630117) (lf 7852630117)) (lf 3440943)) (node (node (lf 51131384569877) (lf 119852807913496) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745221) (lf 105014769737770) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855513644349823500462) (lf 13153910852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (node (lf 1400973) (lf 138550545711156) (lf 1400973) (lf 1400973)) (node (lf 64327672045651) (lf 7231790284410349322248) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 8117477220718175928376) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940485) (lf 79170474541072) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 9297996781644673400884) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 7748299120674179547148) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 127550328799302) (lf 2105585) (lf 2105585))) (node (node (lf 98966516703364) (lf 1080949679992307736) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564855) (lf 963875879145603136) (lf 1564855) (lf 1564855)) (node (lf 1108016365787996326) (lf 9002956945263654748180) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 113260167282716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 76972189859852) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 115462277578826) (lf 7852679251) (lf 7852679251)) (lf 3342701))) (node (node (node (lf 1105927) (lf 1597560) (lf 1105927) (lf 1105927)) (node (lf 1974447) (lf 12483231802) (lf 1974447) (lf 1974447)) (node (lf 48934106587207) (lf 127552476479496) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019261) (lf 9003056044246666379320) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 9298086853637220974644) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832836769) (lf 972854491232043020) (lf 14832836769) (lf 14832836769)) (node (lf 3178765) (lf 120953527566416) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 900818886352863256) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 1135017065582329928) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 111062083518506) (lf 8255283307) (lf 8255283307)) (lf 3227975)) (node (node (lf 1319063) (lf 6863008536317934354460) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 13154115652) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867123) (lf 120960775323736) (lf 68727597867123) (lf 68727597867123)) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 107214866645050) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816619585683) (lf 13825114190) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106505241) (lf 882780298319200264) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975708) (lf 115454224498748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1204243) (lf 9297969740255699828752) (lf 1204243) (lf 1204243)) (node (lf 67623924883483) (lf 8043645207327418089526) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 10537361547) (lf 963875879145439256) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 1080981565829988436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399517284) (lf 12348686392) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162451)) (node (node (lf 10805813393) (lf 900805693018800156) (lf 10805813393) (lf 10805813393)) (node (lf 130855776895118) (lf 16376127604) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135041812513980596) (lf 9002956957358282653738) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 878304192388087836) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 11677630510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222074355730) (lf 990907373118521426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305946681) (lf 882806687403638840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624369291) (lf 117660831383638) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 810743596075876398) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 972852292208951304) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 972885277557784644) (lf 2023615) (lf 2023615))) (node (node (lf 46732801155093) (lf 963849493148254224) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311901) (lf 981886981401952314) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 981902372551442456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933703852041) (lf 120959097626716) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913489) (lf 118760409858116) (lf 62129856913489) (lf 62129856913489)) (lf 3309923))) (node (node (node (lf 872488965) (lf 13422362659) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 12214501430) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 9002677715489687502856) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 1098979471933440056) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537246853) (lf 1134986279256260624) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 8855301945472603127860) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 9395732492) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 1044956066809086022) (lf 3195139) (lf 3195139))) (node (node (lf 5838675991) (lf 12482723864) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601592) (lf 8043744292016778559552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487820872) (lf 101166210285606) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473729)) (node (node (lf 990879889489035404) (lf 131951865233436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328519691862294538) (lf 81370236289044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7718199347) (lf 13556875338) (lf 7718199347) (lf 7718199347)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1135014320159031342) (lf 9597689991) (lf 9597689991)) (node (lf 1974417) (lf 12885590080) (lf 1974417) (lf 1974417)) (node (lf 135804250415315) (lf 9002776794681489833992) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329235005) (lf 945863679390810172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 66524816023605) (lf 1135006070466052148) (lf 66524816023605) (lf 66524816023605)) (node (lf 17181671584) (lf 9002920912068589207564) (lf 17181671584) (lf 17181671584)) (node (lf 3440913) (lf 134148204101712) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 981883680853491736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953868501719538221060) (lf 1135017065582624840) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943819) (lf 120957688315946) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 1269903) (lf 1269903)) (node (lf 14765605004) (lf 13556768842) (lf 14765605004) (lf 14765605004)) (node (lf 68727329169461) (lf 134155988795496) (lf 68727329169461) (lf 68727329169461)) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 1135009371618508858) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 138552290541646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426865689) (lf 1098953083654209544) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056891) (lf 7248412732) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 7379562399781945344016) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 981884780365381686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 7231952420594004721684) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 14698111123) (lf 927851479636181016) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 1135026961187029076) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584210991) (lf 12348915768) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 1581217) (lf 7896134290838605381660) (lf 1581217) (lf 1581217)) (node (lf 44535523123217) (lf 107758515421244) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147479) (lf 7231952437086679138354) (lf 8121147479) (lf 8121147479)) (lf 107212048072720)))) (node (node (node (node (lf 1204357) (lf 963877533110681628) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 11677925422) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 990910671653404760) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950812216) (lf 8560172056890246201400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944059559947) (lf 1135026965952036954) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098979476296319124) (lf 95665565368366) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820241098) (lf 9002956938666584981512) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067577) (lf 7969939303522319876164) (lf 8658067577) (lf 8658067577))) (node (node (lf 83418980840616371454885892) (lf 1080943083460100112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11658900734477227950108) (lf 900825484228100160) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047274567) (lf 9002920916466635718676) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 86322065875085) (lf 119854821228568) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502109321) (lf 74773166604296) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132323242088) (lf 134153572876356) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 688195) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 12214796342) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 9127297032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250203) (lf 8117540271112959230008) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 7084252365015470014480) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 900818887158333492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 118756651761676) (lf 2072797) (lf 2072797)) (node (lf 3285391) (lf 9002956974950468698186) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 688152) (lf 12282159239) (lf 12282159239)) (node (lf 12953526433) (lf 1135012667536113728) (lf 12953526433) (lf 12953526433)) (node (lf 132506789388489) (lf 11140726822) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 778273) (lf 7084360458003596869660) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 1044916484390510612) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 14764703824) (lf 16443662515) (lf 16443662515)) (lf 3228021))) (node (node (node (lf 11208417415) (lf 963877534721294388) (lf 11208417415) (lf 11208417415)) (node (lf 92484965266054652776169490) (lf 12885884992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108004270019068054) (lf 7231952413996934955016) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672658288700) (lf 107759387836476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035389081661512728588) (lf 138548129792016) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 105565532897460) (lf 9298140896832749518900) (lf 105565532897460) (lf 105565532897460)) (node (lf 876647) (lf 97866467393556) (lf 876647) (lf 876647)) (lf 3195157)) (node (node (lf 1269787) (lf 837769590141796376) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 1135020364117213262) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 11945869362) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 855771900466610318) (lf 837755300651417628) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 44535523139655) (lf 14094426194) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676543674628493180980) (lf 91266713354278) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3441021))) (node (node (node (lf 1138699) (lf 109964249694280) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 983124) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384969) (lf 7969876220142187741192) (lf 14564384969) (lf 14564384969)) (node (lf 1007711) (lf 1098993765584617532) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 9298023783451228373008) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 981884782378696758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 8560117993903508357140) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 109959216431128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 9298140915524447191126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 13556596796) (lf 16175194343) (lf 16175194343)) (lf 3539287)) (node (node (lf 1368227) (lf 1080949679992766492) (lf 1368227) (lf 1368227)) (node (lf 1513254010252492816) (lf 972885278027612228) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577880279) (lf 945853783786258482) (lf 16577880279) (lf 16577880279)) (lf 113260637044760)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 12080283700) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369477) (lf 76974940848136) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 972878680487936056) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094371930116) (lf 9663873040) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772796967) (lf 7084369478396991160372) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 1044909887589253128) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034753) (lf 972885278900027460) (lf 8658034753) (lf 8658034753))) (node (node (lf 85771907383428) (lf 837755296490422296) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 7896134310629814681664) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1098959680724140052) (lf 16577798375) (lf 16577798375)) (lf 3244349)) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760746287240) (lf 666609717040283660) (lf 118760746287240) (lf 118760746287240)) (node (lf 17248952553) (lf 15570108486) (lf 17248952553) (lf 17248952553)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 16107044899) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 12482936890) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 9127460872) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 8560280143281303289912) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 702640714760290320) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 927840484922605620) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 7453286323483111211020) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 1098993765584617552) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 983064) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 9298086864632337252424) (lf 581699) (lf 581699)) (node (lf 128108541542600) (lf 134151559610406) (lf 128108541542600) (lf 128108541542600)) (lf 3293509)) (node (node (lf 188431) (lf 7896017197248293535772) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 12819300408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 120960372670546) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 1135014320695902262) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617462112403) (lf 119860189937736) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106603593) (lf 7969822176946659196936) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105067245789) (lf 127550328717372) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731940489) (lf 810727103401459728) (lf 9731940489) (lf 9731940489)) (node (lf 12886417588) (lf 837769594302578742) (lf 12886417588) (lf 12886417588)) (node (lf 106994141370981130044981282) (lf 9932767252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 6107127819) (lf 100063611633688) (lf 6107127819) (lf 6107127819)) (node (lf 56630687948871) (lf 981897976518230094) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 12348522552) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244369)) (node (node (lf 4362346525) (lf 864776895999770652) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929432590) (lf 15570821224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 7969822195638356869162) (lf 138554908754148) (lf 138554908754148)) (lf 3383707))) (node (node (node (lf 5033517067) (lf 113260637388878) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 14362280022) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694811) (lf 74772159971336) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105595) (lf 107757508804676) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 927820693713305616) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 7600923351756606799930) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 972858889278554132) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 33537319477269) (lf 981897974504865816) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259986953) (lf 1080983765390327898) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 14764703804) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 30239724199943) (lf 981870488727535644) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618231379) (lf 111057050353734) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 101160438956088) (lf 16577650871) (lf 16577650871)) (lf 117660831105048))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (node (lf 127005875298439) (lf 105564793733166) (lf 127005875298439) (lf 127005875298439)) (node (lf 102157552558725185994768402) (lf 7248535622) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440295481) (lf 101162318004280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476787339) (lf 13087211604) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 16107110512) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 8560199052099731406856) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 7748542345840383574084) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 1134986279256752144) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860061) (lf 9298086856935755857978) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 7748515297854340235284) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 51131384569869) (lf 131948912214040) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 105015306608690) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 111063828348996) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (node (lf 1392780) (lf 105565330604086) (lf 1392780) (lf 1392780)) (node (lf 51132995624981) (lf 666607517010395144) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 972878680488017976) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 981863889643962384) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957911) (lf 7379562419573154644020) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 9002677717688710758412) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105537) (lf 134148203872326) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 11677319192) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 981890277923520576) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 9002983966861419020308) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 990879889489084564) (lf 10469670940) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175328519692063694914) (lf 76973062479884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 118760812511306) (lf 7852679219) (lf 7852679219)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (node (lf 16174669969) (lf 138550948364346) (lf 16174669969) (lf 16174669969)) (node (lf 65426781003847) (lf 9127690248) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889492541) (lf 1098979471933669432) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 963869282075836468) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181671640) (lf 7748515293456293724172) (lf 17181671640) (lf 17181671640)) (node (lf 3244301) (lf 1098999263142838352) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846089) (lf 927840484519739416) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 963880279473832008) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 11409162282) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 14765605060) (lf 1564742) (lf 14765605060) (lf 14765605060)) (node (lf 68727597867093) (lf 14496399448) (lf 68727597867093) (lf 68727597867093)) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 963877535123947578) (lf 110510650499205) (lf 110510650499205)) (node (lf 6863008549520194945170) (lf 117661569302606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 74772159889416) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754468946140) (lf 118753162035260) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1543675923) (lf 7084369458605781860368) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 864791192066850870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 6789203541226405904404) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 12550643867) (lf 981890277923356696) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 117655797940308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868452) (lf 115461069619256) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277139)) (node (node (lf 12953329821) (lf 8043681221830785957916) (lf 12953329821) (lf 12953329821)) (node (lf 15973605518) (lf 16375513183) (lf 15973605518) (lf 15973605518)) (node (lf 138554908639412) (lf 8560280135584721895466) (lf 138554908639412) (lf 138554908639412)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 117659421818926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 1044950569250971730) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 7748515317645549535288) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624500363) (lf 1135024766928781398) (lf 13624500363) (lf 13624500363)) (node (lf 101167217918100) (lf 6863008546213539004462) (lf 101167217918100) (lf 101167217918100)) (node (lf 120410684874907) (lf 1044909887320621064) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 1044942872669454404) (lf 1958079) (lf 1958079))) (node (node (lf 46732801187861) (lf 9298122862643030704144) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810909) (lf 9298239979323086733370) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 945837291111759892) (lf 16443547845) (lf 16443547845)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 117655797940248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874249) (lf 666607518017028104) (lf 57729796874249) (lf 57729796874249)) (node (lf 70926084186217) (lf 120959433146436) (lf 70926084186217) (lf 70926084186217)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 117659958689846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 93467615510536) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980598971) (lf 7969939296925250109496) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155205) (lf 85771570872336) (lf 1155205) (lf 1155205)) (node (lf 100617327796375) (lf 864790092555223092) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 127550597431366) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 12885426200) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 963875881427320896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040712) (lf 11140562982) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506497)) (node (node (lf 270363) (lf 10469965852) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 81370236370964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 134153975529546) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 98961684070435) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 117660629778496) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748119) (lf 7748434226463977652232) (lf 119311441748119) (lf 119311441748119)) (node (lf 68726792364093) (lf 972885277557686332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9346855575561) (lf 9664364560) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279119897) (lf 8043744285419708792884) (lf 66524279119897) (lf 66524279119897)) (node (lf 17181638816) (lf 990868890010124300) (lf 17181638816) (lf 17181638816)) (node (lf 3457297) (lf 9002984000946279481426) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252196339615170568) (lf 1080962874132037656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940559313576148996) (lf 963883575726997582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 11409391658) (lf 16040943787) (lf 16040943787)) (lf 3195211)) (node (node (lf 1564827) (lf 7379535384781250838556) (lf 1564827) (lf 1564827)) (node (lf 120959836651660) (lf 655423) (lf 120959836651660) (lf 120959836651660)) (node (lf 112434676557187077582389300) (lf 16375513196) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3375485))) (node (node (node (lf 109960357789828) (lf 1135014320964337722) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 14362001492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426767385) (lf 882780298453483528) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056887) (lf 134148203872316) (lf 1056887) (lf 1056887))) (node (node (lf 5570256915) (lf 864770298930003984) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109979) (lf 100063611879478) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 828743700665794580) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 12550627467) (lf 109956800512024) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 131949449314388) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 134152767569976) (lf 7449960527) (lf 7449960527)) (lf 3408215)) (node (node (lf 319523) (lf 8043708243428550230044) (lf 319523) (lf 319523)) (node (lf 62127843434513) (lf 120952655151164) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 9002839868166017318962) (lf 8121147447) (lf 8121147447)) (lf 1135014318145765392)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 138550143057966) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 118754504335448) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643491687329514818043960) (lf 882806689282687032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1206973497100812292) (lf 1135039058432458864) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134152566751380) (lf 981880384332185646) (lf 134152566751380) (lf 134152566751380)) (node (lf 990912328639266970) (lf 8560262102494514708488) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067569) (lf 8117513256112264724548) (lf 8658067569) (lf 8658067569))) (node (node (lf 99516339626131) (lf 1134986279257047056) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 8043681241621995257920) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 945837291111841812) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 121506572230805) (lf 1135039055815114776) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595131529) (lf 990866691188293640) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132323242064) (lf 655430) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 1597524) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 138550679928886) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 107761266884616) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250171) (lf 8560262128882793775160) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 7379400270195359711248) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 8043681235024925491252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810589) (lf 127552744914956) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 8560280153176907939914) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 14362001432) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 927851480038883400) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 118758396592166) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195205)) (node (node (lf 221207) (lf 7379508363183486566428) (lf 221207) (lf 221207)) (node (lf 15772377291) (lf 12819152934) (lf 15772377291) (lf 15772377291)) (node (lf 16577880275) (lf 15570108496) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 747680011046158471) (lf 927848737836482614) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 92487031301390908245950482) (lf 138551351017536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254427492502) (lf 828737102924939272) (lf 135254427492502) (lf 135254427492502)) (node (lf 114852675792889672121417788) (lf 1098986069003108412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035389081661512728584) (lf 7084360451406527102992) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 105565532897460) (lf 9298239976024551850036) (lf 105565532897460) (lf 105565532897460)) (node (lf 843811) (lf 101165002326036) (lf 843811) (lf 843811)) (lf 3293461)) (node (node (lf 3959660571) (lf 864791188308672536) (lf 3959660571) (lf 3959660571)) (node (lf 13490495621) (lf 963883578008715342) (lf 13490495621) (lf 13490495621)) (node (lf 1126030764498567338) (lf 11946033202) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127)) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 14093639762) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187076642734132) (lf 828755793951522858) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3506557))) (node (node (node (lf 2885787659) (lf 981894683016511560) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 16912449620) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564376776) (lf 8560172030501967134728) (lf 14564376776) (lf 14564376776)) (node (lf 974959) (lf 1044953867785797692) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 7896107262643771342864) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1080963974181027894) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 828743702544842772) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 1286173) (lf 1135017065582231576) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 1080981566367072342) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 655420) (lf 16175194319) (lf 16175194319)) (lf 3178841)) (node (node (lf 1400995) (lf 85769960718364) (lf 1400995) (lf 1400995)) (node (lf 12396716465226540187664) (lf 990899676537126980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880247) (lf 882806686598266936) (lf 16577880247) (lf 16577880247)) (lf 113262784528408)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 15772115115) (lf 117659824472116) (lf 15772115115) (lf 15772115115)) (node (lf 64327403610195) (lf 81372987424776) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615731) (lf 990893079265853496) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731940491) (lf 810727101253746704) (lf 9731940491) (lf 9731940491)) (node (lf 30239992635415) (lf 819754096281436212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 9002983993249698086980) (lf 8657969217) (lf 8657969217))) (node (node (lf 98966516703378) (lf 864776894657298456) (lf 98966516703378) (lf 98966516703378)) (node (lf 516143) (lf 8043708263219759530048) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 7969939277134040809492) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 127556839309448) (lf 12818939916) (lf 127556839309448) (lf 127556839309448)) (node (lf 140753663541480) (lf 884806) (lf 140753663541480) (lf 140753663541480)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 16107462768) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 117660227125306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 115457848393736) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084845) (lf 990893080339775544) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892722831) (lf 9297861653864642740240) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 7896134304032744914996) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 7969822179145682452492) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 1044953867785797712) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 16912449560) (lf 48929945346057) (lf 48929945346057)) (node (lf 614467) (lf 963880277192114248) (lf 614467) (lf 614467)) (node (lf 131957033582792) (lf 101166478721066) (lf 131957033582792) (lf 131957033582792)) (lf 3342661)) (node (node (lf 778263) (lf 8043591149838238384156) (lf 778263) (lf 778263)) (node (lf 14832722117) (lf 1564732) (lf 14832722117) (lf 14832722117)) (node (lf 16309182643) (lf 127557442535506) (lf 16309182643) (lf 16309182643)) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 864793393975787578) (lf 40133852274697) (lf 40133852274697)) (node (lf 133602945179827) (lf 131954818023496) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882133) (lf 8560117987306438590472) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 7248330812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805715085) (lf 7896017190651223769104) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 115458653700116) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 6107389979) (lf 864793387331960856) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9298140911126400680014) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408036) (lf 107764488110136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260753)) (node (node (lf 2214797329) (lf 8855301932278463594524) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 15570108511) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 8560118005998136262698) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 1135020368882270286) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 138552827412566) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 972852292208869384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 972885277557702724) (lf 2105591) (lf 2105591))) (node (node (lf 12013756563) (lf 8043708236831480463376) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 864793388674187322) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 1098959680723976212) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 33537319477261) (lf 113257751363608) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933703852101) (lf 1135039055815180400) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 15570108476) (lf 16040911055) (lf 16040911055)) (lf 3440987)) (node (node (lf 10847144907794593103878) (lf 1080949680529866780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033483997203) (lf 115455096930374) (lf 50033483997203) (lf 50033483997203)) (node (lf 1112522164304265398) (lf 945857082320977976) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 119859854393368))))))
set_option maxRecDepth 524288 in
private def p23446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c94389400f8f0a003a3b0c7850ec11eb63d787ac8e0f1ebc38347718f8a1dc23dbc7d30fa11df63e9877c8e371f4c38d47898fba1e2235bc7dd0d6d1dee3ee877a8edb1f743b647198fba1c6238ac7dd0e291e9e3d387b68f071e9c3c1471f8f4e1c7a0b0c7bd02c11d763de875c8ea31ef43a8471d8f7a1c72363c7bd0d8d1de63e687788eb71f343ad46f38f961bca354c7cb0d511d963e587648cf71f8c33d47db8fce19ea3c7c7df0cf51e363f2867a8f171f8433d47898fb619ea26ec78b09b91bce3c484dc8de31e3c26e46ef8f1a13720e0c6f103811bb637981c08dc71bbc0e046b78dda07020b0c6e302c1003e35b800e8d671acc00746b18d62003a356c6ad001d1aa6354800e85cf0c6c17342e986360ba223fc4bd08fd112625f8448889712fc22543dd89820f721d4c33f07510eb619f83ac874f0cfc1d3440b8682102a1adc34306b53dae0fa8f6a9eeb07dc7ba4f6586463d927b8c3471ee13d6e2a58f5a9e170cec7854f2d86363cb2792c33d1e493e762868006847f0c9c11f43bd868a0ef22f3c1f90bcd0ad619282b485730c9415c42bb864a0aea209c34708250bee19182fa85eb0c8c17a42f386460bca107c1f5041d082e0fa820a92af07dc4ab426783f2099a135c1f904d5106e1a3841a882b0d1c20a420983ea0822159c32505650ade19282b684df07e4137426983f209a2136c1f904d9088e0fb822288330d1c20c4f2783f23c9a788c3251e211b7e3e286de9f3716446b24f99806e0d422efc4eb0bbd1dce3c387728e2f1f1438b4f9784320bca74ac5d306a2347e39e87b8818b03ac7aa40c1818a0304014435186760d42684cd09083e10dc2198d069a13347c21684291a11347e68f843f1d293e565248931058a28a220bc347082d3e4e0ab818c9f2310b474b4f8f82e202ec0ea46eb8e661baa7c6c15f0c4e0ff423f435b807a0d6a7c5c51f0a793e262ba857309f51f0e3e287c29f0f3e1c49782c712553e1e16882c9144d3e1628f85389f0701447c0c03b00d13a7e6868e9f08423a627bfcd291d4210ac7684f55867600dc0898f5506a13df617f8a44882f16fc20b4f739ee624f27bdc6a10cc53de62fc84569eef33fc73a842b1cad105e08184169eeb0d142aa84fa85ef0c8c17b47018e4a1c027b9ca55058a28d27b8c0f908313dbe01d811d1edb00740344f6b80a2083a7b4c5230a421a4212bc1f304ad3d9e1a380f9082d3d9631782f69e531a847944cd1868e105a3ccc7990d831e143604ccd857204d40374ccb999633341ea8cd09d0b3a1474583d51d253d8e0fa851f04153d8605a822e85f30c8c17c4aaf82ce06a22c0c5810afa13ea1a6c33b06992a7e0f88077042d2a7635284ce92a3254474d837d1cfd25461c483711d552506160894112a22a741688a9e92a30b141648aae92830b044a88941058e250a7afc6970ca93bc619f854b1de23d6a7aec0351eb13d6e0f8807d042d3d6628383528e7b1e1439e46d78f0a1b5a7abc59d0b361a427aac73f0db31c9436c4f5389d213ac31d42058d121a1c34282050576074411f433986421a9c0f683389ea31a9c2664f4f8ada0c7c05a822c9e9b1a641974f4b8676141c1a74f498a0a192c2b24f458d4e3d127a3c07d04291c363e5870c9e8b07b42674f43817e038a7a0cd930a0a365279fcf3f1d2214247664f3f8a0a141c74942a3863a0a8a79ec6bd0e6d3cee018834e9e731c9c381c7dd0e053cde0e481d301c51b9e3e986e69e6b18ac31484fa841b07d41064f3386420ce2798c50b0a713cbe0ac848087d303241f44f2d8c4e057c1734f2b864618dc794c5730d213c9e2df810304d506b62d785e2835706ac0e181ac9e3f137478f85649e4b146402583649e47022c27784ed09d2088c0b580288d7b1f3435e4f218d561cd278fc79b0f961e2278ec5911e37151c2b04f198a92158278bc64b09a13c561a785651e271ce43cfc7bd0f3d3c3e32585d48df73c3c37d46b58d6a1edc2ea4f118bfa04e415b4e37870238da3a6c74d1e1f1f2c39a4f0d83420472785c509006e10fc1a94f09885a03b408a4f078e9a1f2c3624f0583060272781c1510c32159e37087870f8d158e1cc8070824b1c543ee87be823f18b424c4073824a005408f407180e6004403844d18ace13442b14f018a8e1592003c34307260d6a002c007000a3c02335c0f501e607521f4c58307d119a6334867d0cd53b760fc828b1db93c062d382568e931e143a44eff8cf616643ed87dd0f511d063e5874c8d571aac3a04efd81ee048277dc7410f961e426a2c5490a8e351277cc7cb0df53bde3a1874e8ecf1ad43b347938a2a0d8a357c6af0f251d0e35787429deb08946a34ef386860d6a778c3ab0d731ae437f4eef8e9a1f2c3cd4eed8d2e166237bc7cd0ded1d4e07b81228d731ae43a94eeb8d36185237ac7cb0de93ba638786fd8f7a1bf2367c7af0d9d3b9e099813700513b9609a813100513b8e0b484989dc302d406b4edf87620f924aec7190fba1f3a198c3190661255e04382330445179e14380f704d517862f384e30bc10b064ae82c1059e0b0c4ab42c192ba2b9c160896892bb0b3415f82cb12b93b7607b85b504d53b6e0e381cd03513b661b78389070a31fa76bced71db23b6c6c14ed79dae0a041398d5a9db709dc6aa4ed99aba3b5e6b7827b1aa53b5670285911c0d) (q (ReplayFast.packedGroup 6 0x198a36bc43f006e0c8c19082850c963c3c5528ab10f720bfc36b50cfa19e1ee2869cbc30a0e2f82868c04b178d433e39e8f0aa19b13ac271853ca1971cf41a890c986d201c2609c0e518253c3e21685a51e1d020e19183270105431601c80dd00d5430e193832104a1426602490c4976f2edc34786832132167c19383212185431e28a859106ea14ba3bac6ed0eea4162862c3d506c5430e0558250a18301e41d550bf8a2a14ba79bcffd1e013bde77b83aa976f2edc84c906f0d1e1a0c19383211e6e167c12850bd8b663342003c50b000d304e0768323064a420c13785b5182542ee01883511e7a018285cc44319a11b0636090aca16f0c8c19290b581ee09ba859c12d020242c62b3814ca15f120c20940c5887e0312856c04900c542ae16a8bbca15309cc5df50a78022007409050a586460c941938209003a09bc275820a8107020c11150a380ee025a850c323064e427e2aa808f044542763b9878ca13715243795099a1222eda36bc6d70229425e19283210f8942562a583aa8e8f1d9c3a35093898202e40e046ad8e861ab2450c8a1058e228a848c325064e3d8a847d00903190d7e28a835ea11b16442b0508b80fa152c1d6508980f2026a843c2ff061a2c2a842c5b30bb9420e1918325020616fc1374f9d80863e722afc79f0abd1c2e38587daa1030bfc552507f85c22a7e2a48a9e936726d44d98301138541f61be851500920d9283dc50f06b541e62d680f1081141de07c8120a0eb143c839c39506b541c61cb850d06b50b56192832105a941be192832720db0144104505988ce4162835c30b0f7941a618d86250f1140fe0e381cd207d3f2e34f81e31f9516e62de85b887b702e41ed5067815207940d4506582e618e424c5063817602f4014500d8d464032830cfa10665417e0ab862505cd417625a905c9ea307b47a8505d8d46199a82dc1eb099d416609685ed0891415e12985c3052d4156772802904ba0ada829c52b1515414609c8458820317b430a40fd820203f40ea4f5f8c4612847af504f83c20c2c34c82cb065d41360b483b70935400e02f9002a097160c06483e6a093010c090471b8e361ca2812d025069d12063138480a08f059c7b250458b6a178a2a0c1e31e9e1a7c3818727066514fe29f84df0a81410e0238200a083017c0a8503f8162068a81ec0f704cd40ee09c8456a0730d1c1a28496a0670ec481950378b9a043c6945035825e17cc78a50338cfa1a0424d81cd07c940c602385171e5140be3758654a05b056423f502b806a0d3c814c097204f1b2439f50258a62408e3578736a03b06ac76d81a9203a038a810c1e91fc9407e0588aaea03b00ec03281649fa33f44199501b8c6e087c17c4ff586463fd280cc03b1e5e00a280bcf2f00d1405636f872b06653ede3168fb6a02705a425781a8a023138427885e2a01f142c2f1500d896a1332805c1e9096e3f920c7c331031e4026374872ea00f02dc06a44b98d4612e2802c52700b20e7a7f3c1571fcd05960b1816500513f9e1838fe6a00704ac0a8474b82d206a2369c6d30e9540062d98f668eab1df43aa4fff8cfe1a143334ffd8d921e927fdc62b1ff3088c1134ff78bea1a421edc57107b53fd631982f70b7316e43484ff38ae208b27f8c1e7155d3fbe2a982229fdb18b425686669f7f0c347df4feb8d1608fa7f4c4b50ccd3f9e31282e89fcb1a942664fe38a1e3bca7f0c6991fbf0cc432b8fdd8f6e1ca27edc05f01ad3f661d283da9faf1a8c25a8fa29fab1c0c3654fd3865e3f467cf81509f9f3b9415c4fcd8c721272052c1090299027e052809f00513ea62b58fa89f970cc47d080d48dd71bac3ec448182be12027e4c51f1f8f01441064fc58af2167a7e1c51f04193f0609681509f7f1a641984fbd8ad60f6a7ddc1cd01c53ee60ac84a50c4612027dbc3b109353ed60f484b709993ece0b9863909353ec6084818c9f5f07747d6c69f06613eae25784cc9f431b4439744b989723e827d4c0b707b53e9e285853c9f4b1eb42cc47b18e621ec27d1c1eb09993e860f484cc9f3f1b843974f9782b2188c7c6c3fd08fd3dce12480709ed715c41174f618a3e3daa7acc7670e753d36311847e9e8f02a40d24f3b83d2133a377c73d0ddd1c0638086f09e5f013402781d49e53003c3774f1583821e32782c57707cd3a562848e949de315dc2cf4ee1816e035a74fc1030b7e09b2666c011003a048a3f3c6550a0a195a3f2c33b1e291f8e1928ccc8fc3342474f47df80663c123eec3231f2d1f4e25e8f8c8fa318ac79447cd80fa3bc23e5c31f1ec11f167c38f728f7b0c647a647af86763d623c9c33b1e751e1e2a58f468f0b12f47974781867a1e4a12ac1f304a90cce18c8332845b0c7c116421783e2085a10ac1f104290ebe19f83ae8e67078c770435f867a0d7a1b2c33d06c908060f7820083ff07bc0ff422f863e08ba1d5c33f075509660f98258865f0c64197432d86320cb2195c31906550d3e19d834e86970cec1a5435386760d4a204c34108110d8619e836086c70cf41b14367867a0d9a202c341080910361a0840c880f0d042034481897a12021edc4c107b51bb639986ec8e631ccc398470b8e661c2a369c7330da507063c381c08dd31e1c37447578f0e1d5a392c7870f011b463c386d08dc31e1c37047238e4a1c8a364c7250d911b0e39286c28e27) (ReplayFast.packedGroup 6 0x3ede183905e9f5718bc82e4f5d83d23eaa439c4b3209921b60ee8fbe90bf07a480944b189623eda40dc33b1eb91e1e0f88786901f02fc782480b901e202c43682ff1035202e180830d1015203e42f8873060e203a86fc3750702361210ac0770a92085286ec4f909ee3b9c22b501d83ca40721dac3b501860f8a81dc5fd2075436e28d851d0d2143662da82890bc52a4e28f8a92854717bc15150d78432257a86ac1e90991433e3188169081e12cc24c50b78a9a0ef263ec4b3083131de1958f390f9531c60f280bd03a931be6378c71219e0df485b4c7198de31f4638837518ed31be63790cf21aa42da637cc7d18dd4356867838f1cf9434e6db83771b3942de85b8e8ea19f0e0c86750d186de0e046cb50cf87120dc475250b7871e0ddc7414c7da16e323c1b78c7ca16f0e041b58c8084db16e413650ab817e07523fec1e102991fee3fd87fd09f526d60ee81e303c2226a4b1c9b521562aac0838962a157043c0848942936b247c4da810d13b915ee2bd84faa15312ac1d89033a06613340e181c709361a1c1f243dd816e0fbc2b583dca14707b435384caa13716d42ee509983ce3cca841c5a704ad41461b78f98a08b1db43df503d807240f2821c02107791bc628786f0a07b01447f94bd1807a2f4235ec6bd0da9409e2af87389dfb0a1c77e502381ee00fc0904ff381ba01a27efc0411de514b63c8852c9e3f145478f4fbb83e213fc84d4fa5829a3e7c19742a181e216b41504f298e7e1b248514f0d8126089a609c3d517752f961ea879b0e820eaa5f0c03b1eda04825eec5ad053a095a5ecd027069d2f5601d8bd180a201ba5e5c0f704d92f1e04983cc978718445dfc7c30f152eee025851906c51ace3b386b28d6b1ad439d411382261cfa5dcc08f0aaa0ef25d4cfdd0ca52e7e05c8ff28ef31de439b4b8381da16947944b0b8d8e1afa57fc69f0ad6078c1f78aef86663e943964ae79fba1952571c0f90829257e31c817305f11ece186830712bd001628487b30f721c3439e800506a12b7634c86231fbd2b6e1a5852fa04614ba56cc1c31f7507fe02581fe938f147c4e34aa58d16167a005c40900160d92238c60908e12a6e352859e952708c41064a9180f2025a1d5c07907552a3e28a837d00920d8a1d5c5470755272e28a837d2131271e152820e938b145c82149598a2a0df429841138db2044a4aac5db0cc51ed6046808f05f11c862fe90508dff08740b782f28de30a2c82242d5851a0b5236bc4831ee11a2634e832f01061852332cfbf0d6e1c9a0c7c1dd031d08ae849878c82fb003412c41238a921592041c7310f91003e36b8bc3173e048c8558bbf177a2eec138800f17520a345f285090b4e08ac0be8bb901062f842a187b482fb2ef41468be50456142401f8271177e1a24191868305c205f407286f1023a06843328b0a8de30c8c190864d17b206844e8830d15fd05f617085a704b21c343d9817c845700fc214843917aa2f6407c8f0c82fb17543258be0801f2efc5dd81c9039e041414b817d034e08ac31e8c13006e03ac19d8bb703de0b841e18bcb00fa3d6c37f90d1001d0a8612c87130de108ae5f0822b0a86152455242738e921c82115c507006e08aa0bec5c3006e2efc139842b086a2f542d9817d1772020c5f0854309c2141c2ee863d04571f945e8836b178d05f619182e1133e0b845db8323064a0c9c190810902fa05e41158a8f15222a4c15083178d3a0a7e30a87c90e620cca115cb83176e0c8c192822b12aa2edc18b829f03821cbc191832114722914387c69d066509ce075827104e613642698be1207a2efa139cbbf04e203ac3878bb905c200dc12c871304e51c3e0418be10a86141c81e42738e7e1ebc5f04123973e25640918bbb176e0a7415e8323064a0c845df8273051e1c3c5ea8add15ce108c17f8bd90342272a139c273176e0a74191832515360b841128bb88e1f2eec1478adb0521048e5dd90a917762edc14e82bd06460c941908ae302460b444a08ad90e1e2ba42e38be515b62f545df8423060e2f640d089c68e1f2f845dd863d177e0a441708adb17722f5457785ad01e21e6c386825682472b8c01f8bbb176e0a7415e870f17ca10a421c8bd517b203e40d0829102451c3e5f08adb17aa16b4078842304ae2f6438781a10f3e2f745df89c505c2304e5dc808315bf138427885dc938b0c8c192832115b22b7c18689c497bb0c8c192863d177e2bbc5dc82e112a92bbe28380830a86159256dcbe10d121a0c0e780f90b66106456d8bd9093642845dc866706460c945df864f05c22b7a56dc5b301f210645f083230d1e1a0c1928bbf09622f442ee84e10a16020c5ee859f177216441708ada95c72eec5db829d057a0c8c1928ba9085610fc5ea8be50b662efc1478a9b0bc60b842708aa581062ee24accbbb176e0a74192832112b22b8c1688aee92b32edc14e832512b11b5e84190d317862e7c5ea86d704e22a945f2828b1752304c2158ba9177e08945dc8be10a9240f601b832306420d4c39f87390db21e7c08a8565061a3c3e1838afe954b2f848418bd521a62e7c36b827117862a9485b8ba9219e3c3c5df4aa597c213c40418bb90a92420c5ea84290b4a09c45df87b58c9617543da879f1e911b5e8418323064a099c81e826901ca16d45f28bd517862ea45df8aa50dae2f82552c6890d06))) (q (ReplayFast.packedGroup 6 0x12469951b599da33e42148cf09eab03b42158f54a3670a648c78290a3630a648d7c2a5052d46b61e28666a357141c2818dcaa35314841064c738a4208e41064c4f989e10fc2158e32989f38642168e0e985b16942d38c4e985331cc6128c29085230b2639cc73087e10ac64a4c7398f610b463951a7807e2d9a8d2c5a50ba9468e1fe81091a2d468652182ff1359467e01281f9233b047414b519785fe465a635ce0d18b20e247154c65a33a31ac632838118cd46768ce838f0712392a8cece53070639aa8bcc5a50b9d16fe2df9178a337141c7a044638bb6144222ec45d08c5466634386810ccd465e0ab818e9c17449c1c083751c154656164915ea3273b546fe4b4783c20b448c846178d3a185c19944658a561662231c46308ca2d0c2308b469a1734842148d0aa3231a7c19945978d3e165a8c7c0f70239437686e8594a31b050c675518b87620f8a884c017004a07e48c04c7f838a07440714b1181560f2a32bc62502ae195a375c62302b2129423f46578dd6195a501c26f052d27565018301061a2752501ca0305fe2c422a7c68f0a9e088c63f808703a9413e2e48617209d43ae25a83d08c2f020c30b4fb1810643aa74fce9f0e412c060258200820304b4884810091d70c2c58048b5894e3ec2459c8b3116a0c1c47549e19ef213ea181c303060a2782459c301061a22ca8c4c0830201461e0f081d91169461671586091c59460e7138ec30c163afa574cab105862ba28c0c11d051d2c061828b00a2f3040c20c48aba2f222ac47982cf114522ae16582cd115545e651188d705a2227a7f4c25b22f20bda474c955099d239e34386811fd1228647488a105a20b2447348e991e622ac16288e8a2fb070c2664c8d991a45f4713510b98ba389c1bb8e1ca1e7097c2e050f1822e068a751c25b0dfd325e07d910a98ff022c8bf432f8d3a0cba583c2ff160d2d9e07c811c939f0c044e74b3f817e0f8a579c69d21e102f605e8056931f1a74879497592ea263c1c7837518fd263e64b83771d5525d66468ea306fa3afa4b8c5ed0bde2bca232c46d08ce2cfa231c96f12e2117c4ba445d88ba1194237846b16cd1176231898908ba263a8bfc54f044545f60a08d189bdf142c8a54deb84f237ba4efcb3313be0c1c58049d79c1233ac13e8dea8bb317647bd42fd85fa0c2418589d6a2f7006c1114081810201fc0ea517983960ada8bbc021023945d62e485c7137545ae164916aa2e70b448b946b78d6e1b6a8b9c46d22c145c61a39065112945be3b9872e8b9704b42f6846d059e172a8b6c5ed025a42c68588618a2d71a540ec846d0212171c8af51699336459e0848a1ca2cb0e541e3516383ba0c343de808322911ade0ac86b6a1ff076487f832ea2c304240f0830d094e1ef487fc72b0e5e1b7c37490fea2bf04ac2f79124a2bb0b2c51150fd856e0ad409a820c8dc743f43714a95894e2a52150c1f30541456e0849124a2b3059c8abc25b05ed45560fa81f9056943fe87f814ca2a741a4312830722a31f3c32a514f897e3e5c311877d0f1d453628d8538a297146c29b457b8afe15ea131c26305ed452634a85c70c29451e25b8fa2a28b1a3c8a1c66b02393e961658fa4a283159c3fe4fa583c23e922e5c10d0b9644927d2c10706123e9289fc03f023919be1a384508c37097c15b46178c3619bc30b513d860218942e38654a277032c0ea51398b96172453b511988ae44642285137969a2d142e58abaa26b3afc746836f1d4544ce08689a6a263171c2e48948a25f188c0ac8a958caa1bae375818c951b2a3454a912d8b9a288a895c5c90b8e2872546c5c90b8e2a32894c1391f1d449e7158e1b06de38323e0c7c10c2944968588614a247096c788512182720aea4fac1ed201904be0978448938344844fa89c0a243041c0848aca93eb04344fa511f84b60a5a88ec3fd0891446e23a903aa23304cc20c5117a1a2362288ac25b1ec9444e12d8f6503960aea151c12b0545444624d849502da3342225c5ed08951f063db87c0a21f04ac0a64ed9895a126a4a8c9511db10276024809d217d44362f782c90c31442e07f81d4a213159c0a851078c9e192c72051058c7e1e22881c17302d61062880c1510ace1852561c1390571238e47183ed158507fe28c81fe92ab071422b41af83ba0c343de41938efa1ca20c8c191035e064a0a9c6870d0225520a7c1530362053a87fc1b7031943f638b82a29fa71a747e950fb80aa083a4c1c93b14a60b14519446388c611a44c14fd383c23f4a87cc04f08b143de0b982faa1eb011c79e50f383c243c6877832ea1c730f48718d88a1df020c30c4ed9992e3b6463a416182c21ac2876c6870d0212d433050eb8d2a172430a50e98026006c03750e780a2013c15d50e19abe438461947499e261eba37cc6f90e923c92872c36d1b2d0dc61b890e5186e0db461c50e586f60e1c6c24fc188ce3f021b8cc411b1a0dc46cc50e386e2365a870c3711ac11e660178c36813b1e640304099813a000c04c4f3d8062018479e8792977f2efc30c50dd8f861eaa863c1e5034542ce297834e822b0454006809aa1271efc30a42a186820a82846c46721651f9628387e4a0bf17d486e4c7783c631da82ec4ff2119400e0ef9002a06f129c81b50518a0e0d2a826c50320a1404e27f90c69e3b13fc78e4fbf863e424a7cbc4a31f2d) (q (ReplayFast.packedGroup 6 0x1b7437086e70f8e06349028619060e2bb415e9123161110165f3850907861ddc21484050ece1cec7858353006a2e723bbc4ab17ce12f45d8843f08ea2d041b58bfe8ebf0e0c5cc46d9a1b613ea296c017004a04721f9c01322ed0ebe28e85f509f50e9e1db8be7098212f41d984b516a20d7e5ae85c716bd045608a859106be0e9c5f384c107e61d643ad86ab0f3a0ebc1d48c0286bf14b45f3811506be00ac36c43a78a5a2f9c08a835f00560e9c36cc375071e2fcc8398b94874f2f9c08a835f0b220e9c3bb81150b2213045f4452d97ce04541af859109821b641d3875f0a5a2fa43bbcbf3077e2ff23afc6d90b2213041f987590ebe1aac3c183af242210bc600452d8a0230542968c028db30dd41c58c0087531924268435f8a020e045cb87590eb61aac39b83af1e9600d45d2834b0852483c5ff411597ce140408a8bfb07021b6421c8c0706be1aac1d4873518120d3c01a92068db314045fd838106961cd435583af180d11c625e84bf16c50ea626084bd07510ebe1ba835e822b045460b802b20e62e6c1c78471174e0f046048c0706be1d143a883ae88e300ac08a8c1720e62e6c1c784c101a20fd45e68758822b2f9c1c58471085e306c1e283bf174e302408a874f0e862f12238c38b17ce1ddc23843af875e1b623aec75d0e89481e1d29218979347ec1a743af898212f403e854b075d2e46351905a805700ac5e48b9097e31a8c2634bdf86ee30125e4c50d17be0dd45e443a789820e9c1f98bc18eb61d3a5c8cb9117812fa61af8be38e8a1d741f94bdb803a04725ebc39500e11dde5e6877688e312fc2384b9189822f8c2c883f317221d62296c51506be1824355852c979b1aac5e2c35f180d2f06015850d17bd2eae3cd8f009743004c034402b80562f125cbc4c10b220fca5c8c6ab06be2f221d4c7450d561d4439a83a900060d3a254c4751e89045626084bd241900ae5f39213005612a408a8b910e6e1d6c39a874109822f8c1d383f501a22e841e18bcc8db308945f444a989fa1e4c5c841158e761e0c08a8b9b172e10e490841158e6a1aac26084bf022a10e49038c02822b1cec3c1811524222f6a08ac4bd183612a43268bf080572f9c9098be309c613f426084bf0056011436c834b0e6a1cec35587410eca1e0c1b083a7080a48445ff8bfd18061b5c08a46d9805601145f184c1097e10e421f84290db21cd4355921a8db33d2c5ed8bab17ae00d48c38ba080572f8c90e86d90e6a3d2c01580688db348747c0811597c61d041d38bcd175610fc78580370e7e1cec36c86c90f0648445ed83c317422f040c082850229484625e9210a43b033426084bf17c60fd43ac875b0d561cdc7a5800124370d845e4521998362e9c1e18c08880b12f425f85a50809485e1ba8bf2a427484c5e252159d1e0472909c36b1791484632484a8a41f10e421f8c03230e2eba1d3c4c1097a151c1d3435f898212fc1af520d80f20ea24f0c34306aa2782905c6a5098d48263528ef0a40f01241b042578b5a095a380c54707591b8e016806081d307c438040e781d2039c07586e2a40b11bc8865203817e1a041f352018d4a15dc8ffc4cd038e0f9a8fec4e909c214f2134c5b904d144de89b912d156a17245a1512d8b8e44b22dbc5bb0b6e1a427f3c5f50d2216ec22c4d8b884a362a6dec4291b79257634a86251fce257432a51fb8eba1ce28fcc5b10b5e1a428c4c1e30d3a462419951f78c4612843284f6b81723daa830c333037a1cac36f90409c77078c1629015200538be0f190609c2338bc71d84291c2147d62f684670c3147ce22b91f183a20f9a783ca911e0e0eaa830d06101ad47be09685ed0d3a0ccc39586df0ee21f0c3fe9059085a1852225c12d08ce112a820c1df20813e7e7cf9190a3db19dc2cc51eb89a23ff404c51e98082479e2868ef2815b046405681aaa3ab475452d51e3a272478a8f2c4e10779478e5118a750b9a2a2a55cc52b1441238e0fa823e91b7238c55988d907d6236a559c3f107de2aca471c8e3157147861de862b0ccd3fae7f582baa3bf12dc86a51dd8ada11928edc1e30661119634d84648e17130418f85710e1608ba8ecc1e30c2d475e2d984129f970fbc7e551d594ea14ac53950f18a562a0a877d0ef0665029e0e381cd014e431c878811920c5474e343867d0b3d470629985351e690f6e5cf83db0eae1c224cfc301133d2bf64ed8afd060e2c8a893c9a114ae0c1c51c4a018602280211ec23d23850e1670683851c55382e8938e0b1c2a0dac71051a7843a47028c3c1a1234d3b660ef91868c5318b476c45d98c52176230dc5f70c350a8e16482a2958717f456148738c6a21ca8e8c6870d02146c33185db0a793ca62ae8f1306953a96794834e9d1f005400e806e9cfb07dc113436d86da39f41bc8e8e86db0e141b68ea4a39f005c00f806ea39b0db41c2837f1d4900162848004a397146c2c251c98fc2342421a841d1a49471e01d91449cbb0dac1c08e5ca38b05447cf832aa38701448d44cc7885a331a8e0c16f05f146fe01b8cdc800b00142ea51bd98d60dfc1c68c549e8707ac7a151bb8a42082a380c54b0e021e1a8dcca49234329841688930a33f46845294fad85120aea2cbc5971f591ec65438a5305a224ea2cbc7b10b2d425603e90949aa3005c8cf4d499aa2350c2148d48a35f46bc16d51b7808e) (ReplayFast.packedGroup 6 0x6d40df86710db9084e1f3802b0aee37bc0fec6e70702485a044c11507c611d433881bf036a12f433c802b074e16cc2da85a1097e0b544488893132a02248fc8327064a0c8c5db90a117162e1c5c282c1152e2bd458681fd01e2103408582130d65022625e802b0b6615dc0448def16fa071426683bf21e21b9a16ac671037e06d425e867900560e9c2d9845b0b861d7416091f90aee02246f78721038a133416a9125132614ac1df86e685ab24e41648a30858316cc2da85a1097a12fc1908325176e2e2c5c38b8101e2103416a876917121c4c1608bdc8ebb19c40df81b5097a19e401583a70b6a116c3ae84bd12711d7625e81090eba0af416882c91e222b9484c89c88ebb00ac2e18679097a06d40df86710c2a1f1c3708151208201647da88bb1f460f0c7a143a78b6a116c2e1897316920e9c36ed12502123ed44f343a7857a0b247888aea822b00ac8c583e7022a16cc31441158d164462035c3450a1e3bcc00b83a680570454015866100d600ac33f86dd0956045236ec95509911b66340867f23e501ae08a84c1097e01ac8548b5680d704540158be7098212fc36c86dd0b8e01ac26384cf095a071c76f8b5880d72f9c36e85c7022a130425f86a300d51b7626084bf169e42a408a46d9822a00ac34086618956131a0b6c16d005118d631a8bf506d6300231ac37306fe2fca314c45308a2074434583e686bf19fc26781c508a5045601584bd097e04541af8b7508e31a8c25a84c686bf12fc25e811517ce2dcc2e38b62822b00ac08a8be71e8a130425e835f038a071c0f484570d160f9c5a88b1f16ba25f44f7810908da1b621afc4cf0cfe1a04351845723e20d7a227c57f07cd101601d8b6686bf130425e835f16a10e9e1d984fa83db0f841f1868b03a7074422c414b82e63f32092d10d024a0a8a035d0a916b100ae015845b022a2f9c25e84bf00d62dcc238898d0b8e2dd425c86a313f604244c282bd05a22cb4046c1ed1e6501ae015806b17ce052c85484c1097e02320a5c6a30c5100ae08a802b17ce11d40e98661074e14fc5f381d30056045422d806b08ea052c2028661074e0f841af84c10eba408435284cd038640e424d86350ece25fc4f88b610212129c2278bf706d6300a330c40517ce00ac08a845b00d611d40e9814b09560f841af440597ce00ac08a845b00d611d40e9814b097a1a047da8661074e1314255840506be15dc36e8b7d132a27f41f8810912222ed405f9145238e00fc07146dd97ce12f42e38a8486bf130425e835e8cc3166c8a5414b896a3f5c8068f51074e071c330814b0dba0f920a5c4c1097a2ce447f8b5d12fa2c7c02f82d1029518a6256917d0c511d7659d85c71679074e0e984bd0c6312ac538440f8c6218d427d41d3822a13047a8878303a642a45a941d3822a116c23a8f5103a601ac3c18fb30cf213040da90a9163625e458282d102962bcc02f830111fa3f5c5aa41d3968619e40da867112de1ddc58a406b898212fc20781d3076201ac5ab8be70cc22d642e38b4e8db30b444c2440f83a60ec4035802b17ce13043ae87f508ea19845a98b3b16c2103c21c843d0c9a113c5f6440f8eba13040e983b110fa11d45a987f5076e01ac0158be7171a1b64606840f0d4a14fa36cc429085a2fdc7ce8bb2881f0d14246840f0db11fd63ae81d3076201ac08a802b17ce130423a83a716a51d760e983b100d6116c08a802b17ce13043fa84751ea20e9c58d89790eba2cda3fac1d307620edc035834508b6130423a8a650ecf00ac3308f51022a2f9c26085c70ece2c8c59e82d1029626141bb880e8cc31a8c31686608ecf13044c087f5201a1a8c31683af039243b434841d380d6116c08a84c1097a074c23a8f510ece1e0c4f98aed12f927ce7a8811517ce12f44f9840516922c5c25c82d113ce04244c249f39ea2130425e89f316ba2bb6900853e93e7045425e8aed13e6052a576c11517ce12f41bb880f130a27ce1688a50930b19e40da81bf0ce242c2407c43d18051e0e22d8679097a06d43388b6b130a2c9c3bbc2d121dd1d9e03581d31ea211d422d811500562f9c25e83a716d626145a08b270ebb0b445ef814a8dcf30141b58bf88d1f02fc1f3444fa0e63e745c78377175d0e9e60c8439087a2fe45da836180863bca0e9c4bf097a3d44596845b022a2f9c5b98b63097a12fc33c81bf0ce2171c5ba84b9131a27ec08482d122821862035cbe7097a12fc03584ab096a2d8c5ba85c716e502365a78b570b8e2d62035c06b022a130425f83bf07862fe45d1808d06d20e645f98b9301a201241fa875d06c102361df806b011a045429f8bf8811b01ac1df84ab074e2f9c25e84b5080a2fcc1bb8b9321d201c440783bc80d712ac1d3811500562f9c25e84c500d6073404683bd08ea12d4202836b07ce1b74602414b8cf206d40df86711e050226345845880d712ac1d38be7098212f40a5844f00d60ef45a88013011212dc21f8b6717020752035c06b03a61a3c1f3406b8956052c2278be703aa42ac1ef80c7097a11d426184b50b6e106400a806b080a0dac1c18b94880b2d045a585c71691052e20284ab074e04540158be7029610a4607834508ea12dc1f9852d077a0ebc22c81d107ce1b762bb914a8297041424f845b0cf212f40dd81b5037e19c423a84b7096a2d044c2807316d627cc5b683830296)))) (q (q (ReplayFast.packedGroup 6 0x1cf41a549738e4a1e1231bc5fd2241100e24185be843f087c31b82fa868301241a086ab0d52100c83e496d8b6e10624b3c50f0bc9256e241841892ab09c48f148ff9f42034a47ec2ff1f5d238e74f8f10860726cc17e83031399224e397875707de15ac05b8fd9016e0fbc39786d1178e03522cbc3ef0b2d06ce11b820c81b3411c17b86330bc9034e06981b301b1224634d872b0e5a1f0c3d691ed0c3121f60e582f6901f1a640ac84a5031d1fd605b8fca8fb317dc15c82bb04be0b72131c63304c5011e0238503071242ea2efc4df0bbd1e0e62791b48eef44ac51247698b7e1c823b3c28705b91d7e0a781e12029095e07882568e231a2c8e182b88dcf07848f746dd9ca6392c1ba8e488cf30e0433c46b7806a3d2a359c36b1b3119e65ec80988ceb00d45e483f88ce319c422f846d132119c65b48467131518d627484e10a7116c672d8e6707aa398a29bc4ef09ce14e2256c4e909c214da206c1f711c50e9e12e82b2834705940d1432f8d921e947a442c186460c94143826683fb03ac84190cb0e21074e00d8ba0837f40a43c941bb87263e2a0dac1e91539047e0b481e9095e069a046c4a3205902263be876e80571adc0a64025898200ac01284bd14d100ae0e9845b004a00ac2e18679098206d40df8671097e12ac7a8808908ea2d3c58e8b5712f60b44197912513da04140f48169034d02262558f51004a00ac2e18679098206d40df8671081a02244b08b21163602344ed832f02120af416782c915522b842fe8f1122460a2c5d68afd0d460b02046c4c1004a12ac7a88089162600ac25c86b30bba143c28581fc811312ac015808909721acc2ee850f01620f42044c4ab1ea2009401585c30cf219d426081bb036a06fc338811f095a02345a989f1011225fa046c1d30956116c012802b0b8619e426081b5037e19c4046892305a244041c78616811b074c7a8845b004a00ac2e18679098206d40df8671074e25e45aa82d1061a02321d3c5c30cf219d426081bb036a06fc338808913020c342538bee811302241d344ad966e2cf431a89e2823f074c20686a3201a070c08f844d0583239c160440d88ee074a1d3cb5516c22c8c168832e83a700ac1d381d309560a7e256850f0992070c842829e83a700ac0128675098212f40dd81b50ce2074c5a88f45163e170c25a84b7081a2d7a1d3cf45004a00ac2e18675098212f40dd81b50ce20e9c58f81d3096a2d7c5a884b7081b27bc044897c83a7130401284bd1e8a2c7c01585c30cea06d433890d5098e25f44f786a50d462d745ad81d316bd0e9e1d385b1038a12ac263867f08ae103231acb3b22e625b22d8c4ab09910e9e01583a70a16009426086e70c6a0e6c4f1440d895a3d14012802b0b8619d426081bb036a19c425f840c874f1b9c2568f45004a00ac33a84c1037606d433884bf0dba16c458e83a713d91b9e25790d4874f2d645a785c3074d16c601585af0b6616c422a81cb0956126236ec6e7095b1a8c25684c6881b2d3c58e8b59074f02244bd429f893219f4263411f895a047a0b8c4cf053e13220b6c17102d90cbe084846d22490a7e32f85dc804b0e9c01242138a1e17720e9c2d1061a10345d4832e804b009435381d3057a1b74340867f097a1ddc14f8f110b7e01aa0e9c4bf097a29e401286a70d461b740e9802b0b8619e425e81b5037e19c43af845b08ea18542ee87c90a1e142c398876712ce2c5c880805904251d9e0da867106651d7e36c8024881b00ac2e18679036a19c42c8840c8dcf177401546dd897a2a0a231c1eb09910a7e14f82d1058e256a14fc96705922b920e9c0250d4e0e9c0e9829e882319547ee832e853f12fc25e8b73165a26343bb84bf097a0a7c2368b62853f00ac2e18679036a19c414f43a7804a1a041d341d3804a00ac2d986810cfe01ae0e983e6804b009425e90a914e1009603586e709721b7403584110dce1d7c01585c30ece1a1c3b484cd1ea2070c3c19039093216cc66880250af6143c28584628f0719e425e81b5037e19c425f877722b626323b4c4b50dcd1d9e373841100d612f425f8767057a47fc25683390ed11dde25e84bf0ed32cb4168898c88c73d4425e81bf0ce212fc23190a9159e2cb47d2898c8ecf1b9c4fa86e700d612f425f8767165a12b48ff47678cf21044338802b0b8601ac373875f0c2a1f2439881b506651d7e25e84bf08b611b426384ad13191d7616391628dcf3ed403586dd215200ac20885e100d612f425f8b750dce2cb44c6916b15e21c4e16983388dcf45cc4c646dd897a12fc85489fa8d6716c42d98ee2896305cc31c82f688b31f643988330882301ac25e84bf21522dca160c62d095a1a440e484cc81130c3404440bf8a16167a035c06b038e00ac26680bf0a1e0efc25a908503d902fe03581c7099e11d416080bf08221164258836b00e22e52258c071172511661c1837717e5104625e8a5c8427084c3af8bf8881b0ccc041861287631e6c78c42c185820e9e1d883e085831a2c03581d108b2104401585b3068e0f7c06380c3039a12c408a85dd0052143c05783ca80d7462c035421387020e3c5c9411589ce13e42ee408da2020e3c4c74089894e40bc45a406b87c6045423a802b0112113c035811508b612f41098b4912e6023416042d58a161772046c2bd05a2023458b42c1897a2d2401585c30cf2) (q (ReplayFast.packedGroup 6 0x32443a8347068a1304432814b1106188c422869510b20fac1f688850fda091c425831f0ae21e24393886d049d03261a38345098221940a5888302b2188c422869510b219bc1a187f91462076406488790456212c3c2830d05a22bcc8028fd284570c7c11540c983b228c41a280c907c6212c059831f11150f2627b84e50bba211459e83c91092218c24f87ef0eaa10ac255877507aa1fdc276869b0d2a2262276c83b004e006408e84f709ca1774260884509e613b41a283fd111e219c43d88150ff62cfc8b9916b0fd220ac42d912f131a0c3c42a47758856009c00c811d1a211d56422877507921fbc27b84e50bba0d1c7548b3d07aa212443187f7068e009c00c811d1a4a00dc42286951d520dac1ea8c11093e13041a1834509561fc4311875508fe1dec3e791f71e960f2c39a8741212a08946f247f1902e04243f947558d2a00941a281590c4620443f88755102a0f8482c856921391dd63f784f709ca17741a38ea9167a0f5442484c1108a0d14437881d029622540ac87748fdf212442285c7103a0d1c1a284c110de052c44a8159079210fc214802700321dd408e8b168eeb207401283450fee21fc44780c9167e0f8c42687ef01660c7c0ed880310ba1dd2431c849079213dc27285dd004e0d0c00c834710c621a42118a8490d3009c00c83471da210ec08e8d2490c7009c00c8347087210a421f811d1a41215e260901f10c50f2642b84b70792215e59e84f709ca17744228343068a0d1c42b8b1d10d22d042e3881d22e2128c74b8e8107fa0f5459d888e96830d0c1a38ea11d3211ec40b84a722e121a627b84e50bba1304422834310de21a42e384a11d412c7627b84e50bba13044228343068a0d1c0a5903310de218c2e38e8490af13dc27285dd108a009c1a18019068e215c74c85c7103a047440181091a0d215e1a184f709ca177458e83451d0a13044228027003212ac3fb8b4107fa205c08e88570fe52d061a184f7004e139427984ed0032205408e87fb10af042468647f7868a0d1c22181ed10ae21fc408916b0fed2c7659e84f709ca17742608845004e00641a283470b8e10b4437814b112a0ff444781ed10fe047458e4b3d89ee13942ee8027068600641a2834716823a1c7458425085a2cf46818b43896e04725a0c4f709ca17741a28b4316820d1c75a8423167a10ac68a81a106860f2a5a1cb4109ee13942ee8439096e2cf25a0c02700320d141a38b41085210fc08e8d12968313dc27285dd004e00641a283471d6a10ac08e8d14967b0d0c1a283471d123acc2148eb896273a4c75e842b16252c362f782c70c292a5e758864b1cc12a1608e8f7e900f077c8ca44c190921304403484986860d1454244c1966e1304424489990fe21dc44c4495892a070c443c67d0999130659e87f9167a216442286950c4a055c18d81d91462221c42584c110f2222c54b80b50fd9222e1a28347215207b41f0888b0ad23c52260c4c10455221e51881d9108a03243c28879161a130439781c10486221a59ec307108a05dc27b84e5166e1774013834300320d1c2e3811d1eed2cee0f6887e967307848c84859908a0d1c42c4b3786860d1425a83c6825f0ff409748598bda17bc42c4b2d9df6256258ec3d516392c9e68e84291a092c7e214836b1a392c761a18d110852340258bc345068e344c68b83d51a1d2c4e08e8d1c8ddf140c82685150ddd1fa60ec81df0fd12c3e12d828e849f093c415488b897e12f44454b0d85a206ba3f9c345068e1fca4c6c2d304b60a4a440c3071f25215e1a388570e4221ea0adc15b1e9921761a3812d025621723aac3470bda17bc3aa422b8ae208aa400c0b10355165e2b585968cdf19bc40088808ef30c34407466f88b60d1c22981c50cde19fc267441d931a10cc20e8e3281e316b4078434d8ef20d32582c6991c5d22361c58e8290032c144004887816e1fb2440c88109ee139427984ed110e2232584ce75083a395a582c46708be1fe2443c46d0ff52006443846110012c0684791da831b07740ac818c95eb188c34c865495e31c6c7db4259851a0482078c0f105c209647748f5a8e9b0dac1ea898b0e9a0eaa576c16705e50ec677c83b0860744d41b583811d550bf618182fc95d7096c15a82b30d0a21f2572c5070f25146628c8b0095c3349c2158ece90bb2174390888e952f0d1459f4a9588b64722542c4b7152d21de1a28a788fff0ab410747f38ffe052c3f94861868a0d1c430814b10ed20260e18f328f0b0904415475590121c8440a45839f7a1d543c244af821e173454a43e5895e2a12064c583068a03241f24a9781620f3a542c169207129e62bb83e094630d1c095812d10b10f260588343068a0f2242cc8590e4222020d3c6231f2e1a542e3877b22a1058e0b18117034d28062e3846d22bd27f62f682d120b2411430a4303861a0c0a17ec30305fa420213cc27919ca09ec66a427984f20a146ad448d8d2212344b649fba3f60fda4f9c25b05b927be7468ec3087e34624f3cd1d08563af24f1c0812275277e1678a1893a729545228301151524964e08925021e253a4e6c28d05b927264ef89c913a60c3458749c985fe28024d9cb6f130e119c5b249958b6610624c9d1ab1b2613fc6c8498d9c1e107c70c498b806a0d3a4c2d09b051d25f601b834e92f735ac3048d6e82fb0b840be821692f3) (ReplayFast.packedGroup 6 0x134242acdb91b6a193c6bb449b8032126a20dc2f1044502863f4802908360284428c16d077202420b7c16f109b05ac014484b89320ef21b6c36d226921263f480e283db096c0f648479eea0f2a321c6950ce6190c309405580aa014c0ea48459526089a204c5a50811018e024837d028200bc031483f8a123e62090c021024106b60d68456907720ec41f8d250872341a41fc423084a343241dcd0b1a51029623680a49073022c0ea4837821211b48ca482f80723fca415cf650bb9209e2c88f1890473c841a548218462089a40fc4e30a71031628480c4903b3e1415d4819849614fa40bc051138d1f9632587e48e8f10841bc8746818b09f40624747888a20543a39078823700ec08d4815888a3c92409c5d509b23d22408c52b135d1ece3d989e882273c2c01b8112901f0914105480d873a3e2a3ebc2cf209d1ece4e789d88cdf1ecc48e8301123d06de3eb87250faa1dc40db41ed85a619bc7f482b70cfa07b2405c039202d2026596907c881303b4215840885b31bd44e2829b05b106be25281ae900b12d41e648038d4e3ed23fec4b302d21ff20b9c1730c72455a3fec1e51e8d1fee0638028835f05647a68193035d1fe6122909e8fef326474e83831d811fce05080e281af035c06a8049005a01e40318b0b01351fc602190768df31be428c43b188da0ff44fe412f876204ba207c2cd1f6241aa00cc019081d0ebe00c83ae82db00640b641a38032068a0b2c01902c9029e00c80a68fdf00647e747ed803247022bdc0190af51fae00c901c8fd3006483147e7803241522c0c0190b011f8600c9018813f006404f47d380323e223e5c0191e691e1600c8ee48eeb00647734029803200a227dc01909f51d362dd848508351cce09684670e651d2e8698c448e6707848e241cf839e1a42388c30d0e210e9e283874c84b300ec12c42fd86520bf2160c131074d030607b82c0804b00945e94017803208a400b80c08caf0c1c32b4693894a44ba336c1d911691576168898e8a771a6489e44f9a1be445a273c5070ab90456336811489cb092c16d411589ca27d408a44e5822a13e427384e5096a19a416d91090bc514de3518fec89cb045435181f903ea12d47ff84cd038a0aea257c7512129103677784d0831f05a42599066822b04543368804831302c41134115908e139425781771016208c257882703ba055c0bb886d0e5e1c9c37487191f6e063c2538e7d0126062408a840d0e6621420c7c69902ae07dc786818e89cb139442344ef9eb63be45d544e583f207dc1798167095e1394413830d1009139625781f903ee0bcc0b384e5104e20e44028f0d101d12be12484ae83cf02c40f3874a895f211c125883f0d2e1fac27786a71f6a20140ed8f51095620cc41c862302b212bc20688208a5b12ac7a844ef8d4e13bc4108fb5081913be0fc81f7060a0c3c4118aed1009103608a8d50802f207c121801685f7078c8c8401f8c6e11da00bc40d016207e400b867d03ee07d440f8681047e073417d86a70d46007a206c1f9002e19f40fb81f5103e1a0411f81cd05f61a9c35182e9003f202c00f42e9896e3b6a00fc1f9002e19f40fb81f5103e1a0411f81cd05f61a9c3518693100a20cc42384a705d2209c2538faf0e521edc421913d1045005e40f8017201a071c473840c802f207c7da852d03f207d40fb8115002e3d4426681c5038e3fac16d8295100a20cc42390371041005e277881f002e007c1cf83c51cf913be277881e85d3202c40f824510e2206444b82e910d513be1228536802f091427384ef0a76005a3aac4ab0779005e27380171de6007c637882e803f007c00b80688b2f078c2cb43b181121f4a174c62502ae1a640ee886d232e3f8439387290e321edc17487e707620852399c27d1b051c5e058885e8e23129457a466d816239f2272c17309c915f62be823e8cb71a7471746598cb619b432c466f8d0a19fc40482f68c2b17bc09586df0e2e1f0c0a682a30c2a041482b4665887610ac71845798af21c422b8cd090fc22a54570406d807a01b227bc69915ce0cb2279cc2d18a216b464a44ed998639a40c18cfa89cb07e40fb863905f51306260830b061227e2260cacd061a26ea195c9b506550f9634f8aee868f07847cf87fc868b35846b183d51ac90d0e2848350849f33d42c88cf6825f17cc097422b87aa36aa0f6c1c51e65052e3998fd50f95032618c81590cc900ae0f280a9155d009e25e81090055006659b814b109220740f68837019213dc27285dd004e0d0c00c8803023a04245938b16829720dc260822b094e052c127822b106e129c42488168457093c41b88450b8e032427b84e50bba19bc115424f908a13dc27285dd019220dc2e384a11d8e211427b84e50bba032441b85c7004e0d0c00c8347096e2c4a0a5c345068e052c1f2880c845708ac12783c988ea3b0a127c837019213dc27285dd098221847538027068600641a38ec71d263af425b842b023a2c7a123c6210c3e13720dbc3fd089206dc7a641ed906e21141a28347045607b43fb81e9096e215a115c83701921304422802700320d141a3822b0b8e21bc44788030296212444a811d23462072115c837019213dc27285dd004e0d0c00c83471d263af42158423164e2d0c76340c98792222401283451092204c0648875045621e443b8b3f110a0fc43f6422b804a))) (q (q (ReplayFast.packedGroup 6 0x2fdc8ce4b079ae635046b88d2f174e35d212cc30d160d068e03381a30cd609625fcc5911b212fde3358c97052d2fd6219841f1c99095e6f882571c992c7e1538c97163e07525f9c25b10fa27ca5f7c7f9044d2fb63458a8497d3325c01449919caa395c3248e50907700e40ca819b202d10ee4c8883b087a10ea55cca1b059e24c24b7ca231572286a349ced90d2515464b78ab5020e27922a6c54d0aa12f9e8e1868e97bf15ec3474bdd8906105258ec27b1aad277e58e89df17b30b448ae49df93be295208dc0f90235153e1f183e12096071c0e8854e8d27041c3494bb19762294a5e9ce69199e060468d423d8ffe08f43484bcd8646267a5e4c4e909c213c44234bc78c9e061c8f54bc5903e0b525b4c03516d128ae515909e8b831a2c34385c10af528ae2588bb88eab1d541e8481f89d6207a162c93314560b145254bc1925a0c0449f4afb949a29dc18689a693bb0c3457d49d193a227e418089dc902320444d64bb78af60f9a5dac0351d492ece12d8b0a976314ac52a465783b204242538656975f096c17b868513e52eb625584c31ea609f2399c0151ed916c64cf85b10e652ea67c1876783a600ec03487ef0ece439a41bc1d9106d209e27f882687631a741d841b7894206da064c1dd0191136e34a84da834704540d1495d83c225725d3c36b0a952e961f891dc961b1a7458647f381761fca2dec3ef1f5109be2de826e96df138c20c427d83f62dba0fec27d03f92c0625f90349403076c580402783b2009a0dfc031037d032625e80c889b70b2450040d982ce03621a0c4db0681257622f91ee81cf0c7407341a78946069a33cc5030cf103a619f80e88fd70c1c4ae47e7822a1faa0cfd1550fcd06660cf819910151d563aa83ca9693352c5a48db29747361c6988d851b12152c6a14aaf822a2aba431c8631ac92d465a883ca966f2cdc6d9470ba1ce1c2a5d0c2b722aa1e12585cb0b03ea0aca21dc42708763a625cec2d113412e6e53a8a4d05a224d25cccb2b061e2772208c69508211fbe8aa87ee972f0b3c5944989859a0b2c4c44b9595223ff478d47e9822a1fa25c9c9a314c60c34524499f933e449c18682ff148d267e4d8899f13412c0e13082f295770bfc5814aaf8fa62aba4c8cf7f13223e4441d4aa7936e2a9c1868aba85fb0bf489345f98bf21a425c7c53509f52e363258c92971707741994b89a3f2403a5c3c6a123a6199a052c1d901492e1608b811900512e060968fd08153419c0548ad88cf300d433c432d8d3a0cb23fbc6850fed2df612d817496eb0ddc6c24b7380764852518d065082e28c25b7cbb71ed12db62cf8ef1216d0df61be8c3c94ff083400d886681c707ac07149c7822a06a40d5803b02c902460e580910f090bbe20b857084df0bbc07f826e8e170c943c2802903aa03fc15d40b981721c2a446cad9138d1b9e34e919686e72a2c49f8a5714ee29fc16886e686db47e42ee430386da0dcc1818e7f06ea3a6a1b9d1cd06e622325b4c037193d0dfe1bf8e368e6724cc5258a6b0e66299a5b2c6a10b3e1a1c8d6438198d60e041c783831c292a9633f8aa4910b0e0c442438198aa0e0462f49f3857227cc15d4b5f85560b6a5aec66b227d2d6e3c282da96af24cc53582d114952d4e26f84eb0bb92d461de848907a12d3e1c78c3896970dd41bb8c4493f727ec7a54b499a6e36642a58da6968335d46b9854b8a962d025a1c507087219247944b4180fa0f5477b8c12967b015c0b64b3b958611da359c6b306e60dfc6c24b37a1ca3622596c11500512c9e19284fb112e16e487e43f78b4e36ea1d5c3d507562f041fb4b1f811600a2178c325027217f40ea82f10d212c76494892f059a24f258bc51d0bfd2c4e8fc85b9052d2c2e44b82b695df0f44576c4ab17712b9e44b82ba822710fc0894ae1820e288a557c55709f5186634d8618952b14248cd8dce8c670c8c3488f2b0c651fde2ab83ae870f1fdc1c38c7906fe32421c3c387071a3a42549ca9318aa0dfc62c4a93870e0e347064a858d0a2a12359c6b31b1910267858f5908112a162ab8896946318e487b49fd8a4a13ea4e0c5b719a1261e4e08925130d273e02a8208938f07940d2475d8bde1d724e2c2ad0d2110ee21d883a932320ec21f8f7e8c6718cc27d45f99fee17e427d498f907630a40a08782931b10ac21f8cd29317328465384291949247648e843b087a386248ece13087e390245ac43919e5226e62c8e2b06fa386a44cccf31c8210b471848978bf617dc27d45518aa21a4244ac5b90bcd1e562de863a8dbb225436e8e7b0c1a39da36ec60b0c1e39e2000c00106c90dbe36e8e5d1cd60dbc72c455f8abe1e5244ace091c0a1824700488f822a222e35087ed0cc51ffe29187fe9113314c8c68e00910b141c4fd879290c7218c66e4883a35e0b7204ec37d013921fe6ba8877218121ee28b8dd290f31f6416d48779aea0f546b948758a0642ca297c5030a5e262a438c2831b0521be07b802890d701341f1486990d221ac44f810f113521ae084810d116121a645288dd020e22e2433c01910b12196274822290c70a0c6dd48618c9e1934766485d8a7a0b7416d851d1f59101e222847b080d102e26c8543081611e41de44078e821d94380800d080d1dd63ba845290b70bac113426b8b7209aa337c66f132121662a883bc892312440e748578c9e) (ReplayFast.packedGroup 6 0x133c0e2845308e20fec79d84c70496161c20684ab0b7e0a4c76b8a2308da246c4a68953035e250a10fc4ab0b7e0a4c10f85b11dae222258bc24b167e0e7458b49d193a211b42308a7c967f11c4352859b099e07245948f3b098e092c12684ab167e2a4c2098b418f061a4a209c5b708252a4e5a085351ad22a4c4f94b418d4a133c0e28f79073a14f2349c93514ea29344d38a1d14e229dc34e913909821a4a59fc6a50b36133c0e48299165347e416a46339cf2393c2148e708bff0454131863315d617fa592c291216a0a621a8c507204e0d4222bd03b08ad1036885840c963f35a458bc37123712c1e1fe8e648fcf14cc29a859b0b3a04541e58225160e1fb47bd91f9155d103662e8e391c4e38743f38e35081a0f0465f80d1178e3802206ce351c4e38e41e68e23044a0f547008ddd0c9e103484a47e7878a0efc65f87e71c450ebe27d83af0b6e1142542c0af044a028c1e18a850fdd2c1e125822501620f0c583899f1ab92c1e08a83230c661a1455785b905e92bbe065866a957331640a18cee93ef154c31d49f394b624c42368a6093d3234c467846d113927564ea846b08d224f24eac9d5126927668b58a6093ab11bc53a4889911225224e8cb9b126e117c49e49b38d4a3f12480c50f2109153627d8b170a99031e1f380c71f85175e2eb8ced086e386247fd0db09f522ce2868f849117225c15c487d8bba46ca423c89d11a60b44464483b810a21623f3c0d1075511ce0088bda869b0d34239470b8a06141c72145d7886610d467c45d18086479a22bd0fb08ad134e2eb84d30ba1015602a8fc28df343348074621a076082410581371ef115ee55c8a60890f15ec1f043a789822e64555421b84362c6418789d8817f02fc1adc32505b508f61e883cb090e216205fc35b017e41ec16e835b05120b6c05f8071048603748748227074e13a42fd8b530446439c35191130c5e08f21d3c07101ba3f1c31b847708ba118c82d8681074e1a3c576435b85ba0b6c05f807101c2036c87491cf06b600ec1438bd50e1618dc33f8b7308ee3cea1adc2dd05b602fc88f807104860374874862106b613847fc462180e2447c12180dd044e427c58845b1936627447878b2a89ef298c52483011475086e185830913d1054e1fe81ae826311c416a40bf826209340a982db05ba0a2405f821b09ee41c401e8aa521ce01a227bc225073614cc29a859d0b3647e4423421b85ba0a2416d8245049a074c2b18aa523a6439c352859f047a45fc43e82ba817f054c09882dd05120b6c12681d3022a089c01c903d00d22d6c87387d90cfe1a143458aa5017e2a141e1866705a9068e57783ca8263054c10d82db05ba188406d80dd01c201940d182890536019c06685c306d20af402c82430fce18dc41d888b20b6118c5c8867f0cfa127c58f82bb05ee04c44599071217a16c44b284f71afe19be4b289d51366117c236866e89ef267c37c84ff1aee16441fc875b0f3a158427b84d08df3397c6ea8e73088a1be22d8cb3f0b6122ce5e2839a9117086c06d80e100ce0b6c0a982dd0512188412180650fce20ec1ca8b1090770454515808f0d1e1a2c38547e781c2036c1568b5f163e0752310cbf7043513de31084f6865735045a08d2e8437054c08a81d30e66094482582db05ba0a2419587e7043608cc118875520e200f428789fd16b61f623f3c11503a61ccc12882dd0512089c195c2db007240f41128b5b116509666d8842b19b9054e16e815322360b6a0ccc43f1b75054e3f381d3022a0da415e805905b6054c12c8397073214cc29a859d0332024c01c903d0f0a1f6427d888b044a20ec14b911f05520bbc79d854d1692259448089b306562c1c47f49b3a10e274241dc83b1edd06660a982590b3a14d42998399072e06647e484cf038a0b6c3ec8580920b2dc44fb8fb916d5240648088a508ce24122c0c847044d09660a982db0fce074c08a819904b200e481e87850fb2160411283c1207a474c552811506aa1f4c2928aae8b03045428887d31535096616d8259154a00f4034805103a604543c289f3044e45fc54d42598a220b6c5528ba9022a1a942cf87d304be0a5a0ccc24502a70b6c3f3873303a604541b482bd04a2412c0cc8527072e0e6431a8b29007240f411285810f0a005c5928feb047e096c17785690d02054c05884cf098e075c1e18b4904b225941f289b2965309448258b28874f0e9c6d94b2983a61d520ccc7e704a20b6c39981d3022a2ca40cc441f883e10dc66f4b2f965e3b4c2108d2a965f107c21b8d228b0340f42c04767882e0a5a0ccc7e70a221d9c1cd82db23620664597858184a21ccc0e98115007208943c280170fb2160411f4b2f8fce094482583d115da089a0ccc73303a645941e584c5033212ac4058b7d052d1d9e12882db022a3e0c3b38b250436225a594c03d06aa01a43c2801700a21f644fec581047e086c44b89fc964b1ccc0e9811500763e0c14387851167005c7f543a79b1a369c6e38d99074e32d212ccb0713a2272445983ef04b22bf2459c8b3120d25a601d819d032e405a4b2c96512d2117c233893492d325a42308b2892cb2cbc4b2846d16492fee2368936963f072c15d82311e463f1a3f3cb1f01ba12dc3f343f787ee355a58fc0e101b62fdc0338065163d2fde06e8226974f36c42148dba963f045416d82dd163e)) (q (ReplayFast.packedGroup 6 0x22ea328c6950ca1081e103819e8dff0bcc37f884c96fb1a44292801896ef39e4738842d19f926164c2829895df0fcc577811c966f010c8d9426984d2438a4aec2d112b908ee029823a90df07e443741fd886e07f230ac2c90c292176285885c8fef1a2c3fb4a7f83ea29fa080c46702012c0618e8b008ddf0cf437746b38d662cda5bac7a709a52dae058913e96bf05940d444ed89da2f4a5a8c1e903512d2625b81aa96830c2c7044147828a051c613487189d617dc87e4285850a0a044388cd885030a0413f8ce4850b35746b7828519ad1a3633f868c967f35946dd82811aed2cf68c18b3d2309281e4938a1505a2281a59ec60d0c1e3b2a4ebc219179509d613a89d6964f3b5c37f82fd0dba288a58fcb1f14fa118449e4b1f88be2fea58ec3e107c61a04557457f8afe0f82036c05100d92aa67338e6b0c1239ba1fdc3fb035d108621084371ce90d7e1af845089db2aa4276423b8476082258cc46713792c5e06183e6961317bc095910084cf0c8c13341879aee061c6584af7838e133a574c2ed03ad1fb625587ed09312aee5bf83ef16c12abe0e384cc8a9f427c2a74aa9830a061c6514aa797ea2c22549c1e9096e407a4eec287096103c66178c3b187e03c4618487d806200dc60f47fb93a211ca3d9c7b310fa277416f83070f6516162c286908187030c3fd4205840a0b6a4a8c9d512a12a160c08ce0947b17bc18b497184920b722f9c97115ee17cc5bb4a0b8ada15ac50549f7863e15b42f7869b229d27a63bb8d7693b3090416e49d1833a065c0ea4121802604822c2c27d0b09263e34d90dd0c31007e00f82da931b09cc18a48979b4a10a46d742bb8f0a0aea439c3ef1645108e4398423112d08161028250931732b40688d7692bf16dc7b3491da2de112a481d053151122e65148a631346276449848979b16365243ecabb163121ce6e48dbd1b1d207644b881c847f08fc12845f98cfe17e2433c95f0b7e0bd417985bb220509be852826e8bf31a1434585f884df082c4e7826f04f9108e21c84231b85212e53b8307147920e669e8bbb1b411f9e01a8cb08eef2c746dd468d8d0a1a2c34685f88e933dcc05f46939afa33640c18cac8cdf35dc6dd828519b91606511894705a22aa22b0c66f0ac1127600c849c8a9b25543bb8a228a972ba459a44e7931626346638cc8881f06dc8fb427790e6433c27d427584ea0a0c13b8ce884eb33fc13a8df287071f2c331436b949229845148a6313461d7452d426d8e921342043c087107109a61348b75186d09a61b583831871075e07b826c801f075c0078c6e83af075c134436d8d5e404a134c269049646e2192c8b912061294483427988721924273426983ae003c1258381201635740e48b9283af003c1cf41c9896a2e1a007c24b03ae1f14352859b03922b0c23b8535022a14cc1228b2709e2003c2c041d7801e075c875900b049643845c98d5c83af003c2cd85330a6a091435283cb044e068c84f8f750a960f9a007c1c90496003c3e28ac308ee14d429989df0d4a04542cd8245164e13c408a900b015e24745428fff10f9003e0e481d708ee2b0c112859b0126092c352824d2016028c0578269236601cc13c800f1dae3eac4af8f27168109e68708a1a84d34334352850b0bba12d429b83c7240247820ebc5330d4a09142cd824d022a14d42a68b27064a072423a845b0496402c05180af06da2a1448e80730f0a2e241e384cd0cd217a415983b703ae103c20b898f0d25003e0078d5d171209a413c454d839211d429a85330b36024c35281150146003c3f383c7099a48042a681c310ce13c42db884a8fcf024c00783c30fcd250e226848c923b028c05787ee90f7145443d48b5a20e391c3268e3e91130bb44fb480d80be24ba3d7cc2b087e326a273c4e70f5d086e10d8aa68fdb072c0e68b3c8f7f2324457830d11a91ed648e8ced116a33e2337cf13069d02460e880908c370f2c3da8b5105f117fe13d828519cd1766342852486db092c29a85330b3a166c08a8225015e46cc6ae836d0fda176433383c3155d0db65e6836c881f24a449f893d081e24ba2a5c1cd1fe914763df861089cf3c4c273441d9ac234fc6b28d2d0a96358a130d1a705ea098417c80290396073402b41c983920e8c20e83a304961f148dc903b08ba254220ecd69237a27ca209c1150f963dea206cbc1125d087e122820c83931a942cd84cf1e76072410f8073081a010c2388b2923651036125840d0f8a40ec3528f3b043e01cc26781c5098e166c08a84130a6a117458f44138c36203454282b9079614747ba8226881b1a942cd84cf039211c459484c709562a4c209840d15260ebc6b4440d883a384210fc6a5099e071479d84c70496093458b83c5043e277c3e2861b207611c4098829304b61034423899f198a399c0688c68881b27445cd421f8b361a942678b170a1a072412281150b0e087c28f8621041a3d8c00e8b27138213c42068131083e0eba10fc6a50b36133c0e48b170a1a087c2388b29098e0f140e18f3b049a161c20684ab08ba104c29983af0bfe19bc4f4888912aa218c0688cc09113288c22f8a1e8cdf318c611842d18b517fe12585ff0cde33ac21b8e08883f107c6b743af94de24d42338a74843f1a942638b170a1a133c0e481c503863cec2cd824b022a3de422983af1fce04c4238821f0d4a) (ReplayFast.packedGroup 6 0xd3c39c879f0e6a1d940668d631ad635946b683e31ace41744fd83d308150ab68508bea851f02e46af424f819a093c6af4077819a01dc1278e0d1c2e37b46ec8e15104e1e6c77c907f1bed01de06680771bb6377c6ec8de10a06164433a424f8e1640aa0fccbf7017201940338369004635ac6b280db01c207e406e80cd02dd07e60fc90a1011e2fa20cfc2851445049e5fb80e104863f1c836906f01b601940338f2303aa0abc0cf828f024e450a0cfc0e101ba090c83681f500ce036c83780651f8e3c8c0ea8785011e0f2c0cf80e1072a133a0cfc0e101ba090c83681f500ce036c83780651f8e3c8c0ea8785011e01d415782490172008c06686a30bbe0ab41ca91df164d063e1278cee82df35b46558d611ac605b62c883aa82cb0594899899a82cb041c8b340b9849202e2093c23109723f1c5a982908173019c03280db01c205bc08a89df049a1ec43e29097057a02e44978127126e17f47888139033e094c0ea8f8f02aa059449c89190c4e0bfc47e871b05cd049e12180b9127a17b425f824d0f621a6c497806700ca036c070818f02de07ec08a89df0f8a0af441f8a071f8e137c2918bb7033e24cc4388f6b09721c0c48c872711f902e6033806501b603840c7816f03f604544ef824d0f621f1484b82bd024e295434d8243107e281c7e384df09d2148c5db819f149605b452785ed0172187431285850d46295a0b6d1290ed1049e033806501b603840c7816f0636045412687b10f8a0af4168869f024e05540e5816d02ca2a0c4d784bd0c4e0bfc47e87270e320b9c12982b70bd217ec3c48fc70ad6412c535412783c20b4406d80e1212e0754093824d0f621a7c033806501b603840c7816f03f604544ef87c5057a090c41f8a071f8e137c5db8a6b1ed61c243818fbf0e4e055c19889af060212e4545416f82de291451c82d1125905be08a89df0f8a425c0b781d51d461e120c7c7c513be019c15e82c100ca04540148ea31fae0d745458a450486295412687b10d2e24f40f0830106621c9c38c82bd0f8a2b0c53e84bf140e15b483485e9056a094c1978f2d135e063c541435d80ce0af43e289df0582019408a80291fae2b0c12687b101ba038406d869b112224bc5278a57097e17b41218ea3140e28e418f856d0c4a41a43c687a90f9e1dcc82c844b06ba194c2ca899f0c16271c24f865086bb15b418f84bf0cf61c1c41488250f8a0a6c2ad8559076a292c05c8b9f06ba146410886f710a213742008a508ca7189434d90690f521f3c2ca860b0ca5224612687b10d36019c15e87c513be0b04032811500523f5c56182d1126e12fc2f68871927e277c12687b10f8a037407082431d46281c496856d20d21c9c47e8919096e271a41fc25f10e106a6342867f04fa06a2065c67f0552032a2fcc5f908a11dbe2878fde8dfb2dd439d409181222fb415c46d9887e20fa141c53f1f16003a089c28302251a0e02890c4837f3cf400481be8ac7008c2b1409b80ee1bf4363879f153e026c18381228c37186c187830d1431186e4cd830b1341184e38f83148bff17fc6f58cf8885724d42158989172d10ae51182d115550f8e66b8d5f0856359a061c0c307c508fe112823e8a83430c4b444f58cbe197486d85388963197c32e91f911fd12b634e86128913092c16e447d80e2003a204c97b0c1e18346e643b986be0ee218bc3f1076d0bee0ac8f8c85cb06845ae4161849a01c20a8c89105f503be0f084670bda0b4418b407b85a21a6c2f684670ada02d40ef831f025a12fc5a385410e561cbc39386df0ee207043c4815120b201ec23e80ef05ca016c02e8160877311d436c8af707cd0ede0ef805f08de1a7416890611c5d06e62f6862307fa41643b787710efa1e2c0dc8f4c86bf1a04345847511d102860138a5c804709345e9907101ba0f2c7eb8af1076e2ee41dc835f049a207c033802300ca18d41de80210142477c5e6907101ba0b547a2905b0ae202fc5cd867d0c3616c46ff8e011c1233ac6fc8df7088a102220cc2491735008e27a802307790ee612684ac86bf2bc41db824d103e18d41de802108320d7a10bc549042d0ede34180e101b62f6c83880dd0796122479783b7077204541268bf50962325c01480670a7d2fd606e82431ff12f6e83880dd07a11a0e341905a979b2f34341905b049a2f4a5e6c24d179a2f4e1cc853e895b43a425683bc979b038406d866b0076477c08e4bc79456089a578cb9901b60f9c340839920b51fa612480be865f2bc443642ad9ada32ac6b78d5f1ac6357401a8547065e025a0d4c2ad0415045e0f281a9022e04643f448898b22338a432c3c50cd108ae1158d9c8b7319245a245178b72222434842018a2e08021c1d0ed07051fa63f489d08cc718bc24ec6a30cc5106e08a84b110ca12720e7ccf1113210f4719408b8116073c2a9841a902320444d147698ed23c422afc4ff0b22157c8094a95952a3d025e0c39323d1212e42589a69753143c1b0412f894604ba5ccc24d0a7d2e46709866519e518b63169110938b08e44e24b898a1e436235ac5090d6926d64da8dcb0a0a37324dac50109fe373a448c52b112122962c491048dab2d0c6c045d99f920e721c1c6630bb20e0a1a5c7430da909ae281834a84cf07840f188a48197099c135407f80fe032a48fc9b5123d22ee2138e0e875f2c7c1d7484d8942))))) (q (q (q (ReplayFast.packedGroup 6 0x24223ec24d0a6a143423e4889825a44720aec15d038121c634e846f0ebd1f4e5f28f1c8f0f042408789448d73042408689b689771e1c35c9094893729945258a6b126625745334491808616d42f3828b0976259a1adc04d009e1ea20b2c16506b500a60148d8c835f22f448b81af12210dd61ba87530e12126c2268490884f10942138ce48b2b04543e94025804a16520dcc0250371214601288a4904f009478a481b804a3bfa402c0251785039e01280e68fb700948a947cb804a41a23c5c0250f15070601281c08ddb0094376467b804a19ea3c7c0250fb51e36012878e8f1300943c6474b804a1e2237dc86f174117ce77991e50799178e7148e3f0b2238f22efc4b90bc116de285870709f515fe3a58f6e8a4b16dc3e58f71089a121432f42d5a3fa433408a82d50a16403c8e884b088ff3d1479d86a504a1108666c842116ed08be19c8250840f0e4c0638399001d08161218a0c825f08bc79c85de800f11c435184b5064e04bc1028825000e004c7d586a31f4e14fc37d82451ff508165e084c6825f12d435185e30cce3f5c08a83271036102c29b88e703923eac2e184b913ea214440280411fbe028c26384750afe116c2928225025e4364102412f840e1f1431e82f90be621c4097847f1112128c5208a6914a2209c44988fc911329bc49a80ef149911fe7128e1f1c5238f423f8e3e825f29145418a3514ea04bc53e45f38be6467c543868914a521c64d089a9123203bc4d74805900a214625a86a3022a206c20585370782133411381c7089e2ee2292cfff0a4a102a2f1c4b5064e1a8c40d85e323321c1a414ca23125228640778a1e904f2444484895d114d20961c984c68c6f2abc5db44cb8a3e2b9c31b81c508ee132a40dc4b50a1e19a2409ca6514e629343fa88ce901722246704321996e2a146bf42ab86420aaa3fdc32122850b9619082e489630c8425844f5864213d22fcc3210bf1045e19081168fe70c845ae45178642145a3f0c32113891f461908aee8f9f0c845be47cb8642257a3d4c3210ff51e1619089d086eb0c841ba476186422ca23a9c32113811d2e19089688e8f0c84589471b8642273a38cc32110151c2e19089e2891b0c842464709864225b2040c321010116de19085b68e0f0c848fc46ff864231c237dc32121b51bde1908f568d6b0c847c746ad86423cba348c3210fa119ae190866a8cbf0c8434841d58642075211cc23923850b6616c889a8cbb232452483ed1495186686682d48bcf0a2c3a940878642021c111456783be3f6a1efd1a90d1d051e0a38c8c840f148c10342eb81fa289216bcbb11491075e2f780cb0ace1862065c1d9221d0306190828701ee032c2f380c1054e089416b81d70cba207c31a8bcb05da0bac34881d5229a472c28683df07951976190859b15d23d5a16bc28712e2167419b881f13ae0942060c28701820cdc16b45e7866a0b720ebc321043208d40eb40c18bce03042cd881e84cb00541328ba0886b10cc21a8ce4818f15dc82580c68ca7254c186891a8ca32c541f68b1a8c4f077c7cf90408bef045411280af0dfd0d6e49a8919021e24a2190c32106b617da30dc46116f50be617c8ed9123d17ee28190248bef425c5de4055a122015213ec65d0cbe09f22efc69f1715049e0938b728bab01445ea80031f01165618e85ef177d0b86126893a80fb2b9437d807c842f00dc21f834280fb0b8403e82168b0b240c531456197720f322afc64b0a0a204a062c46701891506001806886871ad41a1417d8a0a175468f881a8247192c282854902461e6c77c870d02f913be17084ee82fb169c0be4531864a22fc251891285570aac4e744bf9f860e7a25eccdd005e30f2117c56d045d12ce28a83790a6111fe2a3855e88171f2c33344018c96134a060c0c111290f8e2838f1a85f7128c17d43b58bee43ca065c68b019506ce02981b282d705ac58143ab80061fca130c11504c10dce1d7837283fb14240fe437d822a27f21bac94313810d762838560866304545af432f896a2eb20f3c4b303cd0c9e25a8668811311fc044905886471a6c34b8b4c85f307640ed81dd11450b9e3a582e716962d3a173c37d1b2d0b6616c8e2106ee317a16cc375071e315a163c61b14ae289418489b0858345a449442af926e24d449c893f1232054c49742ad9b6e140c6c441bf8712140c0df428f849602fa127c0490d5a41f20fcc0d121e907de09a82b2833b0b6439a4197973a26ba0c7cf6f024f0624112812682df08947f882410445049e0b7812707a105be0938115032e06740b7854100063a3c87487e1044e4284588416f849a074c4b48327064612e41138adf0445049e83a91de81fb22d47048e030c92381a05cca2315420b1c558407788f216fa033c22505f1011e6198d6b1abe011c69640658a121752001c7e9000500a61df8dc4800702e46b68003072a07e409380b901ba038406d806500ce008c1b48d531aca03346b080291ad6164403b8826805334b40668d6b177a35a469f816f03ee023c014866b01fa335c3a38d6680ef1e8c3b083f8800702e406e8003195501d67cd8d6a800702e40fc80e101b601940338023019a0da403b81f7049e000c03a807900520a3c385834f0e7e1b2404c82ad0cd60abc8c98181031d0abe07080db004601dc0fb824f00ea00a403c82ad01fa19ac001800d0e16) (q (ReplayFast.packedGroup 6 0x12e454485c705c211b419487b103d6078408a862506021a2420885ed094229ec54081390ffa05a435a8566903b02a431384b91512171c170846d06521ec40f08a3c8c4f02a41948fd70c4d20060ac892082af055c49047ef816a284a3e8c1e1123a1c3a101c0110036080c3f7477b86d231bc038830398de1fa463780dd0492382c3e28c6f06060da487482390d1e090c7e386e589d21d52181c30306d22cea27ac50b09ea2f12369c8a113060fbc1624633954e18ca366c92313b627c44ae89ec84f70d5c82f89e080cb169c13d864b00c90e0e1648b0881970b2406543518a920d4213ac38304e919ce4ae89a088930cdc05f419390da064c7dc42fb949a24bc5288a4f05f619cc15541b18ee61b4422481bd03620352336c7c505b635a2313c24d05c2294c4d69173151117fe31a881c857f23ac15f458f914639ba2b3c6ff1709152e5f682ba896319fc26644a3967a02a2240c33d0a023c7a15fcaad06022a8a05cc0b90a960afc1668af8824709ec091446b9bfa314c6fd8dd71c0a12bc6fc439180be159c369839088c3182c6dd42ab88c222220e5c1cb05550e0e14085fe80672da4019436f8d3e22d2132c02104c90d6e00390ea86130a342ef8072849f04541c141fd88e61f420eec1ed175d00de01b81fc83730cf4127418b8a062b6a0b9c4a10371058e2c7885082a30fc40a8414f8a1612c208bc117218d01a6001803b00d20d6c8108f6e8297277c3e2825b056502b603a8d6c815302a4353893d015a288c19c82d30492090415e8a3511a6285418e812b016a29d47da8f45135e116c7a8802709562a0a056c93d015a29d40868895100602a2056c9f5015305cc05486a31fae001c25a8251078e14dc1e88667010a412c42c40a9815202b40b9814f23be12dc54980b114ea11d44e9880110be29f45718b07150502a60548173029614fc5308fd7000e01c4632414b815212e44d78a5505fe11aa054c173029e02a454989d2815305cc0a784b702e62a1c29f8a61015a39ac0a588d3015200ac1b740ad82e62a1c0568a6107e20fac4698a6b1fae053c9019146815b29540568a2302c612e44ef82dd151617844aa8b4082c7288c52a89af061201cc4b18cd8815b05cc05689af029e24f453a810914aa05cc543869f1fae403423888d30386116c23a83ef14fa29ac09690a9068e2a0c3e28159094644547be8a00815b05cc543884303d23ed425b8681015a058c58b8a6b07de234c00180a882e7402c4d78a7502e6129c2518a8b0a6e2a0a0b9ca75135e24f408486a50316055c0ac8a45150612ac2638f5108b6295429b8a8b112a458451181730f89062e53a89af127a062c54184ab1ea2295449085371515062e53a89af127a042412688d303b607745458007096a43ac1e38093074a062c372877b090211ae7d58a4483bb26bc49e8627049629520a7ca8b135e19b45458a55135e21b439786e9127a2a2c52a89af061a077434c814f14ea118c08484a708b6225444090ff031a11ac511466d927a2a1c52a81dd11a621b43368627150519b625590a9112629aa313c159124229d2235c7c5148a05cc541414f895629d454181590cd9052e295814f1762257c25c8585029611ac8ea414b8d3e033403883f100be38ec51a8627057a2f643668aeb0fba07ec50a856d02951b3625c89d318cd189e1f8805f160a06f4313414f87e2257c295833912ce1b3436f82bd12be017c8ea89d52006053c51a810d05a625ba4b3c567016a090450a495f92be24ea4b1c93d15c226ba4afc93d0a5624c24a1c93b11a2017c52f492190da0c34804866c8d5b1ab42a047dd82ce096c3ee45318a620344665491f82b22c02489c1dd03c622c2484c533171d175e2eb8d688b6f166c2db47e78fce36222dcc42f0b71240e2a387448187045406147878f0e30dc0168cae91ff143c2da8594806732bc0198cda91fb14542fd48e99f8646a42cf47c183c6116230fc61f0de5116634c845915e91b7627584e3041a2b9a32ac6950f8219522f9d1bb07cd170614b82dc87c31fa45eb419f87c2030c07b85c0805700ac0cf41ad930a1782015c02b072a06b22a7c03d0a81121e0288540835b3d1405f419f80560e54001803d03a6067c0d68299236615fc86a41ad8a1e35ec1d7905f08e217720cfd0710056000c01e8069009e0e545f0819f0a1e06b41d78d7a833f1b740cf43b38766121a015c02b19b241ec2a7874905830a1414c82c08a9f01c401580dd169100ae5b980b1007a01bc00d804f009a1e140389067005605a42f9854f044d239e1ad8540917b0e4c7d3800716a509f613e8b528a8315040374147991a051c55c46b990ee35da2a8c07319ae0e2e35c8550868710a41a1438580e6258c66b437f9ad20e141bf838b1c2922ee2f0912d19c9187e2f5861f0b8a1a543a59092813f027c63f46659722199445d41bb8a1a06ea3ccc0370f3122d634e869916fd1c6607b82872091125e06e8718892b125424b48b395962ab44a7895d15a121364f48efd167d14c664583d519090c961928531094e2132453c3ef16a9229605591e9072614341e290a324161324459914d038e08fa2a7d04b0a9d228e736889b8c9239a23a2cef7151d12be4e583d5095e1d1244ac2710bc225540398ce48f0f00d40188c1c8d731ae43c38920859f0b3c59048919d8a192c7634091877e) (ReplayFast.packedGroup 6 0xe4c6db8d971b12048c1ca8c3d1b120efc6d18d89078a32c46c48db90a8e05ec1df863d00f21d145e7813d068a0a342f0413d82f6362424881231b7213fc2a381df1aee116c24f8369020a04f20efc515067a181c4ac88090f22110c22385f1200237d40f986f282f736e40adc3151aed04f62a380790e8a0f641eb802d0c8e1914325874b0f1a1dac3be8441027a20c42a38515067a13fc0ad86f2827b00b402486bb0d8a42b4030908903be04f40bd882682b7012419e87410d520d040ad8700824736245d48d77024636e418ac64b1b75048e6c48d7709462ea4021884d06c2138c27e8f9d062a0f141df8dbb1b7232c46db8da3067e151c03c8f490f361e843a087a7075a11e47b88db10b4a45e48d2860b07fe359438c83e1062230f4240802d2062048c69943159b72128c021853b175235dc426836109c613f47ce8dbb1b6a36dc0c3858505be0c5438f87230f421eec2b2855f09b210942e78db10c161fc47b889dd1ac916162518ba90cd214ec7ce8db7079a089c3fc85848a7736e40218ba9109a0d8427e8dbb0782368c6da8f010f421e9c29d8db1084a4692251cba90ba2128a307c8611121174602191e701523d142e88ba91552183c25b800717262bec2348db28c1f3d1433484c921aa070c0e282db05ba07744cf45d18ba217545d480a915523d148ef800717262bec23489748947174425145ff89fe36e22ddc5bb0ded048e6dc864b1aae0c440918d4704620b9c6cb80490a2a12042a382251b46427c1df8a2b05be36d41e98187131a0d8a256c4ad0fe117ce6488b8d18cd172e0c08d768b8b0aa416d45b78026479a180c50d1f15037e13782a523760c042cf80df04a109be1528335066e09ba243c03d090d0cb6196872b0f862c322ccc77b073e232a2bec8c9101a29222abc2cd12fd108649f830b12510b3e1678580883f2dbc7794281883e2cbc3078a230502108220fc41f1ad1142e01d84730a8112b680084170521126612083350e150c162aa857c82e301cc182414f822a0b540b880850a16453431a814f17e10b5608a84988513265422841e78036004c2a041718b36155a041c4ad01061c3a098c171010a0b54299811503ce13c40984171810a3d1408a850b103e0b7416d82890bfe07140b8456783be401a2abc08508e21a943b042d58a7e20642ab86f90512142c7c5811510ba09142b3822714560b541e64567815e028c5ad45578a7e142c29e84eb1f1604541258bb703a2217224cc50b16a62b7c0f38538839b07340e38887093113d63328cd6899715ac2b342838f32336a042c8bd010a0a0c27a84ca85070a0c29981150aae13c40f34557850622f40428115121208945e442838ac6142c45e8282899708941e84085822a142c26584f5103e18d45e283c707a2021429b86a30c6e0ef2265c4cb0b3616743b081150a66079c348862b0aae3ffc2b7c3c3044d132e2b1850b05073e9c29f82830c320b5412584ca8acf1a6c2cc453b81f22daa265c50b23fa045435082dd05b60a2426544db86d20582242d0a91579091e3e88fc10092091a225c073130e335a208c2dd19ad0e0e23a8462848f1a6418c91f5089603bc2f68501217e14542e287910d5e1aac37982470f0215bc3c7431b83261bac23d8adc862307cc6ab430f886a27ba182c54d02ca3392180c2a504dd0bc629580a885c318f445d41e78b3a16da0b4c07310d2335a07fc1cd038619ac07f829682bf0fbc770415d8b1618fc3c7415794b6047e467805f1269043652c88cb07de297a085c20900a617ca073c1151211029e1b8879280b7121437b4027814e009c49d8a73144204340b485cd0c7a17846728be111a2077c05486950b9629ec236805b1cf20bc4636405b82d2009c510830f060a26b45498a42804f05a449d8a73004e26b402d810b146602a42e3846d0bde039c1648a81023e188c32a410b80b6009c4d687130216290c08f87b102d21c4c52980a711a224ec0ef8a730f7a1ca43db853b0151047e0b48a7309421c5c540410b8e26009c4d680a7023d016e01389ad02d2029c02d8a530602290c085811f8fba0942085c027135a016c0548a3302d2294c34c80a711a224ec0ef8a730b8e11b4073866d07062a044a183b105c1016e0b480a711a224ec0ef8a73015211b402d8a430636042c3898a3302560b242f791490f8e09043f781c08217009c4d6815f03ce2a02073c169014e234449d81df14e6136c082811e80b724ec5398027135a02a423681690b8e1a541948271014e23440ef8841107a0b7c12081ed0622284c519871d063e02d426d812b059217bc0738383020a042c8a4805b023e1f1c358815d1501009e013893b14e605a40538a5302ae290c49081591502435c128415782d224ec539815714a50bc623a894282d32a24238893b014e29cc0b48a53151212e44d687b1015211b434e81090ebe25744a182e188ea29ea0b4ca89097226b4013c0a711a2090450980b5063e0ce415e80a902d228843898a33127604ac539846d22d6009c5448537150105a6138893b13ea288408381771129029e053824914a5029e53982e103c20ca4054869d0c4e207451980a714420b742e58a7b02cf2a4c47140a7903a28cc054862709722a242e381eb05c204540b48a4322b2059c12d867d0d0e18e41798a81076229ec05382f082d3207451980a90c4e))) (q (q (ReplayFast.packedGroup 6 0x49c09e86a50b3e08e40a380690d4a167c1af857306d2092c8058755039210741e18b6d030e28c42d88d5c830f1ed485e84f4828f049c09e8225034504f612586a5049a0454805800702c20d541ca8397153a482c33089b30b3e070c0e283c50ae608e41af859511161f146b489650e66074c7b78415044e45fc0158263035a0a0426041278d4a3bc4092c207153a036e0e38f0480df0494038805100de004c34180db18e6090c1f386e50419049629f812700e209240928463095616fc2b88b9b06fe296a092c0dd004e116c5888477158602a47c383d10d36094c7eb84b708060dac3c182f1126a049451641278ef608b2060c12713cd029e12285d91f1501b63258acc806b00d40ca8115014e06fc03682450496166c2ce80c1114a0a5c3a382270b8a1bdc17685531fde24242db40c1849606fc193900b058e35da036c0a7032a03041c9845b037e0d2401a806d049a091433782991186286c50280b5072224a2060c1bf032a41c401a81470cde0a6449440a79b7206540a78d89006a161c0538dbb1aee192c8df826c814f362401a819919b900d606081950b0e029c6588035029e061c2cd859d027a36246da8db91aee36ec325826d174e10cc2928db2827b029c6588035030e06540a7858706923e74091800102b60da40548a771b7236cc61e8d9709a211b436087a2814f36e413c8195014e021479f85631b1204f43d1873d187a09a43c9413d8b0e0f8c268813d07862a5a053cdb904f2362428382e703420f0c2c38da307c61e8c39e850b1b12029c61e42e7818236d20cdc3c51b6903060cd8d89018209e64528194837f053c0ca419b818208942c38db91aee215c3d1873d069206546a3814f0a9236ec0cd8b430ac61aca060ccb1006a061c0ca814f018236ea0c3c02d1879030624f8195029e04f42c3818701821b243d283a91b71030606082271962422413c82df1aee184c0df42798ff2368a0dfc5870f423c5c6dc40c1844e06540a780c1167d066e6dc8507069206542c38c3d00621e4c13c81bf06e106560368db6827b183c2c740b98336065424b406d80da32c401a8c3d005a36e42c380b90a4e01b401a82e71b1217fc2c383d7068902e61c4835d09aa14ba036cdb90a4e2a94126824b07b20da48688d89024601045b282e706f201b405f9075078a35943f18299027a02e21eccdb9044a351c2ff85871e320f5e3ce86af0bfe161c1eb4035849a432401a40c18cde03044f44035806a41c46c4814f0b0e32c46dc8dbb0d6e1ce43cf8f171aed0de66d983791b2d00d626d8cb10b0e0f6401a8db71b720d7426a887487b3161c6c48db71b7213fc1a2879d0d5e0f5e85f8d96868b36e42688f1b1b460efc42a4215842a351a0cbc197123100ee01d85e68383018403841a58076239a045c1cb01160752067c093019e06940aa81c0868312ac1e6433d818e14fa18acc2901a2139a159c6cd13d50a564838b4507da2d52116c29504ea286a0f2c8b711da23ec0c988f88217412c08541df8bde1e220dfc0851b75049e21f84291a2d03de07b8c7b184a10dc63a40f7886a1eba02dc7530e12113402d40a1807a1ab2030c24d00c214fc05080f7015603346db8d89037e32c2050c0610692048c66e812701ee016403080ab179e077c4988141028604ec07184b7095602cc4d180a114b5077e07b805905cd049e1a48db701ee016405580610246223412684ed102103de61e80f71b120184091803d04921d246b289df1fc60a6207bcc3d00460d2403080dd0e9203dc3f3812186921dec6dd8db71aca365c30588fc81ef30f4030812701ba0d243f38023055a03346bb8cb119ba060404c86c90e7e0c0c1a740618156018206ccd891b7235dc6dd8d450fc9018607b800301b212f40668cb119ba018435f86c715221f7c6d183bf1b6901860018c3d06d2033403080491b2d03de00180d9097a0da40668d8903be0d3c39f86c9196233742e5809881b3048413880f7000603640ef87e71b12090c56c8369019a0d3c6dc873f0e761ce46588dbb0d921e9c3cf8bb5152202646a38da3213e35dc0c382630abe36d436b8ba68243000c06c81df1b12090c63f8ad9024212fc0018369019a30f487a8d3482431bfc66640f7800603640a7839e81b3000c1218c7f15b2089c6bb821101ee143c37880d9022e0a3423983f30242098c41541218006090c1248c7f044613a410680a91aca0acc7c340d98a1e01cc808812101b2088a07bc349022a0004021824902b608b451282c70eee079407b8848845b0d240ad8001008631fc56c8117231e09340138243142e15b41248a570d3e24fc0f08291057a0ccc3938703045a02cc071431186923cfc2838503029e3b22183c5c71ebd077e54a814f1325056e6c4812302b6077a16ad1b300e5077e43284b90cd2010c1138663093a154c4ab850b0ff613141d0415b9f3a11c2000c00110a904f6307889b1cdd00066dc8d89024604f40ad8527000201641d04001800217cc001857e8003056c2938369078a12441df8d97074200ac00181df05aa368c18880011aad0b5602180f90b6631f45b341df84e22f82000ccb10a8e145419e84ff1b6636c422285ad05421bcc26e83070d8a1d0c000908882b736e40ad81df0be600ac838864b1d95077e31e82d51b6d056e02c83a10c7a0b540ad417b8c9635da09ecd890246) (ReplayFast.packedGroup 6 0x14fc31a83af1e8631fc1d5827b0ea903860018f4314c9027e00182b5057204d407d809e819f19c44cc861b16e101c6001807080970a7402582008117089c11881a904a20b4c19a8337047646ec0454087896a021a05ec9a3015229243738a3a813b0b3405440878cd2053c5c34075878e20ec1e8403d83c21c3c39587c30ee21b7c39882468037041409d80ce8027000c56c8243002601d41138087007a027426f84e10366082c10682a50036088c17b868707ce08f204ec11517be068c113403d80ea090c04382270026092405e82db00062b640fd82bd18fe045c126829b054a3e140708883020a11cc1f9836100862d9c08e820d07be0da41d0872101ca13a42898a2b08b6088c1e6841b01c6001c16f82f7093e02cc30e80a906e6027401e8afb0b8e373a01ec061019a09c401e8cb70b220fe43ac875b0e1a1e7412a8f1d197900f60308271024e164401e822b0565049e03080cd07f21d643ad870d0f3a095478b8d5a807b26d400180cd04e236fc622802d007a2e546d5403d82fe01840668593007a049c32585590542356a093cb3512d645b4598403d82fe4644186812f0e5e00f44b98a9881c33f5c2ee40bd810e01d40018243049231fc56c811709be143c10684731105021e04380748043088c01083f31405021e11380030486092463f8ad9017a07ac12682db0c6a077404340bd800631fc56c811700c20b6c0ee909f1fae267c0934075802603840a7807509be13a408a800318fe147c4458b250a361a3c05e82910532089c10e886f00861d52070c07509d2000c121824918fe089c0a181eb010e3eac0018c7f15b2045c26f84e9022a222c0708f4303460d5c5a991b281c3000c7a1824d004e01840708ed51fae2e4c1f589a514da0c345254143844e01d427484df0006090c63f8ad903d6021c5d9871a81c30934013806100063e541f58f43058901d60098003048631fc56c8117022a038480d84fb00ea082c1068473161d01d6124800318fe052c27e800318fe2b6408b824d004e050c03a850f01bb2cdc14c407580ea03720a1c4fd00c2000c126850d0a7e0da46558c331a5a07e46af40e1844e000c1218c7f01c213840f5808681c309241268539000631fc56c811700c2009c7eb899f1afe16446c0401380062b6413184f109d6090c1248c7f0026089c111801b041a21e2009c2270006090c56c826309e231fc08b8223002600848c085b52365037600183811c2e000c0668c6121ea3742050c5a90b561d2a037c3db03fd00f679b8a908047156430f4003804600f4181803d00063dcc3f4816100b209348dc80271262292434f81e106661cac36f80a1145204ac0a4810500dd028601e80030fd20584126806f0baa2b0c23b816c807b03741df80e10142000c01e854103ce118c26681430cfe1a3c01e8ef308ee138487c848f0779037607080a102aa000c3f4803d0a822f4474781e71ee603740b08061049a21ac1e68fd7096e12ac285817510b607dc14982751282112c1c28cd707160fac5628abd128e24844dc416181ba1fa40018f7303060584121845b0046061c5f383d1096e11dc7eb8ac306060daa0c3c1e702c21d547eb8ade830705843f4800308c6416c33f8e8f02da12ac144416d82da35a4001845c82db09240018023060646e20b0c00320f5050e070803d0a82000c747868b0d02133426784770956107c87c413d9b0205840c58cd9030601047f18d73027a35fc04e8d7b005630d40c58cd9028605b46be837b02c2360c3348186831735cc09e8d7f02da35f404e8d7b005630d41bd81611752360c33485b8830732b46b9813d1afe05b46be809d1af600ac61a837b02c204142188183035627920c3c64912ed05b604e8d7b005630d41bd83bf1aea0f146568d77131605b20b0c09d005604f41d041478b86192433489f8827b04f46be83c51aee00ac61a8cad13160efc0168d7510ee3c1a09ec09d1af600ac61a813d1316051c24f85c3085e19243348463120d04f604e8d7b1aee0f0443b813d028f053c6c1413d8782127c2e1842f0c92219458e8b54813b00ac61a809d195a35dc1e08d81028e0e4c09e4147813a32b40a38bc11afd051e04e8cad078a35f40a38cd90ede360c21e8d810c9221946bb802b186a0e3c5a24147813a32b46c083c11aee00ac61a8f9d027b35fc2c8838f1aea35cc43b8be3139502766c0813d1afe024c015809d186904f60428d831f3a0e4c049802b186a360409e83bf131635f40d586930cd219245cc88be827b02146c18d810a0a3e7466c850d072600ac61a802d012635d409e833f00f2151c6bc853d0602144c69791b703de2e0a09ecd811aea151c656813d10fe35da09ec147195a35d403c802d0e9e1d443a1813d01d6355420b84431ae641f46bf839323ce00444228d2f1e4a0ddc6bb4147809235ca09ecd75067e1ac40f984d71aaa105c6b984430d720d9a04eccad1aee262c6b9859109fe00b404e41279afe36046568d730fa635d2034cd7f031635c201cc161201601a412586a5049a3dbc09380390a82013c4ef8299029e1f142bc859e824f092c09e812700d209348058f6f03a61ccc352875507960d6c1e884e109e215cc4ad85dd0b3e1f145cd89df0526158c39082ee80d301a409381470ac6482c576856e828f01a41228fc906d204f41e58225083901a612681d30e66)) (q (ReplayFast.packedGroup 6 0x17b41558173036e47dc3b685890a3907ce33b83e483bf18cc0ab8c3481c32aec07041d785a21f420e8c03503fd072e0e281ca83830b240eb41b589e20a820d9c2d110e104d6328813482e71a540b941a1863a077a0a2c92507e2081209bca2303ea074c0f981f7039a44b40774133957e257455e41258672277a089c13d1ae10396131901b031503168d88f62818303046c44037829e19bc8388d8901ca158c1878f3f237e0d4c39a86ab1b7633746d986b31b2e031401b84431e4a34d2062d0711b1203942b1830f1e7e46fc1a9873b0f4e1cd43558dbb19ba36cc3598d97006e34d440a8f251b62105c6dd83f71aae03142e94037a0e2362440b8f611aae0a6c01b40e58ac641c46c4830f1aca46fc4318dbb19ba36cc0a28113024a183407280ed1d2a0d346d885a1217104961b481c0822b36dc2308d6481cf27a4811866e818f0c7c05a86ec803314cc06383930732003c40785350a661da42fe8018818f14d481d80c70072039c8428f45036a1f141608cd681cf0914310800f0a6a099c2298451026e04cc1ab80e71659031e29a853300720914310800f0086031c133822d08a2039e11083bb0445031e1228621001e010c5b382491ee217d42dd4053a412049412582db1e0a031c0e887d90a6a0ad4073401980321bda01ec489007a021400284750ecd00f6244859b09ca00142ce8085052e021c29a853306d20af416987210552197c00c858720160abc054837300a629344188a6f106a00f2002c085006a161c7ce856302720da42998535049606cc16e82db04e20a1c14d888f022a16742cd820f152a068400280d10cea0fe43ac875b0e1a1e7412b8d931e2e3652002ccbb195e32b465c8ca91966192c2d38429000906863c38c3509e6068461b8c49068630fa08ac2dd050e0b6c7ce80850b0e02c401f847307e6081c12285f71f86089413681150a860f0c4cf8d7d1b061b546b841b3a01606ca107c0f90a4a0a220d9c1390ac63e74007853308e6087a0d0cc490c96311a09cc24b03420b7414382db08ee007c09c851f0366083c3c29020841f068416e8287003e1674239824511d106862b18f9d001e147c0428477041e0b9c01f82d503424082107c6a500e6429c7ae8769041d0b9e28f91fd048a089c105820d224645ea141c6150ada1e2a045c87d0505000e001808a831f000c0c741e580060792167c00311b50a560018294859b000c2be42cb80061662162c0030931047e001811e821b000c0864169800605a208ac1150a950aee00186d284f7045413d42b98006244a0cfc115033d0ad608a83b28543045436e422f800608ba0d7c003035d0a760018812851304541ba407f800601fa140c00308fd055e001815684f3000c32e427780060be213ac115081509b608a8ae6847f000c11f4269822a0aea133c1150bf10996001826683fb000c0fe4255822a1f3a128c1150fd9093608a868c8493045413b424780060c92121c0030f7d08ee0018846845b04543ba4223822a1fda10ec0030e65081e08a8b5a840b000c4344037800600da00cc1150031080600188aa83ff000c12841f9800622a20fbc00311b907d600188e483e7000c46b41eb800623620e9c00311bd0736001889e8393000c46041bf8006230a0d5c0031189068e00188ae8333000c46441958006231a0c5c11509f5061e00188cc8307000c456417f800623b20b6c00311f5059e00188ca82c3000c47c4155800624320a5c00311ed052600188ce8287000c4834135800623ba097c0031215049e00188f0822f000c44e40fb800622c2071c00311a903860018916819b000c45b40c98006245205dc00311e502ae00188be813f000c4874091800623d2030c00311c10156001891080a702a41b985c719ca042433989a8802729a44d28a6d0ef2292a001c0ab0006092400982dc808f160416582ce800702ac1218249008e07ac0018f4315b21c6c02a80530992024403082d9002611dc0b3855080c3018412691b90f620fac5ab409180a6011c00180e3036613a426f8c7f03d6090c56c871b161602ec7a1911b082e07341de83cc80a7011c00180e3036607ac1218ad90e36014c02a8091097e0e8429181f503d6000c1ab832f04ca2122048c0470006090c0f58ad900aa092400989df05b212dc2a84047808e024412680270492000c05487c5015631fc7eb809f08b6032406680e1144e295c8b589a081c32ce439586df0f86038409585ef014a45244d840e1946e45cc4ce40cd80060ba407140c9925e24fc49585c70eba0cb4059c9191526103204fcfd7015235a4231905b23be0ebc23684ab0cfe24bc49f893912320fec22a4091849a009c04880a90d3619fc7d1849f15862c7c2f4824900063f5c0558243228e12ac7a18c7f06e6282c2e3809f055e3bac3e387c90ee61c943988b3905f6268204fc0a90b8e065c0a587db148228fc49683b11471011e20c80468123455404f404780c2000c12680cd004e081412480fb022a24d45268b390e4e1c0c05580e301c202cc1f58b9f008e296c108800706aa0d5c53b80c9096e02444d340c981520934013893516721c9c34f8205063e15b42f1838314de17b407786410e9502460038a77012212ac5168a710256032207dc0fb01560934013806100063d0c07180e101760fac52d83930c6a1d5207dc1eb000609346b480ab1066) (ReplayFast.packedGroup 6 0x22ca062c0051e61030e002829c817b001416b40bb800a0382053c005103d025e0028634811700144e44087800a14fa040c00503f101ae002812e80a70014093404d800a253a01fc005019100f60028ad6807300144ff4035800a265a00cc005166500560028b78802300140ff400f914e050a004c0c301f2067a002c0870496003c00286a51366167c2ba8573002200e41cf834906aa062c00a804d001200fa00ac7c5107e277a004c00f006a0da42c3802d01a20fe43b186c30d92025c00486e28023003c00280bf073e003c16d82dd0d4a00142cf85730aea474c805835706aa062c12f8011076a2d9c14b40118d4a402c007800500220b7416d859f0aea15cc1aa818b04be014c00a80bf210a006422d83410e4227342e182bd04ee02a41b982af0d2a04f457d8243007a01ac0848c9e80d7402c4d09189135100f6805803501a2307c08081811351006600783a1000b092c00785330a6a001416e803d153a070c07281310826004400c83cb027a402c4cf4019801e001401e85330a6a0b7454e81c301ca00445f74005803201ac0078011079614d4805803500a600e4619800502d20344655406b801e004400c83cb0a6a014c4ef8039000900660078535006a014c008839320e20914043920b00320efc03589df0f8a08ec5cd883f0bba02a41b9849b0b8e14c2035c3af1ad101a606887788053044c6ca864b1b2500560088245178d003e125800f002a01c404080290c52055c22e8c4080531a940408ef123fa00a4035847680531a940408ef102720054038808700220f445cd815700d230ca00ac0710d4a020477891fd029e00d40088015001e00a409c847700d60c52014c6a500520202007c6a50102003c014c0db099d005603886a501023bc4866814f215215dc1e980352016021c0088587048e022c7b88709002a479c1e583a503ca003c1c380f7110a0e34014400f8d4a020477890a90aee1c2400a91e70b7e01c419e801f001d022e045808104761a9477891fd029e021c0088629027201ac1e880690f0501ae2bb81bb014e01aa045c23b00e20204854900b010e29e423b808b24160efc1b8405582aa02ec02a83fd035d029e2fe824d05b611f2045c17f019a05b40b081530295020601a900b0102022c0d183ed1349022e040824b00e2019c01a80870116055c09a8295061a30d2045c08b07da029c02f8109017a2d840d98b22817b09e48b98a6a814f0fb4499408b822e038c11d916104f1020680589a3049600d40438279015224c40628a5a80cf27544f9403f802232aa002c14f048a003c28f8f6314fe1bdc05382b1000a0a4a008c01100720a3c008401d8552145a008c03f00ce004400e803d0739007645280668023019c0088bc1049602c4033859d0b3600fc00880050262021c04084c505ba0b6c1e3829704ba0aa4246843b02ae0072040c08b00ce0044002803f02620b7416d8297054e096c12e82a9010207540ba86f70916124c1e3408b80ce00fc0088005010e071c107824b00d347f4866813105ba0b6c14b825b05521bdc255863a803b30d4002813104960b6c88f85b08023004405e837080230914125806700d200fc0d486f7044a167428f84571ec60a947e1801d002204c4043920b099e3cec8f3874d03860bcc0454069849601a205ed1e900cd015e02b8b2c80d300fc0338131010e1a9490584cf1e760f140e181c523fa0b6c16e81dd00d20a5c8c3837101171ecc0ef406985521bdc255879480cf092c01f80dd044a022c152806900ce25448e983a301260bd44d980bc81bb00fc12582dd0116019c034895123a62a941d1809317e6091405ed20b0502127c05e406980ce1dec1cf80dd007e0894805920923a60af4043824b015e01a43d98261043501a6125877b073e00d422d85871afe268c531893104f221ec8b0806881bb1a942cf8569007e26cc112900b2412474c01a8067057a021c0fd80df073e1dec17a824b0f661dec1cf82cb141231dc13c406781620f147f281c300ce092c043899f027903168b98a628117139401f4067a3a6019a02dcd9b1a9a12bc6d4403f8116010402d803f04962a9405880a30d4a167c3e289df174223fc06e408b80b600fc125808b073e46e2045c77b00b700fc1258245029e2294007808b2372016c1b8408b8bb2016e00280c513bd00fe02d8041007e16741e2882523cd00fe045824502ba2a940588473007d057602d822505b20f0420e408b80b6022c1258225010e0f1416c80b1078211ac5c98355035a261414282ea81172f041e2920a80b70914112800f041206242cd859d029e3f0c0ae808b003a1e0c02d85d683130824043820b0a220622105c00f07023574104824b048a021c5a985e104162c3c1cf84f684130914104800f000a35a4310839d08b9082600782450412083405884728413003c2908a9a807f00fc10480a30df506266b789850a9905763da808b8116161c6b68d6f21c2357c69f8d5d0c960d4207ec7070425011e02385810aae2582067c1ff04620622026cd5f1866087c02680a8809f180c0ae404d809a0f1401c8f450992131c24381c70d0208fa026c2211ad201c4243854f03ce013c02680391e8a07fc8258305077a0efc003827b053e03f4067422184420f342a7804d009e143c3d48007035908866b490710811087e1ca8070841f3f9429f42058d2a)))) (q (q (ReplayFast.packedGroup 6 0x288c569894b158e2f6489691d8805f288c0bb869f000e477c22d8475005e254c4a391311292252c85485ed081e2532017ca230d3e001c5ec8b470e521edc017918912ba2b34429884f157a01ec8258a8c805f001c5698abf158e42a489691f7159d00ae511869f06320fc4003894501ca46845318b4723be42a43938729156e1edc311802b0b1a16443a5860123ee2ad2015c45b1446001c89b91d88047288c00381f508b6185c89681f6804318f40b8401581ee0e2a009cabd020e27aa003c9f5000e12e4039801313be1042009c00709720592005c7130672089c010824105b5001e80681c7096a001c29b86a3064e176c3338275089e01d2001c03f010201ac4ae805280030e540098d890622000c1cc8369002a36e400083d119621f9c35b812100161cd413e8ef91f8e08a41188214802b009c00183990159004e01380030732004c23a8339015a009c24d83ef0475004e82580110672000e1ca839906d2004c0f38449017e0e5481e85d500a21ffc11c83cb0cbe08f482583e702163f1c113826f0396000c84f903f036a137c31785e502e1004e4c98027043a02fc0098001004600544be8b6b1015005601387350e6e1aac3578015005e16446cf8c13005636b2017cd9d177608ac015c3c31ea100566998d3b202634e2009c993004e0f441e581a5074a00cc0098023069e005439b8d331a760db469c402397f2364a00ac34f0e6a1aac00a85911972367c6718d81177606041f78678802b1cfc36487350d56367465b832117760fbc04c40139b1235dc69a8db91b2e32c41a787350e721aac37a809b00de2eea005c1211b2e005469a4009a0960742000c00900e200040058475043a42f2005c0090002021400682ad1b1201c40c791bf06d20d3c39a87650d5636dc66e80131b2e01640498db104b236e46db8515179e009c34d8589029220c406986cb0d9e0284377800b0a8a111c33d4015810a36dc28a85fb069e1cd435586f51e4a012c28c84431aae0a6c16182c91dba33747aa8db1020642f2000cdb3000200dc66e807107360f146da84311aee21540c28a770972269a000cdb9001202c40118d89000241c41e0802b1b6e00ec6d185ff0029008e03883490736053c00440138026362408291bf0a4e1dec47e8d968027002400683c51b7217fc6d98db508620f0483d8db51b4636cc1b48d9709661e4435584071b6216cc009844323ae18b448040139e4a121c69a4009805e00dc6db8dbb004636240048db30c12337421b8db90a02365c25987970f4e004a011c02f006e36dc1a484f9008200bc66e8dbb0db21cec3d387350d5610fc1a4833b006e36dc2808027179e024c30481150d3614a43058601207a36e42888d350b1207bc011866f042e469441784490b4601141278d970f120d940d880e2808300bc66e8dbb0db21cec3d3843f1b7219bc0bd84d2805f20bc017834900b61acc0318db11b6601046dd850900a234d46cb88231029018e05c805b008236ec01785090692046c8c380631aca0a1c6dc8d571aee01943dc86b312f1018e6da827100b636cc020802f069236ec30680630cd21acc531864d1aed018e6da83691b72192437e905080b7016c6d880b10809016e6dd85a51b72016c2b18db680b7365c020802f06920cec27c851504d61cd47dd8ef4808300bc6dd8439174e461c6da402f9b763624000800920e226d46d98db71b2e182425987970f4e00bc269842f033500be13880e6802700ac3378400801f120c8578bdd09e2410a006c013001e00240a78db70bfe36e41e08da30a8e365c83a8c3d078a36d466e876f06d204f442a8185001a35945c480159aae13bc77a400d828209fc031802f0d76003407580ed0e820eb46ab80771b61004e0049075001e053c1a483c1078a0c240008db91b4630f46db8d970bfe2eac6da86ab0e8241f422184ad1b6211ec8458ef48013003c6dd801300820f041a4800f02460d540048d7702b602c416a871900e6047423985f701fe03cc162899e8027003c1e28db919ba36d421e83c5027a06140588146801f004c1e08015001e00d601380e107e20fac0c3401587d20042009c3c51ea1003e1e083c500820894058801307260e540038f51163a11d400a805b027a003c045864f1d5e3aec6f483d5056600d43e6408b8116353c6d684af1b3d016e61a80910116016c0f88c4a812332746438c810c9e0f54536405b8116322402d8c828117193c007405b87aa0acc0c280350f9a30846258b671dfa0c24327854709e61204626403585be0bfc57e4015802a016c62140159d5a3adc6f383d5002a12ea009c355016208941c983c1078a010419c8007163a004c09e8035035a261414283a705fa2864329886717b2226201ac11d00e6463c16a80f302d617742d782b70116037c2f14013963a02c41128041012604f401a8b67023a01cc24a816b048e022c1f78012806b06b44c28285074e0bf450c8653084e219c5ec81ce805f00bc08886bd215900660a1802716562bfc5aa401584520042007c0bb0032003c00a803503060fbc4c0400f801e009a00cc01910e6024200ac1e105a21c3c4ae809f002a224c5ac40f985e2009a067d04b0021001600280ce81ef00140a24003800a000a072c005059d0386002810c804f001401340df800a0aea06ec005057d036e002836e819b001411740c9800a) (q (ReplayFast.packedGroup 6 0x94322898e803b009c34d805f07e224fc493892b063e2e942b685ef0f56206c3e18642802f03e41b48071010e3112007c36900e2021c00780f91889003e00b8013000e009c17880a90032002400e8117127e078c1f885c9001d0076237805f0fae038a00cc0071ea2178425b8170802f0af4092400f83e6020a001c241142d00060018045002e089c82582410006005c11982350462003c000804306b2008c2e082dd05b6097c1be4001802e412c11a823104660904001800f08ea0004003835500322ee41e684c3098a12dc3fd802305b600742e040198e2e0064128841716ce170401640198d0a19f412a400f8002001c48080fd06ae19f426182510ac1000e82583930a4e005c23a80070482002406d8003004e2e6c1329191126a0064395872f0f861c941e583d1095612dc1d289a7120a064c8fa8b62800709048258097072602142938017001211d4000845b000e0f2c1e88755095612dc007827707e6030418a81170476000c02a80330c2e171c0554017802e02140234017816209040498007015e028c112801700e644fc0b580cf133e030c120800d015e028c1128017008e033c04b80a70a4e0b5416d8073227e05ac5b3918f020a002401c84ab084500e61208277000e036c15e83330e5e1ba4006809308ea116c1de863b078e127c26181910fc20acc13485e915e601543fa8038808f0034022c001073d005e000802311060b7416d8207052e097400b80568083002404e801300821f1415e80b1096e046400881e9066212c4101404181622d2201fc56b1dd900862e3820480130024010871714a10086004892f000e295c01f80a9004e477c526845b08ea171c1028a4e801326840548a4d001211b44974009807e011c5278475008a294452680210012292c0138041000e295c3118199016e160c0e882290152171c7608ec30ab62d4c0628ebf0a5201242f580e91bc61fac10c8a38809300fc0138047149e11d4054800714ae29342e38021181601145288009149615ac0cc80b703a2076c34d862300821d2c3ed86cb1472035410c8f0c808f009c0228a51149a00840048a4b0ad6001c52b80a902e624ba010c0a9000e295c52685c7008a294401f80270d3606641f78a4b0772293c2f68f9708be0082022c0410332009c85484ab14960fbc6da4041800e295c02089a1094e2932020c00714ae02c452684a110be294201fc199004e29241f880bd010e0b340388c8e807b2084008403b802601cc08782e0806f076c0ec8116806b1a540a4916b0cae06ac0f68194806704248b08347025a027a017c035126229642b38166805b0a4476b801280470a1414c8013802a004c4018a18802b001c2f081708027287400385e1006600b45ec8a23002a00bc39586df004e004c011846d12ba02944e19175079226f2019c02300e600b45118027002606fc5ec81bd0cb604fc09d812d002a001c68c847515a60b84563402f804e1a7c0df80230652001c16391da805b288c0268007144a004c00385e1004606fc48d8653129244c425387c11d8e12ac4a6402b8c021d2a011c0150652008c1dc8a23005600b48988828805b00540118bd90056001c06d8a2307720f4c0bb8369037e0ca4064802d158e44b4414402d83c60ccc39587c30ee21b7c233812d1f8247d407781d720b20d1c024805d0a520d8c1a58f08805700540118a230772001c4a98ad312ba2b32011c1bf03c6001c011802b007a2b1434f91db096e224a015c02b128e288c00a91df08ea04ca015ca230d32008c0bb801506d206fc0f18319016e009c00985970fea476c39787270e5a1b443ab87ad02be3ef41ee84cb005a012406b90890a2a1b1435583650bda058c0774023800e00ac0118ac4805706fc0f18007004600f44a984b71446224c5a340238652001c25b85e10c1e004c54980dc802b288c0038a25004e1a7c0df8013002a476c395872d0f861eb450d852b08ca19dc50e912d08d2184200aca1b037e009c00983b7000e1082009ca23002600540e9800703ea00ac22d81f7039a44b4102806109563d4409b40158026001c0fa81f7005611d40f581cd0a5600544018a19040207840114015802a01cc170402b8026001c0fa81f723be3d1407d8a1922e60732010c1b70efe47dc3e1802e802700840158013215200dc003803300762534329891b1296069c4a9403b92ba26f45698801159d00ce01581e30652004c8548037000e1a6c56680330856252456389bb159201a45c04021802642a401b800714323d14401845b00e6178450e8007004200ec56a89bf02120b8201dc007144a0b848968109040a26f2010c0070042254a009c037000e0fbc5628abf0026127c25b84ab13722b0455e862302b20ff40448946802700dc1f78abf1ea228644a380470056119c4ae812d00260d1a01bc00707de00dc5598ac5095211d450c91df13722af48b98946806f001c1f883b914c642a455b80371432200c039838b05c22ad201bc3f1000e298c194802b043626dc25291370f8100ce1f783f108b6477c15c8485006e00cc4db89b912360ee458c4037956e2b044a683b908ce2b3a019c86d0e620c3434f8319094a2b7402787c0805f1644308402b8d3e0c641f78007144600ac8ef802f08b611d42c8858b006617b401b895d01de01b42ae4037800e254c4a3913121522014311894c8067) (ReplayFast.packedGroup 5 0x5c53290a9077229c453783af0ef2064c18d81d7170247d404a8902802f1cb43d680270d3e0fbc2b5803f1126005c318401f8152002c0048027062e001c53b8a6306e611b423a911b0cd9005e39487b70e4e0c64311802b0e21002e0058241002e008a005c027000e24fc34b81170012078c01491db003e24640168939001624d2016c027022e12ac85488931265007e0048117004e001c49f86970052476c39487b70e2e02a400f893480530024003893f061a02ca011c00f1261007e1838938802f003435380071e8a14b47da8475123224fc49a803b0e26009c0548939126e27dc495400d802202a40038a17004e003429684a91422283c49383af00422832006c00f1411002e436872f0e4a1ba418684a70c4611640c6842d011900160d28017001a002c1cf8004802f001400b84b7001600140d28013051a131423a84ab15c6007c00083cb00860d540cf81fc803f0efc1cf400b896e001400080110652007c05384751ece06947ce8473097e0fcc04b8013050e053c1b482710046002c3aa82df07a600b40148d89196236e45d38d771b760fdc325817c80532a5413880290f261cd439f87370d561c8c3ad883907ea03444c58cb90c960c4a014c2711b0a00a46988d71177609cc189402d986a13cc61b8c49183a311c61f864b085205f2011c013000a000400f80a708ea3d9c0d28f9d08e612fc00384c5050e053c1b48271044a0f0c2fb82e500fe0f4c011802d01e230d2016cba3152a1e4c19587350d5620e44258429112e35246ac807d1b81008e6c48c3d0062036200fc017000b003c00380270646298c009845b020a11dc0028a5b0152171c011828b1e22007a002c00f000e009c1918a63098a004c22d8105000a0096389801f94b602a40b389311452171c403400580260a1c008801f046e00f400287f280470ce400791b9004e021c7168e450b22391a00ec00f02cd004e039801313b2004c00883371f69004e009801780020332009c0730026003482480f5096e2d42009c071002612dc2ef8017010e02c454a878718de089c3348a63003a30d44c88d7f069e0f3c2aa808f02de00f40ce8d2e803b298c18583cf00121554047816e802f021c03884b90bbe004c6378a630af630cc6b785cd02ad003e0038369010e003c00b802705e202a400e80090046045c11d80e308de078430b85c702ad008e007801706d2021c01382f1015200740118009000e0c5c1f8893f1c5601040cb830d1afd008e00480a9004e0bc41b482bd0046019c0a84023800e045c071846f03c2185c2e3811e803b009c34d800704820ce46bf8713057a007408b80e30356072423785ef0ada))) (q (q (ReplayFast.packedGroup 4 0x5245168a7114de02d4311891e8037009c34d8837021242345174019804e1a6c51b883714ed005e00486a7002b001c00b800b001202a400786a7003611b47a2852d1f6a11d400a400380121a9c00380030032006e7da89a6803302a435385c7002f3ed44d840038012004c389802701521a6c003800b006e005c2e3846d0212038c51b86150196070438286db0dc2162438a81a100060a8c30e8f4f04a60b8c10882f5148d005e389802701521a6c53b8a2d0c7e0c742f78f450482116c141800c802b009c4d589a7004226a2009c019001100467a88008801f00240078011000e005452d871311710046003800f14c6002425b90a308b6009c054869b01622d2408280250025002600b801d002e001c00580a90022002407181a322e6052200bc017003600468ef80010021006e00b81e90152002c0048027168e1cb43d687290f6e1cbc3ab86d10e561b7c393831705a2078434f8319000e20b453184b7152628ec00f80e1005e29642b585bd07ba057c01f87cb00f2017400d86050bda06e4094814c803f2a4c27b8a630152009c8548a5d060e296a00bc0a9001600240138b470e561f0c18b8007002e26c44d189a70b8e11b44ae8b0d1352446c4ce40178152002c0048027168e1cbc392872b0f860c5c16881e10d3e007c186917314b6) (ReplayFast.packedGroup 2 0x32c36d87150546094c7a28005052d005e3898339057a127c0548019002e12a400d4017815200d419c8713057a009c5168f450bde04ac34d845b000218548ca8eeb001a1f543e4865902f2031a001c00900261c4c19c82bd004e02a434d800f000e002c0018017006e00647a2852d048211d4006856d0036)) (q (ReplayFast.packedGroup 1 0x3c003800b006e005c0028a771e8a02a43898a2d0bde0c74013869b08b6000430a800d0ada1e2c296862314e100162e187130152171c2368109146e) (ReplayFast.packedGroup 0 0x486a7002a000c00980090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23446 : (runProg 6 (evenMask 217) (s23446,get4 s23446 0) p23446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4116 u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),Z5191,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,(R Z6583 u99 99),Z2095,Z2095⟩,⟨Z3073,(R Z7638 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z225 65),(R Z4652 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1301,(R (R Z5304 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2319,(R Z6853 u99 99),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R Z7737 u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4883 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,Z5660,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z7128 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3525⟩,⟨⟨Z688,(R Z5035 u76 76),Z688,Z688⟩,⟨Z1830,Z5883,Z1830,Z1830⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4198 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),(R (R Z5232 u20 20) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2140,Z6733,Z2140,Z2140⟩,⟨(R u63 Z3126 63),(R Z7657 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4738 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨Z2354,Z6891,Z2354,Z2354⟩,⟨(R u127 Z3292 127),Z7765,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4911 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5730 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z7159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3603⟩,⟨⟨Z715,(R (R Z5062 u20 20) u84 84),Z715,Z715⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z6035 u18 18) u82 82),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2912,(R (R (R Z7264 u18 18) u82 82) u99 99),Z2912,Z2912⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4243 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5253 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2162,(R (R Z6759 u18 18) u82 82),Z2162,Z2162⟩,⟨Z3183,Z7684,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4769 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,Z5561,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6981,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R (R Z7825 u104 104) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4966 u76 76),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5769 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R (R Z7191 u18 18) u82 82) u94 94),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3642⟩,⟨⟨(R u15 Z741 15),Z5112,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2961,(R (R (R Z7281 u18 18) u82 82) u118 118),Z2961,Z2961⟩,Z3859⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4476,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1267,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1267,Z1267⟩,⟨Z2246,(R Z6827 u118 118),Z2246,Z2246⟩,⟨(R Z3224 u118 118),(R (R Z7705 u94 94) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z396 88),Z4821,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1452,Z5600,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z643,(R Z5004 u76 76),Z643,Z643⟩,⟨Z1787,(R Z5837 u124 124),Z1787,Z1787⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7229 u18 18) u82 82) u99 99),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3694⟩,⟨⟨(R u15 Z764 15),Z5147,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7432 u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R (R Z5212 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,(R Z6623 u118 118),Z2107,Z2107⟩,⟨Z3085,(R Z7642 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z233 65),(R Z4672 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R (R Z5311 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2330,(R Z6861 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3256 127),Z7744,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z472,Z4889,Z472,Z472⟩,⟨Z1512,(R Z5688 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z7132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3542⟩,⟨⟨Z692,(R (R (R Z5040 u76 76) u106 106) u124 124),Z692,Z692⟩,⟨Z1834,Z5907,Z1834,Z1834⟩,⟨Z2860,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2860,Z2860⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4211 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z5237 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2144,Z6742,Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7669 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4748 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1371,Z5534,Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6904 u18 18) u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3317,(R Z7786 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1606,(R (R Z5736 u106 106) u124 124),Z1606,Z1606⟩,⟨Z2652,Z7169,Z2652,Z2652⟩,Z3615⟩,⟨⟨(R Z721 u94 94),(R (R Z5067 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1893 u38 38),(R (R Z6102 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2926 49),(R (R Z7268 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4252 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5258 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2212,(R (R Z6763 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3194,(R (R Z7688 u94 94) u99 99),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4773 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R Z5567 u106 106),Z1404,Z1404⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z7000,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3380,(R (R Z7830 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z586,(R (R Z4972 u76 76) u106 106),Z586,Z586⟩,⟨Z1712,(R Z5781 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R Z7196 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u79 Z745 79),Z5122,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z6199 u18 18) u82 82) u99 99),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2978,(R (R Z7289 u18 18) u82 82),Z2978,Z2978⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4496,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1283,(R (R Z5287 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2256,(R Z6834 u94 94),Z2256,Z2256⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7714 u94 94) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4836 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1471,Z5607,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z7096 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u79 Z648 79),(R (R Z5010 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R Z5842 u106 106),Z1818,Z1818⟩,⟨Z2806,(R (R Z7233 u18 18) u82 82),Z2806,Z2806⟩,Z3706⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5156,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2029 u99 99) u111 111),(R Z6343 u118 118),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,⟨Z3018,(R Z7486 u118 118),Z3018,Z3018⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5217 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2122,Z6669,Z2122,Z2122⟩,⟨Z3092,Z7647,Z3092,Z3092⟩⟩,⟨⟨Z244,(R Z4701 u124 124),Z244,Z244⟩,⟨(R (R Z1336 u82 82) u94 94),Z5443,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2340,(R (R Z6867 u104 104) u118 118),Z2340,Z2340⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7752 u104 104) u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z480,(R Z4896 u124 124),Z480,Z480⟩,⟨(R Z1521 u22 22),(R Z5707 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7144 u99 99),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3560⟩,⟨⟨Z696,(R Z5046 u76 76),Z696,Z696⟩,⟨Z1844,(R (R Z5963 u18 18) u82 82),Z1844,Z1844⟩,⟨Z2871,(R (R Z7254 u18 18) u82 82),Z2871,Z2871⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R (R Z5242 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2149,(R (R Z6751 u18 18) u82 82),Z2149,Z2149⟩,⟨(R u127 Z3162 127),Z7674,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4754,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1382,Z5541,Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3321,(R Z7802 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),Z5742,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),(R (R Z7178 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3619⟩,⟨⟨(R u15 Z727 15),(R (R Z5072 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),Z6147,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2943 113),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4394 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5263 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2236 u99 99) u111 111),Z6817,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3198,(R Z7693 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z366,(R (R Z4781 u20 20) u84 84),Z366,Z366⟩,⟨Z1413,Z5574,Z1413,Z1413⟩,⟨(R u49 Z2510 49),(R Z7021 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,Z7839,Z3397,Z3397⟩⟩,⟨⟨Z590,(R (R Z4977 u76 76) u124 124),Z590,Z590⟩,⟨Z1736,(R Z5818 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2743 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩,⟨⟨(R u79 Z751 79),(R Z5131 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R Z6206 u18 18) u82 82) u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2988,(R Z7341 u118 118),Z2988,Z2988⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4542,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1288,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1288,Z1288⟩,⟨(R Z2263 u48 48),(R Z6841 u104 104),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3235 63),(R Z7718 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4856,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,Z5638,Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z7112,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u79 Z659 79),(R Z5015 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1822,(R (R Z5852 u106 106) u124 124),Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5170 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2049,(R (R Z6527 u94 94) u118 118),Z2049,Z2049⟩,⟨(R u63 Z3030 63),(R Z7578 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R (R Z5224 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2134 u106 106),Z6691,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,Z7651,Z3096,Z3096⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4728,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5502,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2344 u111 111),(R Z6876 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3268 63),Z7758,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z502,(R (R (R Z4904 u20 20) u76 76) u84 84),Z502,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5716,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7153 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨Z706,(R (R Z5056 u76 76) u124 124),Z706,Z706⟩,⟨Z1864,Z6019,Z1864,Z1864⟩,⟨(R Z2884 u24 24),(R (R (R Z7260 u18 18) u82 82) u99 99),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4234 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1162 88),(R (R Z5247 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2153,(R (R (R Z6755 u18 18) u82 82) u99 99),Z2153,Z2153⟩,⟨(R u127 Z3166 127),(R Z7680 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4761 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z5548,Z1392,Z1392⟩,⟨(R u112 Z2390 112),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,Z7814,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u94 94),Z5763,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7185 u18 18) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3635⟩,⟨⟨(R u15 Z733 15),Z5107,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u102 Z1906 102),(R (R Z6174 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩,⟨⟨⟨Z141,(R Z4444 u106 106),Z141,Z141⟩,⟨Z1260,(R (R Z5269 u20 20) u84 84),Z1260,Z1260⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z6822 u104 104),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3202,(R (R (R Z7698 u94 94) u99 99) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z379 u24 24),Z4816,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5587,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2518 49),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨(R u15 Z622 15),(R (R Z4984 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1754,Z5827,Z1754,Z1754⟩,⟨Z2755,(R (R Z7221 u18 18) u82 82),Z2755,Z2755⟩,Z3689⟩,⟨⟨(R u15 Z759 15),Z5138,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R (R Z6218 u18 18) u82 82),Z1990,Z1990⟩,⟨Z2998,Z7424,Z2998,Z2998⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4624 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,(R (R Z5298 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2295,(R Z6846 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z7726 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1497 u94 94),(R Z5652 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),Z7117,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505⟩,⟨⟨Z677,(R (R Z5029 u76 76) u106 106),Z677,Z677⟩,⟨Z1826,Z5861,Z1826,Z1826⟩,⟨(R u127 Z2841 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6559,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u127 Z3061 127),(R (R Z7634 u94 94) u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4120 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R Z5192 u124 124),Z960,Z960⟩,⟨Z2099,(R Z6587 u99 99),Z2099,Z2099⟩,⟨Z3074,(R Z7639 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z226 65),(R Z4656 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1304,Z1304⟩,⟨Z2326,(R (R Z6854 u99 99) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R Z7738 u99 99),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4884 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,Z5671,Z1506,Z1506⟩,⟨(R u49 Z2544 49),Z7129,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨Z689,(R (R Z5036 u76 76) u106 106),Z689,Z689⟩,⟨Z1831,(R (R Z5887 u18 18) u82 82),Z1831,Z1831⟩,⟨(R u127 Z2852 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4206 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1075,Z1075⟩,⟨Z2141,Z6736,Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z7662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4740 u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1364,Z5529,Z1364,Z1364⟩,⟨Z2355,(R Z6894 u104 104),Z2355,Z2355⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7777 u99 99) u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4913 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5731,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z7160,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3604⟩,⟨⟨(R Z718 u94 94),(R (R Z5063 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1870 u104 104),Z6063,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2917 49),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5255 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2189,(R (R Z6760 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3184,(R Z7685 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4770 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,Z5563,Z1398,Z1398⟩,⟨(R u112 Z2492 112),(R (R Z6985 u94 94) u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3359,(R Z7826 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z580,(R Z4968 u76 76),Z580,Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5772 u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R (R Z7192 u18 18) u82 82),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u79 Z742 79),Z5114,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1959 102),(R (R Z6194 u18 18) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2965,(R (R Z7282 u18 18) u82 82),Z2965,Z2965⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4484,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1268,(R (R Z5276 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2250,Z6828,Z2250,Z2250⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7707 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z401 u104 104),Z4823,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1465,(R Z5601 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3445⟩,⟨⟨(R u79 Z645 79),(R (R Z5005 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R Z5838 u106 106),Z1788,Z1788⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7230 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3696⟩,⟨⟨(R u15 Z766 15),Z5149,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z6227 u18 18) u82 82) u118 118),(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z2025 u99 99) u104 104) u111 111)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7469 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),(R (R Z5214 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2108,(R Z6633 u104 104),Z2108,Z2108⟩,⟨Z3086,(R Z7643 u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z237 65),Z4676,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1324,Z1324⟩,⟨Z2331,Z6862,Z2331,Z2331⟩,⟨(R u127 Z3257 127),Z7747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z474,Z4891,Z474,Z474⟩,⟨Z1513,(R Z5692 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z7133,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3543⟩,⟨⟨Z693,(R (R Z5041 u76 76) u106 106),Z693,Z693⟩,⟨Z1835,Z5931,Z1835,Z1835⟩,⟨Z2862,(R (R Z7251 u18 18) u82 82),Z2862,Z2862⟩,Z3767⟩⟩,⟨⟨⟨Z35,(R (R Z4212 u20 20) u84 84),Z35,Z35⟩,⟨Z1141,(R (R Z5239 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2145,Z6743,Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z7670 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4749 u76 76) u124 124),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1375,(R Z5535 u106 106),Z1375,Z1375⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R Z6905 u18 18) u82 82),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3318,(R Z7788 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1627 u24 24),(R Z5737 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,Z7171,Z2664,Z2664⟩,Z3616⟩,⟨⟨(R Z722 u94 94),(R (R Z5068 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1894 u38 38),(R (R Z6103 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2929 49),(R (R Z7269 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4344 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5260 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2214,(R Z6791 u118 118),Z2214,Z2214⟩,⟨Z3195,(R (R Z7690 u94 94) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z349,(R (R Z4774 u20 20) u84 84),Z349,Z349⟩,⟨Z1406,(R Z5569 u106 106),Z1406,Z1406⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7008 u99 99),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3392,(R Z7831 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z587,(R Z4973 u76 76),Z587,Z587⟩,⟨(R Z1733 u38 38),Z5782,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z7197 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3660⟩,⟨⟨(R u79 Z747 79),(R Z5125 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z6202 u18 18) u82 82),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2981,(R (R (R Z7290 u18 18) u82 82) u118 118),Z2981,Z2981⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4502,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1285,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1285,Z1285⟩,⟨Z2257,(R Z6836 u94 94),Z2257,Z2257⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7715 u94 94) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4838,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z5612,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z7107 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u79 Z656 79),(R Z5011 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1819,(R (R Z5845 u106 106) u124 124),Z1819,Z1819⟩,⟨(R u63 Z2814 63),(R (R Z7235 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3707⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5165 u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2036,Z6462,Z2036,Z2036⟩,⟨(R u63 Z3019 63),(R Z7567 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,(R (R Z5219 u20 20) u84 84),Z1037,Z1037⟩,⟨(R Z2130 u106 106),Z6670,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3093,Z7648,Z3093,Z3093⟩⟩,⟨⟨Z247,(R Z4703 u124 124),Z247,Z247⟩,⟨(R Z1337 u94 94),(R Z5452 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2341,(R Z6868 u104 104),Z2341,Z2341⟩,⟨Z3264,(R Z7753 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z483,Z4897,Z483,Z483⟩,⟨(R Z1522 u22 22),Z5709,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2594,Z7146,Z2594,Z2594⟩,Z3561⟩,⟨⟨Z697,(R Z5048 u76 76),Z697,Z697⟩,⟨Z1858,Z5991,Z1858,Z1858⟩,⟨Z2873,(R (R (R Z7255 u18 18) u82 82) u118 118),Z2873,Z2873⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),(R (R Z5244 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2150,(R (R Z6752 u18 18) u82 82),Z2150,Z2150⟩,⟨(R u127 Z3163 127),Z7677,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,Z4756,Z300,Z300⟩,⟨Z1388,Z5543,Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R (R Z6911 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3323,Z7804,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),Z5751,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,(R (R (R Z7179 u18 18) u82 82) u99 99),Z2679,Z2679⟩,Z3620⟩,⟨⟨(R u15 Z728 15),Z5103,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),Z6155,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2946 113),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4395 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R Z5265 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z6818 u94 94),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3199,(R Z7694 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4782 u20 20) u84 84) u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1421,Z5576,Z1421,Z1421⟩,⟨(R u49 Z2511 49),Z7026,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z7841,Z3399,Z3399⟩⟩,⟨⟨Z591,(R Z4978 u76 76),Z591,Z591⟩,⟨(R Z1737 u38 38),(R (R Z5821 u106 106) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3668⟩,⟨⟨(R u79 Z754 79),Z5135,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1977,Z1977⟩,⟨Z2989,(R (R Z7344 u94 94) u99 99),Z2989,Z2989⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4550,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1289,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1289,Z1289⟩,⟨Z2266,Z6842,Z2266,Z2266⟩,⟨(R u63 Z3237 63),(R (R Z7721 u94 94) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4857 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u94 94),Z5640,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),Z7114,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),(R Z5016 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1823,(R Z5855 u124 124),Z1823,Z1823⟩,⟨(R u127 Z2834 127),(R (R (R (R Z7239 u18 18) u82 82) u94 94) u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6535 u99 99),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u63 Z3037 63),(R Z7587 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4186,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R (R Z5225 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2135,(R Z6695 u118 118),Z2135,Z2135⟩,⟨Z3097,(R (R Z7653 u99 99) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4733 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1341,Z5509,Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z6877,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3269 63),Z7760,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4907 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7154 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3591⟩,⟨⟨Z708,(R (R Z5059 u20 20) u84 84),Z708,Z708⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6023 u118 118),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u88 Z2892 88),(R (R (R Z7261 u18 18) u82 82) u99 99),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4236 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5248 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2154,(R (R Z6756 u18 18) u82 82),Z2154,Z2154⟩,⟨Z3175,Z7681,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),Z4763,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,Z5550,Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R (R Z6916 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3351,(R Z7815 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z567,(R (R (R Z4934 u20 20) u76 76) u84 84),Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5766 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u84 84),(R (R (R Z7186 u18 18) u82 82) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3637⟩,⟨⟨(R u15 Z734 15),(R Z5108 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1907 102),(R (R Z6182 u18 18) u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2955 113),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩⟩,⟨⟨⟨Z146,Z4448,Z146,Z146⟩,⟨Z1262,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1262,Z1262⟩,⟨Z2242,Z6823,Z2242,Z2242⟩,⟨Z3203,(R (R Z7700 u94 94) u99 99),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z385 88),Z4818,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5595,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2522 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3432⟩,⟨⟨(R u15 Z631 15),(R Z4986 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1762 u106 106),Z5829,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2764,(R (R Z7226 u18 18) u82 82),Z2764,Z2764⟩,Z3690⟩,⟨⟨(R u15 Z760 15),Z5140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,(R (R Z6219 u18 18) u82 82),Z2001,Z2001⟩,⟨Z3009,(R Z7427 u104 104),Z3009,Z3009⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4628,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1295,(R (R Z5300 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2300,Z6847,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7731 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4867,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z5653,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨Z679,(R Z5030 u76 76),Z679,Z679⟩,⟨Z1827,(R Z5862 u124 124),Z1827,Z1827⟩,⟨(R u127 Z2846 127),(R (R (R Z7243 u18 18) u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨Z917,Z5178,Z917,Z917⟩,⟨Z2083,(R Z6563 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7635 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4122 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5208 u20 20) u84 84),Z961,Z961⟩,⟨Z2104,(R Z6591 u99 99),Z2104,Z2104⟩,⟨Z3079,(R Z7640 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z227 65),(R Z4664 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5306 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2327,(R Z6855 u99 99),Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R Z7740 u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z459,(R (R Z4887 u106 106) u124 124),Z459,Z459⟩,⟨Z1507,(R Z5680 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R Z7130 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3539⟩,⟨⟨Z690,(R (R Z5037 u76 76) u106 106),Z690,Z690⟩,⟨Z1832,Z5895,Z1832,Z1832⟩,⟨Z2855,(R (R (R Z7248 u18 18) u82 82) u99 99),Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4209 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5234 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2142,Z6738,Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4744 u76 76) u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨Z2358,Z6895,Z2358,Z2358⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7779 u99 99) u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4918 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5732 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u99 99),Z7162,(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3613⟩,⟨⟨Z719,(R (R Z5065 u20 20) u84 84),Z719,Z719⟩,⟨Z1871,(R Z6067 u99 99),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R (R Z7266 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩⟩,⟨⟨⟨Z88,(R (R (R Z4248 u20 20) u84 84) u124 124),Z88,Z88⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2191,(R (R Z6761 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3186,Z7686,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4771 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,Z5565,Z1400,Z1400⟩,⟨(R u112 Z2493 112),(R Z6987 u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3372,(R (R Z7828 u104 104) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4969 u76 76),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5773 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R (R Z7194 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3645⟩,⟨⟨(R u79 Z743 79),Z5115,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1968 102),(R (R Z6195 u18 18) u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2966,(R (R Z7283 u18 18) u82 82),Z2966,Z2966⟩,Z3861⟩⟩,⟨⟨⟨Z174,(R Z4488 u106 106),Z174,Z174⟩,⟨Z1273,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1273,Z1273⟩,⟨Z2251,(R Z6829 u94 94),Z2251,Z2251⟩,⟨(R Z3226 u94 94),(R (R Z7712 u94 94) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z406,Z4825,Z406,Z406⟩,⟨Z1467,Z5603,Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨(R u79 Z646 79),(R Z5006 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R Z5840 u106 106),Z1789,Z1789⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7231 u18 18) u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z786 79),(R Z5150 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6230 u18 18) u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3016 u106 106),Z7478,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4144,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2109,Z6659,Z2109,Z2109⟩,⟨Z3087,(R Z7645 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z238 65),(R Z4688 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1330,(R Z5424 u106 106),Z1330,Z1330⟩,⟨Z2338,(R Z6864 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7749 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z475,(R Z4892 u124 124),Z475,Z475⟩,⟨Z1516,(R Z5700 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z7136,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3553⟩,⟨⟨Z694,(R Z5042 u76 76),Z694,Z694⟩,⟨Z1836,Z5939,Z1836,Z1836⟩,⟨Z2865,(R (R Z7252 u18 18) u82 82),Z2865,Z2865⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4213 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6747,Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7672 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4750 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1376,Z5539,Z1376,Z1376⟩,⟨(R u112 Z2377 112),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,(R Z7791 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1628 u24 24),Z5738,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2668,(R (R Z7176 u18 18) u82 82),Z2668,Z2668⟩,Z3617⟩,⟨⟨(R Z723 u94 94),(R (R Z5070 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1896 u38 38),(R Z6127 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2932 49),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2218,Z6792,Z2218,Z2218⟩,⟨Z3196,(R Z7691 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z353,(R (R Z4776 u20 20) u84 84),Z353,Z353⟩,⟨Z1407,(R Z5571 u106 106),Z1407,Z1407⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7015,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3394,(R (R Z7832 u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z588,(R Z4974 u76 76),Z588,Z588⟩,⟨(R Z1734 u38 38),(R Z5788 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),Z5127,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z6203 u18 18) u82 82),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2984,(R (R Z7291 u18 18) u82 82),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4510,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1286,(R (R Z5291 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2258,(R Z6838 u94 94),Z2258,Z2258⟩,⟨(R u63 Z3232 63),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4849,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z5633 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z7108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u79 Z657 79),(R Z5013 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1820,(R Z5846 u106 106),Z1820,Z1820⟩,⟨(R u63 Z2815 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5166,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2037,(R Z6495 u94 94),Z2037,Z2037⟩,⟨(R u63 Z3024 63),Z7568,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5220 u20 20) u84 84) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),Z6675,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3094,Z7649,Z3094,Z3094⟩⟩,⟨⟨Z249,Z4708,Z249,Z249⟩,⟨(R Z1338 u82 82),(R (R Z5492 u106 106) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2342 u111 111),Z6873,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3265 63),Z7754,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z484,(R Z4901 u124 124),Z484,Z484⟩,⟨(R Z1525 u22 22),(R Z5710 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2597 49),Z7151,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨Z702,(R (R Z5049 u76 76) u124 124),Z702,Z702⟩,⟨Z1859,(R Z5995 u99 99),Z1859,Z1859⟩,⟨(R Z2881 u24 24),(R (R Z7256 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5245 u20 20) u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2151,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2151,Z2151⟩,⟨(R u127 Z3164 127),Z7678,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4757,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R Z5544 u106 106),Z1389,Z1389⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z6912 u18 18) u82 82),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3324,Z7807,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1649 88),(R Z5752 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2685,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2685,Z2685⟩,Z3632⟩,⟨⟨(R u15 Z730 15),Z5104,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),Z6159,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4400,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1256,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1256,Z1256⟩,⟨(R Z2238 u111 111),Z6819,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3200,(R (R Z7695 u94 94) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4783 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5580,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3413⟩,⟨⟨Z618,(R Z4979 u76 76),Z618,Z618⟩,⟨(R u102 Z1750 102),(R Z5822 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2745 113),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5136 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1978,(R (R Z6210 u18 18) u82 82),Z1978,Z1978⟩,⟨Z2990,(R (R Z7351 u94 94) u118 118),Z2990,Z2990⟩,Z3876⟩⟩,⟨⟨⟨Z194,(R Z4564 u106 106),Z194,Z194⟩,⟨Z1291,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z1291,Z1291⟩,⟨(R u112 Z2273 112),Z6843,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3239 63),(R Z7722 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u94 94),(R Z5645 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),Z7115,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨Z669,(R (R Z5019 u76 76) u124 124),Z669,Z669⟩,⟨Z1824,Z5856,Z1824,Z1824⟩,⟨(R u127 Z2837 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6551,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 Z3056 127),(R Z7612 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2138,(R (R Z6714 u18 18) u82 82),Z2138,Z2138⟩,⟨Z3124,(R Z7655 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1343,Z5510,Z1343,Z1343⟩,⟨(R Z2347 u111 111),(R Z6881 u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3271 63),(R Z7761 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4909 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5726,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z7157 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3601⟩,⟨⟨Z710,(R (R Z5060 u20 20) u84 84),Z710,Z710⟩,⟨(R (R Z1866 u99 99) u104 104),Z6031,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u88 Z2903 88),(R (R (R Z7262 u18 18) u82 82) u99 99),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4241 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1168,Z1168⟩,⟨Z2155,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2155,Z2155⟩,⟨Z3177,Z7682,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R Z4766 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R Z5559 u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6963,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7822 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z573,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5767,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z7187 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3639⟩,⟨⟨(R u15 Z735 15),Z5109,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R (R Z6186 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R (R Z7279 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨Z152,Z4468,Z152,Z152⟩,⟨Z1264,(R (R Z5272 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2244,Z6824,Z2244,Z2244⟩,⟨Z3209,(R (R Z7702 u94 94) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z391 88),(R Z4819 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5596 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2524 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u15 Z633 15),(R (R Z4989 u76 76) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1782,(R Z5830 u124 124),Z1782,Z1782⟩,⟨(R Z2774 u38 38),(R (R (R Z7227 u18 18) u82 82) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3691⟩,⟨⟨(R u15 Z761 15),(R Z5141 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2002,(R (R Z6222 u18 18) u82 82),Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),Z7429,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4642 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1298,Z1298⟩,⟨Z2314,(R (R Z6849 u99 99) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3248 127),(R (R Z7734 u99 99) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4876 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,Z5655,Z1501,Z1501⟩,⟨Z2541,(R Z7123 u94 94),Z2541,Z2541⟩,Z3521⟩,⟨⟨Z683,(R Z5031 u76 76),Z683,Z683⟩,⟨Z1828,(R Z5866 u124 124),Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩,⟨⟨Z934,(R Z5185 u124 124),Z934,Z934⟩,⟨Z2084,(R Z6571 u99 99),Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4124 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z963,(R (R Z5211 u20 20) u84 84),Z963,Z963⟩,⟨Z2105,(R (R Z6595 u99 99) u118 118),Z2105,Z2105⟩,⟨Z3080,(R (R Z7641 u94 94) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4668 u106 106) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1317,Z1317⟩,⟨Z2329,Z6860,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z471,(R Z4888 u106 106),Z471,Z471⟩,⟨Z1510,Z5686,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z7131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨Z691,(R (R Z5039 u76 76) u106 106),Z691,Z691⟩,⟨Z1833,Z5903,Z1833,Z1833⟩,⟨Z2859,(R (R Z7249 u18 18) u82 82),Z2859,Z2859⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4210 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z5236 u20 20) u84 84),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2143,(R Z6741 u104 104),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7668 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4746 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1370,Z5532,Z1370,Z1370⟩,⟨Z2367,Z6900,Z2367,Z2367⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7781 u99 99) u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z512,(R (R (R Z4922 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z7166,Z2647,Z2647⟩,Z3614⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1892 u38 38),(R Z6095 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7267 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4250 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1218 88),(R (R Z5257 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2203,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2203,Z2203⟩,⟨Z3192,(R Z7687 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4772 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R Z5566 u106 106),Z1401,Z1401⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6995,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3375,(R Z7829 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z585,(R Z4971 u76 76),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5777 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R Z6198 u18 18) u82 82) u99 99),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2977,(R (R (R Z7285 u18 18) u82 82) u118 118),Z2977,Z2977⟩,Z3863⟩⟩,⟨⟨⟨Z180,Z4492,Z180,Z180⟩,⟨Z1282,(R (R Z5286 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2252,(R (R Z6832 u94 94) u104 104),Z2252,Z2252⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7713 u94 94) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,(R Z5606 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z7095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u79 Z647 79),(R Z5007 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,(R (R Z5841 u106 106) u124 124),Z1791,Z1791⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7232 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u79 Z787 79),Z5152,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R Z6231 u18 18) u82 82),(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R Z2028 u99 99) u104 104) u111 111)⟩,⟨(R (R Z3017 u106 106) u124 124),Z7483,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z5216 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2121,Z6663,Z2121,Z2121⟩,⟨Z3091,Z7646,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5431,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2339,(R Z6866 u104 104),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z7751 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z478,Z4893,Z478,Z478⟩,⟨Z1519,Z5706,Z1519,Z1519⟩,⟨(R u113 Z2575 113),(R Z7139 u99 99),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3557⟩,⟨⟨Z695,(R (R Z5045 u76 76) u124 124),Z695,Z695⟩,⟨Z1837,Z5959,Z1837,Z1837⟩,⟨Z2870,(R (R Z7253 u18 18) u82 82),Z2870,Z2870⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4214 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R Z5241 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R (R Z6749 u18 18) u82 82),Z2148,Z2148⟩,⟨(R u127 Z3154 127),Z7673,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4751 u20 20) u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1381,(R Z5540 u124 124),Z1381,Z1381⟩,⟨(R u112 Z2378 112),(R (R Z6907 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R Z7794 u99 99) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z5741 u124 124),Z1629,Z1629⟩,⟨(R Z2670 u20 20),(R (R (R Z7177 u18 18) u82 82) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z6135 u99 99),Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4393 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),(R (R Z5262 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2219,Z6812,Z2219,Z2219⟩,⟨Z3197,(R Z7692 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z354,(R (R (R Z4777 u20 20) u84 84) u106 106),Z354,Z354⟩,⟨Z1410,Z5572,Z1410,Z1410⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7018 u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3395,Z7836,Z3395,Z3395⟩⟩,⟨⟨Z589,(R Z4976 u76 76),Z589,Z589⟩,⟨(R Z1735 u38 38),(R Z5817 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩,⟨⟨(R u79 Z749 79),Z5128,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R (R Z6205 u18 18) u82 82) u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2987,(R (R (R Z7292 u18 18) u82 82) u118 118),Z2987,Z2987⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4512,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1287,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1287,Z1287⟩,⟨Z2262,(R Z6839 u99 99),Z2262,Z2262⟩,⟨(R u63 Z3233 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4852 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1492,(R (R Z5636 u106 106) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R Z7111 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R u79 Z658 79),(R (R Z5014 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,(R (R Z5850 u106 106) u124 124),Z1821,Z1821⟩,⟨(R u63 Z2820 63),(R (R Z7237 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5167,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2040,(R Z6519 u94 94),Z2040,Z2040⟩,⟨(R u63 Z3025 63),Z7577,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R (R Z5221 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),(R Z6683 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3095,(R Z7650 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4726,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5501 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2343 u111 111),Z6875,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3266 63),Z7755,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z491,(R Z4903 u124 124),Z491,Z491⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z7152 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨Z704,(R Z5055 u76 76),Z704,Z704⟩,⟨Z1860,Z6015,Z1860,Z1860⟩,⟨(R Z2883 u24 24),(R (R (R (R Z7258 u18 18) u82 82) u99 99) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),(R (R Z5246 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2152,(R (R Z6754 u18 18) u82 82),Z2152,Z2152⟩,⟨(R u127 Z3165 127),Z7679,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4758,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,Z5546,Z1390,Z1390⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z6914 u18 18) u82 82),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3325,Z7812,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1650 88),(R Z5761 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2694 u124 124),(R (R Z7183 u18 18) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3633⟩,⟨⟨(R u15 Z731 15),Z5105,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1905 102),(R (R Z6170 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4440,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1259,(R (R Z5267 u20 20) u84 84),Z1259,Z1259⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z6820 u99 99),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3201,(R Z7696 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R Z378 u24 24),Z4815,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5585,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2517 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3418⟩,⟨⟨(R u15 Z621 15),(R Z4980 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1751 102),(R Z5826 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2750 u118 118),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩,⟨⟨Z758,Z5137,Z758,Z758⟩,⟨Z1989,(R (R Z6211 u18 18) u82 82),Z1989,Z1989⟩,⟨Z2991,(R Z7423 u94 94),Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1292,Z1292⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6845,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3241 63),(R Z7724 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4862,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R Z5650 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z7116 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500⟩,⟨⟨Z671,(R Z5020 u76 76),Z671,Z671⟩,⟨Z1825,(R Z5860 u124 124),Z1825,Z1825⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5176 u106 106) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2053 u38 38),Z6555,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7633 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4194 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),(R (R Z5229 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2139,(R (R Z6731 u18 18) u82 82),Z2139,Z2139⟩,⟨(R u63 Z3125 63),(R Z7656 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4737 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1355,(R Z5519 u124 124),Z1355,Z1355⟩,⟨Z2348,(R (R Z6884 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z7762,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4910 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5727,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z7158,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3602⟩,⟨⟨Z712,(R (R Z5061 u20 20) u84 84),Z712,Z712⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z6034 u18 18) u82 82),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R (R Z7263 u18 18) u82 82) u99 99) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4242 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R Z5252 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2156,(R (R Z6758 u18 18) u82 82),Z2156,Z2156⟩,⟨Z3182,(R Z7683 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z335 79),Z4767,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,Z5560,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6977,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,(R Z7824 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z574,(R (R (R Z4936 u20 20) u76 76) u84 84),Z574,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7190 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3641⟩,⟨⟨(R u15 Z737 15),Z5110,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1955 102),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2958 113),(R (R Z7280 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩,⟨⟨⟨Z159,Z4470,Z159,Z159⟩,⟨Z1265,(R (R Z5274 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2245,Z6826,Z2245,Z2245⟩,⟨Z3215,(R (R (R Z7703 u94 94) u99 99) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u88 Z393 88),Z4820,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u15 Z634 15),(R Z4991 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5831,Z1786,Z1786⟩,⟨(R Z2775 u22 22),(R (R Z7228 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3692⟩,⟨⟨(R u15 Z763 15),Z5145,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,(R (R Z6223 u18 18) u82 82),Z2019,Z2019⟩,⟨(R Z3013 u124 124),Z7431,(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4648,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1300,(R (R Z5302 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2318,(R Z6851 u99 99),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z7736 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5656 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R Z7127 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨Z685,(R (R Z5034 u76 76) u124 124),Z685,Z685⟩,⟨Z1829,(R Z5872 u124 124),Z1829,Z1829⟩,⟨(R u127 Z2849 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3737⟩,⟨⟨(R Z940 u20 20),(R Z5190 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2090,(R Z6579 u99 99),Z2090,Z2090⟩,⟨(R Z3068 u124 124),(R Z7637 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4104 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23446 ok23446)
