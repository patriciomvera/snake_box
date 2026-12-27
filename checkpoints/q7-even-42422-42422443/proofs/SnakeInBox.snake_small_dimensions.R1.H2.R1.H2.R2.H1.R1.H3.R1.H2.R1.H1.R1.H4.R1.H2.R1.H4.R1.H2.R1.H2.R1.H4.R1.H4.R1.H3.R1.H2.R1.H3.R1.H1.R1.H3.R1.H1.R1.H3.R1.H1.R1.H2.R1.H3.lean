import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s21682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039055815114776) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 119860189937748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 8117396144929766834212) (lf 121510733439179) (lf 121510733439179)) (lf 3227955)) (node (node (lf 5033517067) (lf 981870486714220572) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 882810539720867852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 882803388063383602) (lf 1892515) (lf 1892515)) (lf 10939924496)) (node (node (lf 5570453523) (lf 13826097230) (lf 5570453523) (lf 5570453523)) (node (lf 112163609419970) (lf 122608700391484) (lf 112163609419970) (lf 112163609419970)) (node (lf 16980549875) (lf 1098993765584617532) (lf 16980549875) (lf 16980549875)) (lf 927820693310210064)) (node (node (lf 990879889489084556) (lf 963869282075836468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1071978770998050958) (lf 14966161512) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2105567) (lf 12482723864))) (node (node (node (lf 1597587) (lf 900815593455075356) (lf 1597587) (lf 1597587)) (node (lf 1433745) (lf 119860458373204) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 7748515306650433257508) (lf 53332555816989) (lf 53332555816989)) (lf 3211591)) (node (node (lf 1206980094371930116) (lf 100067638165556) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12416639157) (lf 122606552842276) (lf 12416639157) (lf 12416639157)) (node (lf 565285) (lf 1098979471933276216) (lf 565285) (lf 565285)) (lf 109964250284060)) (node (node (lf 1237015) (lf 16912449620) (lf 1237015) (lf 1237015)) (node (lf 8486466157489772093634) (lf 122608700719172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577896633) (lf 107759387934788) (lf 16577896633) (lf 16577896633)) (lf 13422952464)) (node (node (lf 1237135) (lf 864793388674187322) (lf 1237135) (lf 1237135)) (node (lf 1089988771729391762) (lf 74773770502152) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8657969249) (lf 98961684070424))) (node (node (node (lf 2617319431) (lf 837755298235498524) (lf 2617319431) (lf 2617319431)) (node (lf 102816619585683) (lf 8855401038958056620110) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053652125) (lf 972867686445547556) (lf 139103053652125) (lf 139103053652125)) (lf 3408215)) (node (node (lf 1140973579) (lf 12214501430) (lf 1140973579) (lf 1140973579)) (node (lf 35738222026805) (lf 860285396503117862) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584211023) (lf 945857083797553208) (lf 7584211023) (lf 7584211023)) (lf 1638595)) (node (node (lf 5973155865) (lf 981880382318870574) (lf 5973155865) (lf 5973155865)) (node (lf 1486237360290619402) (lf 122609103339594) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980599019) (lf 1098987168515063878) (lf 16980599019) (lf 16980599019)) (lf 963882480107700240)) (node (node (lf 10805813393) (lf 927851487286640704) (lf 10805813393) (lf 10805813393)) (node (lf 1761367) (lf 828739304229896204) (lf 1761367) (lf 1761367)) (lf 3285391) (lf 1080969471201902616))) (node (node (node (lf 9739988966106397196292) (lf 1008916278163537948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094074917) (lf 9298167937122211463254) (lf 4094074917) (lf 4094074917)) (node (lf 1843297) (lf 828755795293700138) (lf 1843297) (lf 1843297)) (lf 3375473)) (node (node (lf 9346855575561) (lf 13691781184) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 122607492530226) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323242064) (lf 107759119401020) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 107214598209590)) (node (node (lf 14698111123) (lf 8265006135112823734324) (lf 14698111123) (lf 14698111123)) (node (lf 121509793849485) (lf 122609640210514) (lf 121509793849485) (lf 121509793849485)) (node (lf 114852675792889672121417788) (lf 990910672257384536) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 10469212184)) (node (node (lf 127005875364007) (lf 8855401031261475225664) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798001593970114710) (lf 1098955282677825548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227925) (lf 981897974504865816)))) (node (node (node (node (lf 1161938600137375748) (lf 102265050841116) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11409850508) (lf 981902379933450326) (lf 11409850508) (lf 11409850508)) (node (lf 138003542139035) (lf 882795691481989156) (lf 138003542139035) (lf 138003542139035)) (lf 3359035)) (node (node (lf 11476787339) (lf 8043744272225569259548) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 76972189941772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 7969876243231931924530) (lf 1990819) (lf 1990819)) (lf 981891930814890000)) (node (node (lf 14161240211) (lf 16107798640) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 118760074313788) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 1098997064119550012) (lf 2023543) (lf 2023543)) (lf 1080943082922508304)) (node (node (lf 221199) (lf 1135006070466052148) (lf 221199) (lf 221199)) (node (lf 62127843434513) (lf 134155384815724) (lf 62127843434513) (lf 62127843434513)) (lf 2056415) (lf 13825064984))) (node (node (node (lf 106501) (lf 900818891990007836) (lf 106501) (lf 106501)) (node (lf 1974465) (lf 981902380201885782) (lf 1974465) (lf 1974465)) (node (lf 68725987057749) (lf 891802891542118436) (lf 68725987057749) (lf 68725987057749)) (lf 3162443)) (node (node (lf 13758472331) (lf 13691682868) (lf 13758472331) (lf 13758472331)) (node (lf 1531963) (lf 1004413778584485924) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 882806689014251576) (lf 16577781927) (lf 16577781927)) (lf 1008895937198424092)) (node (node (lf 5838675991) (lf 138552827412566) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489704943750) (lf 108858027147334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443449529) (lf 945863680867319876) (lf 16443449529) (lf 16443449529)) (lf 123154966773776)) (node (node (lf 1826959) (lf 1008916280176803898) (lf 1826959) (lf 1826959)) (node (lf 5973385299) (lf 990866690986868744) (lf 5973385299) (lf 5973385299)) (lf 17249050865) (lf 1135006070465789976))) (node (node (node (lf 10134560903) (lf 900825489059872796) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 9298167932724164952142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9298167940976811278492) (lf 90167202086948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3391835)) (node (node (lf 5301985295) (lf 138550679928886) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860085) (lf 105014501376038) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175194343) (lf 972878681561825336) (lf 16175194343) (lf 16175194343)) (lf 13826023502)) (node (node (lf 3959660571) (lf 819754093865517108) (lf 3959660571) (lf 3959660571)) (node (lf 129206509478091) (lf 118753631862864) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315707) (lf 990910671452045392) (lf 16846315707) (lf 16846315707)) (lf 7896134284241535614992)) (node (node (lf 15100813457) (lf 1135017070146060352) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215052822) (lf 972854491232043020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211529) (lf 117661166649368))) (node (node (node (lf 1188963496839159814) (lf 112160655704092) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101716973740197) (lf 122604673794056) (lf 101716973740197) (lf 101716973740197)) (node (lf 106390194929471084095537184) (lf 882798990016872490) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3539313)) (node (node (lf 10035389081661512728588) (lf 119859653066816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 96718788228421268288241696) (lf 122607895019576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846332147) (lf 108858631045180) (lf 16846332147) (lf 16846332147)) (lf 119860190535770)) (node (node (lf 8043618171440365453450) (lf 109963243061300) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713499443340) (lf 990910678095855704) (lf 112713499443340) (lf 112713499443340)) (node (lf 140754468946164) (lf 120953527664732) (lf 140754468946164) (lf 140754468946164)) (lf 864776894657298456)) (node (node (lf 1035923583015338118) (lf 113263389507662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53332287348761) (lf 7231889378995314442276) (lf 53332287348761) (lf 53332287348761)) (lf 3490073) (lf 119852807913496)))) (node (node (node (node (lf 1335429) (lf 113260167282716) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 1135030264822464608) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 972867685371576356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375425)) (node (node (lf 13624500363) (lf 8855446047466539712540) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 1004421473555382284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 958569) (lf 97863783481394) (lf 958569) (lf 958569)) (lf 13086916632)) (node (node (lf 3557007385) (lf 119860592590926) (lf 3557007385) (lf 3557007385)) (node (lf 179226167271430) (lf 107758515519556) (lf 179226167271430) (lf 179226167271430)) (node (lf 2023639) (lf 7248609340) (lf 2023639) (lf 2023639)) (lf 7600761199080276983824)) (node (node (lf 1319063) (lf 864791189650931766) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 9002776794681489833992) (lf 1728595) (lf 1728595)) (lf 2023615) (lf 15033171992))) (node (node (node (lf 9463472261) (lf 8264952078723155656732) (lf 9463472261) (lf 9463472261)) (node (lf 32439284441139) (lf 1080987069562355808) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709890977997) (lf 945846087204864036) (lf 123709890977997) (lf 123709890977997)) (lf 3457359)) (node (node (lf 10537279629) (lf 123157382692916) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109995) (lf 972882533879054372) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943787) (lf 9002902921859335503928) (lf 16040943787) (lf 16040943787)) (lf 13087653934)) (node (node (lf 12282159239) (lf 131956428636256) (lf 12282159239) (lf 12282159239)) (node (lf 119310502109321) (lf 122608834904134) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153056760913395896) (lf 972885278631592004) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 6862999522521609830416)) (node (node (lf 4362346525) (lf 1135019268766662714) (lf 4362346525) (lf 4362346525)) (node (lf 7852433491) (lf 74774039298056) (lf 7852433491) (lf 7852433491)) (lf 2105569) (lf 109963645501464))) (node (node (node (lf 13355835527) (lf 8265006121918684200988) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 1008926169741606996) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 882796790993616934) (lf 794719) (lf 794719)) (lf 3408225)) (node (node (lf 13892722831) (lf 113262180548666) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311901) (lf 1099000915765919782) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943791) (lf 101162318364728) (lf 16040943791) (lf 16040943791)) (lf 14631329882)) (node (node (lf 3959644171) (lf 900822192135553076) (lf 3959644171) (lf 3959644171)) (node (lf 129206375243915) (lf 6980100176) (lf 129206375243915) (lf 129206375243915)) (node (lf 9298289549712696230074) (lf 1098999263142838352) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008885487811330064)) (node (node (lf 1368227) (lf 8265069192104676802624) (lf 1368227) (lf 1368227)) (node (lf 119311441649815) (lf 882782498147827724) (lf 119311441649815) (lf 119311441649815)) (lf 3244301) (lf 138551887888408))) (node (node (node (lf 79174032212100) (lf 1080976071224852508) (lf 79174032212100) (lf 79174032212100)) (node (lf 101167217918116) (lf 122604673957896) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709890961569) (lf 882798990822244394) (lf 123709890961569) (lf 123709890961569)) (lf 3219847)) (node (node (lf 9731956873) (lf 1671368) (lf 9731956873) (lf 9731956873)) (node (lf 17248559289) (lf 1004418177973239864) (lf 17248559289) (lf 17248559289)) (node (lf 16577880243) (lf 111057654333500) (lf 16577880243) (lf 16577880243)) (lf 117660831105108)) (node (node (lf 6241624093) (lf 927853685504589876) (lf 6241624093) (lf 6241624093)) (node (lf 44535523139655) (lf 118760074477656) (lf 44535523139655) (lf 44535523139655)) (lf 1056863) (lf 85767544340504)) (node (node (lf 163830319898634) (lf 123158994157664) (lf 163830319898634) (lf 163830319898634)) (node (lf 15101272279) (lf 6789203550022498926628) (lf 15101272279) (lf 15101272279)) (lf 3490079) (lf 981902372551442456)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 981897982155374670) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 1098968476816998436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506497)) (node (node (lf 9887580933094851559428) (lf 105564793733166) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772813337) (lf 860278799299035172) (lf 31339772813337) (lf 31339772813337)) (node (lf 892997) (lf 101160438956088) (lf 892997) (lf 892997)) (lf 10940022812)) (node (node (lf 5704687645) (lf 14362001492) (lf 5704687645) (lf 5704687645)) (node (lf 127008023060679) (lf 107759119622212) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781975) (lf 7969903274725300846660) (lf 16577781975) (lf 16577781975)) (lf 98965710602256)) (node (node (lf 1269911) (lf 8265105215404137693238) (lf 1269911) (lf 1269911)) (node (lf 133605361377491) (lf 828737105475076104) (lf 133605361377491) (lf 133605361377491)) (lf 2105473) (lf 864790088797028376))) (node (node (node (lf 13221601413) (lf 819740899725983772) (lf 13221601413) (lf 13221601413)) (node (lf 100617462112403) (lf 1008919572671791182) (lf 100617462112403) (lf 100617462112403)) (node (lf 139103053766813) (lf 90167201890340) (lf 139103053766813) (lf 139103053766813)) (lf 3342673)) (node (node (lf 13758472325) (lf 105565330604086) (lf 13758472325) (lf 13758472325)) (node (lf 1126004372998078634) (lf 105014367191076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126030764498567338) (lf 101162049732664) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 13087752250)) (node (node (lf 1677910025) (lf 8265006131814288850990) (lf 1677910025) (lf 1677910025)) (node (lf 118760746303624) (lf 122609103142986) (lf 118760746303624) (lf 118760746303624)) (node (lf 8389615707) (lf 107759388131396) (lf 8389615707) (lf 8389615707)) (lf 112163608985616)) (node (node (lf 6509830169) (lf 1135009369000935482) (lf 6509830169) (lf 6509830169)) (node (lf 7852466261) (lf 828739301277106188) (lf 7852466261) (lf 7852466261)) (lf 3162371) (lf 927847081589604376))) (node (node (node (lf 7305658333200028598407) (lf 927851484870721564) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852171315) (lf 1135030259721961556) (lf 7852171315) (lf 7852171315)) (node (lf 1843423) (lf 828755793951522858) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 13892706439) (lf 123157785346106) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 8855513644349823500462) (lf 107757508788284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16107724912)) (node (node (lf 10537361547) (lf 900825490670485556) (lf 10537361547) (lf 10537361547)) (node (lf 8634058123378647646346) (lf 134148203995216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727329366077) (lf 972892975481421906) (lf 68727329366077) (lf 68727329366077)) (lf 8265123208911926280208)) (node (node (lf 98967120789636) (lf 1008911876090396736) (lf 98967120789636) (lf 98967120789636)) (node (lf 9076798002144061571270) (lf 945832894541742092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297) (lf 119860458373144))) (node (node (node (lf 109960827576452) (lf 8265069172313467502620) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 1098953083654496264) (lf 1499191) (lf 1499191)) (node (lf 1153045214564909216) (lf 828760191998033970) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359103)) (node (node (lf 720655664502898824) (lf 14631370842) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1663171) (lf 122607895380024) (lf 1663171) (lf 1663171)) (node (lf 9224480056519836713138) (lf 7248412732) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008926174237950042)) (node (node (lf 121506840682637) (lf 1008918478797406260) (lf 121506840682637) (lf 121506840682637)) (node (lf 131405532717255) (lf 122610311299164) (lf 131405532717255) (lf 131405532717255)) (lf 115457138689183988937637950) (lf 1134992876326060056)) (node (node (lf 15772016811) (lf 963883583377424462) (lf 15772016811) (lf 15772016811)) (node (lf 51133398278219) (lf 828752495416639524) (lf 51133398278219) (lf 51133398278219)) (lf 3162411) (lf 1080983764853276696))))) (node (node (node (node (node (lf 90117) (lf 95667980976156) (lf 90117) (lf 90117)) (node (lf 1400997) (lf 123158724870228) (lf 1400997) (lf 1400997)) (node (lf 138003542139091) (lf 828752498369429540) (lf 138003542139091) (lf 138003542139091)) (lf 3309875)) (node (node (lf 9597722763) (lf 1008892084881096732) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 1004410478438940684) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 97863783120946) (lf 1990891) (lf 1990891)) (lf 13087408144)) (node (node (lf 12013723795) (lf 1671252) (lf 12013723795) (lf 12013723795)) (node (lf 918844288368394372) (lf 6375997500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443662517) (lf 990910671452045372) (lf 16443662517) (lf 16443662517)) (lf 79170474541072)) (node (node (lf 120956816408716) (lf 981883680853753908) (lf 120956816408716) (lf 120956816408716)) (node (lf 1071978770998018190) (lf 134148204068959) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105535) (lf 12885426200))) (node (node (node (lf 7158066364012550996100) (lf 6715425576528734748700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974447) (lf 123158993305684) (lf 1974447) (lf 1974447)) (node (lf 68725718605909) (lf 882795693897973796) (lf 68725718605909) (lf 68725718605909)) (lf 3227975)) (node (node (lf 9731940491) (lf 102266661453876) (lf 9731940491) (lf 9731940491)) (node (lf 12953526455) (lf 882810541331480612) (lf 12953526455) (lf 12953526455)) (node (lf 16040911047) (lf 882806687403638840) (lf 16040911047) (lf 16040911047)) (lf 107212853379100)) (node (node (lf 1677910035) (lf 119861129461846) (lf 1677910035) (lf 1677910035)) (node (lf 7896134315035445444742) (lf 1098986074036666436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577667257) (lf 1098986069003206724) (lf 16577667257) (lf 16577667257)) (lf 13691387920)) (node (node (lf 1564823) (lf 8265006138411358617658) (lf 1564823) (lf 1564823)) (node (lf 1089990970752647314) (lf 74774038937608) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8657969217) (lf 963869282075574296))) (node (node (node (lf 4764803079) (lf 8264979100320919928860) (lf 4764803079) (lf 4764803079)) (node (lf 133603213631667) (lf 8265123242996786741326) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520908) (lf 972867686713983012) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3424599)) (node (node (lf 1140973575) (lf 117659958689846) (lf 1140973575) (lf 1140973575)) (node (lf 35738222026781) (lf 860288695038050342) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584210991) (lf 945857084065988664) (lf 7584210991) (lf 7584210991)) (lf 1671331)) (node (node (lf 84628054252200188107210760) (lf 6863008549512073887796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 181424653688842) (lf 122609103372362) (lf 181424653688842) (lf 181424653688842)) (node (lf 16980599003) (lf 111057923014730) (lf 16980599003) (lf 16980599003)) (lf 1008918476381487120)) (node (node (lf 12953329821) (lf 109964048367680) (lf 12953329821) (lf 12953329821)) (node (lf 48934106587207) (lf 828739304498331660) (lf 48934106587207) (lf 48934106587207)) (lf 3293443) (lf 1135012667535654936))) (node (node (node (lf 9739988966106397196292) (lf 1080973872201596956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325524299813) (lf 8855446081551400173658) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555800657) (lf 8117396148228301717546) (lf 53332555800657) (lf 53332555800657)) (lf 3457393)) (node (node (lf 44531361898509) (lf 113262583201856) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564847) (lf 972882534818578482) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323209296) (lf 107759387836476) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 13691846819)) (node (node (lf 12550627467) (lf 8855301945472603127860) (lf 12550627467) (lf 12550627467)) (node (lf 121509793800333) (lf 115455969452114) (lf 121509793800333) (lf 121509793800333)) (node (lf 139105067245789) (lf 990910672525819992) (lf 139105067245789) (lf 139105067245789)) (lf 810733698323546136)) (node (node (lf 127005875298439) (lf 8855446067257749012544) (lf 127005875298439) (lf 127005875298439)) (node (lf 1777753) (lf 1098955282677858316) (lf 1777753) (lf 1777753)) (lf 3277077) (lf 1008919572671741976)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1008923977697722454) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 891802890870947876) (lf 138003407855819) (lf 138003407855819)) (lf 3391803)) (node (node (lf 13624270987) (lf 8265105201110486532124) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 122604942393356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1597603) (lf 972875381953134642) (lf 1597603) (lf 1597603)) (lf 1335320)) (node (node (lf 14161436819) (lf 16913105020) (lf 14161436819) (lf 14161436819)) (node (lf 179226167328839) (lf 122610042732604) (lf 179226167328839) (lf 179226167328839)) (node (lf 7986667575) (lf 120953259130940) (lf 7986667575) (lf 7986667575)) (lf 85771570872336)) (node (node (lf 188431) (lf 8265123228703135580212) (lf 188431) (lf 188431)) (node (lf 62128917192721) (lf 9002641686692668473352) (lf 62128917192721) (lf 62128917192721)) (lf 2056383) (lf 688152))) (node (node (node (lf 4630618117) (lf 7600869292068403839004) (lf 4630618117) (lf 4630618117)) (node (lf 1974417) (lf 1008923977966157910) (lf 1974417) (lf 1974417)) (node (lf 53332555767837) (lf 7969885242734605287460) (lf 53332555767837) (lf 53332555767837)) (lf 3195211)) (node (node (lf 86321394720901) (lf 113261777895476) (lf 86321394720901) (lf 86321394720901)) (node (lf 33539064487979) (lf 90166329475108) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 882806689282687032) (lf 15503777959) (lf 15503777959)) (lf 1008913529384468508)) (node (node (lf 5838921751) (lf 123159932829786) (lf 5838921751) (lf 5838921751)) (node (lf 119310502125765) (lf 122608834707526) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248755897) (lf 945863681135755332) (lf 17248755897) (lf 17248755897)) (lf 131951059927056)) (node (node (lf 8191210140627507527822) (lf 1080973874214862906) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241820755) (lf 74773770665992) (lf 6241820755) (lf 6241820755)) (lf 17249050849) (lf 100061195714584))) (node (node (node (lf 11208302727) (lf 918839887569354780) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 981902372551442516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1135028616763637916) (lf 1098968476817358884) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3490139)) (node (node (lf 9731956875) (lf 105565599039546) (lf 9731956875) (lf 9731956875)) (node (lf 68723570860061) (lf 105014501408806) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194319) (lf 972878681830260792) (lf 16175194319) (lf 16175194319)) (lf 1335380)) (node (node (lf 6107144219) (lf 7896026217641687826484) (lf 6107144219) (lf 6107144219)) (node (lf 113813212455051) (lf 122610042732624) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250203) (lf 118754504278096) (lf 16846250203) (lf 16846250203)) (lf 8043708236831480463376)) (node (node (lf 15101075617) (lf 112163071623232) (lf 15101075617) (lf 15101075617)) (node (lf 119311441748167) (lf 76972793757708) (lf 119311441748167) (lf 119311441748167)) (lf 3227913) (lf 119860189937688))) (node (node (node (lf 1188963496839159812) (lf 963882480913006620) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 134702591025331) (lf 1004410478170505224) (lf 134702591025331) (lf 134702591025331)) (node (lf 106390194929471084095471648) (lf 93463857561642) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3252619)) (node (node (lf 10035389081661512728584) (lf 123158187999296) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11806492703664705601568) (lf 1004410481391730744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443662547) (lf 1098987168514752572) (lf 16443662547) (lf 16443662547)) (lf 123158725419104)) (node (node (lf 1286173) (lf 981894682009878580) (lf 1286173) (lf 1286173)) (node (lf 120960038027404) (lf 1004423677678944344) (lf 120960038027404) (lf 120960038027404)) (node (lf 140754468946140) (lf 134148204101736) (lf 140754468946140) (lf 140754468946140)) (lf 109961631989784)) (node (node (lf 1035927981061849222) (lf 13691846740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287332377) (lf 765702101975515172) (lf 53332287332377) (lf 53332287332377)) (lf 3391773) (lf 123151745450008)))) (node (node (node (node (lf 1597573) (lf 10469670940) (lf 1597573) (lf 1597573)) (node (lf 11745452175) (lf 1135039060915486832) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 990882084149493796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408193)) (node (node (lf 7453250302387237781643) (lf 9298167905236374257692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 122604942589964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 860229) (lf 1098976173398753330) (lf 860229) (lf 860229)) (lf 117658683621400)) (node (node (lf 5704491033) (lf 123159127523406) (lf 5704491033) (lf 5704491033)) (node (lf 118211393167559) (lf 1004418178778546244) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023607) (lf 134148204068924) (lf 2023607) (lf 2023607)) (lf 702640712344371216)) (node (node (lf 1319055) (lf 963870381587464246) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 7231952413996934955016) (lf 50033618231379) (lf 50033618231379)) (lf 1958111) (lf 16107044888))) (node (node (node (lf 11074084997) (lf 8855247889082935050268) (lf 11074084997) (lf 11074084997)) (node (lf 1378131176279400466) (lf 1135030265090900064) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 123709890977949) (lf 972867685371740196) (lf 123709890977949) (lf 123709890977949)) (lf 3490127)) (node (node (lf 112710479126669) (lf 131953475846196) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001260109979) (lf 1004421475165995044) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250187) (lf 9002920936257845018680) (lf 16846250187) (lf 16846250187)) (lf 13087703092)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (node (lf 118760746303684) (lf 122608834936902) (lf 118760746303684) (lf 118760746303684)) (node (lf 135256306548920) (lf 972885278900027460) (lf 135256306548920) (lf 135256306548920)) (lf 9297969740255699828752)) (node (node (lf 6509830173) (lf 927843783457488954) (lf 6509830173) (lf 6509830173)) (node (lf 6241853525) (lf 6789140486433576091660) (lf 6241853525) (lf 6241853525)) (lf 2105537) (lf 102260219002904))) (node (node (node (lf 11208417415) (lf 8855301932278463594524) (lf 11208417415) (lf 11208417415)) (node (lf 3825639475) (lf 1080983764853276756) (lf 3825639475) (lf 3825639475)) (node (lf 778331) (lf 7748515307749944885286) (lf 778331) (lf 778331)) (lf 3440993)) (node (node (lf 11745222795) (lf 12482936890) (lf 11745222795) (lf 11745222795)) (node (lf 68723570810909) (lf 882810541734133802) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911055) (lf 1098979471933636664) (lf 16040911055) (lf 16040911055)) (lf 15033720928)) (node (node (lf 6107127819) (lf 8264979113515059462196) (lf 6107127819) (lf 6107127819)) (node (lf 129207314800843) (lf 14966128720) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072701) (lf 7248609360) (lf 2072701) (lf 2072701)) (lf 1080943082922999824)) (node (node (lf 1400995) (lf 9298086860234290741312) (lf 1400995) (lf 1400995)) (node (lf 135804116164807) (lf 990868890010124300) (lf 135804116164807) (lf 135804116164807)) (lf 3260685) (lf 113263388508184))) (node (node (node (lf 900799099506311300) (lf 1135019266753396764) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134152768102578) (lf 1004418174752014344) (lf 134152768102578) (lf 134152768102578)) (node (lf 1153045214564942040) (lf 7969876238833885413418) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391869)) (node (node (lf 9731940489) (lf 13826064462) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231119008) (lf 972882535221231672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846315731) (lf 118753162035260) (lf 16846315731) (lf 16846315731)) (lf 123156241842260)) (node (node (lf 51131384569869) (lf 112162266316852) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535523139599) (lf 122610042896472) (lf 44535523139599) (lf 44535523139599)) (lf 1007735) (lf 981870486713761816)) (node (node (lf 163831125205002) (lf 131955087179888) (lf 163831125205002) (lf 163831125205002)) (node (lf 14564384969) (lf 801730897652367396) (lf 14564384969) (lf 14564384969)) (lf 3522847) (lf 1008923970718318616)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 1008919579919646798) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 7305793448880598712356) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 1206973497100812292) (lf 13423198254) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737953558553) (lf 1004400584444756004) (lf 35737953558553) (lf 35737953558553)) (node (lf 892965) (lf 990893079265771576) (lf 892965) (lf 892965)) (lf 13087506460)) (node (node (lf 10182836931263069306884) (lf 14630469716) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 118210990497927) (lf 122608700686404) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781943) (lf 972885277557784644) (lf 16577781943) (lf 16577781943)) (lf 100065222246416)) (node (node (lf 1269903) (lf 900825491073138746) (lf 1269903) (lf 1269903)) (node (lf 133605092909203) (lf 9002839845076273135624) (lf 133605092909203) (lf 133605092909203)) (lf 8658067569) (lf 109963242799128))) (node (node (node (lf 13221798021) (lf 7084387479601361141788) (lf 13221798021) (lf 13221798021)) (node (lf 133602945179827) (lf 1080977167783460942) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103322218701) (lf 1098968476817162276) (lf 139103322218701) (lf 139103322218701)) (lf 3195219)) (node (node (lf 13758603405) (lf 13423263798) (lf 13758603405) (lf 13758603405)) (node (lf 1126004372998078618) (lf 122606553235492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389533805) (lf 101162318168120) (lf 8389533805) (lf 8389533805)) (lf 12886237248)) (node (node (lf 31337759301641) (lf 112163609231406) (lf 31337759301641) (lf 31337759301641)) (node (lf 118760746287240) (lf 1004418179181199434) (lf 118760746287240) (lf 118760746287240)) (node (lf 8389615675) (lf 1098986069003403332) (lf 8389615675) (lf 8389615675)) (lf 1008916277358231568)) (node (node (lf 4362346513) (lf 9298167921729048674362) (lf 4362346513) (lf 4362346513)) (node (lf 6241820741) (lf 7231952416195958210572) (lf 6241820741) (lf 6241820741)) (lf 3187075) (lf 105558753935384))) (node (node (node (lf 1122313) (lf 109961632448540) (lf 1122313) (lf 1122313)) (node (lf 4094107701) (lf 1135039055815114836) (lf 4094107701) (lf 4094107701)) (node (lf 1827035) (lf 7231952432688632627242) (lf 1827035) (lf 1827035)) (lf 3539297)) (node (node (lf 13892968591) (lf 131953878499386) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 1004410480989077554) (lf 516143) (lf 516143)) (node (lf 1974385) (lf 945863679390810172) (lf 1974385) (lf 1974385)) (lf 16912769148)) (node (node (lf 12550643867) (lf 918839889179967540) (lf 12550643867) (lf 12550643867)) (node (lf 8634058124478159274122) (lf 1004421478253002834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329235005) (lf 9002984000946279481426) (lf 68727329235005) (lf 68727329235005)) (lf 8855419019271705673744)) (node (node (lf 1368103) (lf 1080969471202066496) (lf 1368103) (lf 1368103)) (node (lf 8191327264458147414166) (lf 8117540246923703418892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490065) (lf 123158993305624))) (node (node (node (lf 2885787659) (lf 8855364982673246896156) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 1004392886252634124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 828760193340211250) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 1204243) (lf 15034024032) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 122607895412792) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 134148203872316) (lf 2007157) (lf 2007157)) (lf 9663873040)) (node (node (lf 87971467575436) (lf 1080976072835465268) (lf 87971467575436) (lf 87971467575436)) (node (lf 131405532684431) (lf 122610311331932) (lf 131405532684431) (lf 131405532684431)) (lf 2105595) (lf 11677319192)) (node (node (lf 12550758539) (lf 1008919579651211342) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961290) (lf 7305739405685070168100) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244331) (lf 1135026961187029016))))) (node (node (node (node (node (lf 90119) (lf 98966515908636) (lf 90119) (lf 90119)) (node (lf 1400973) (lf 131954818023508) (lf 1400973) (lf 1400973)) (node (lf 138003542139083) (lf 828752498637864996) (lf 138003542139083) (lf 138003542139083)) (lf 3424567)) (node (node (lf 10403029131) (lf 1080949679992766492) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 1004411577950584844) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 1098976173398392882) (lf 1925315) (lf 1925315)) (lf 927831143100301328)) (node (node (lf 14161207443) (lf 14362968150) (lf 14161207443) (lf 14161207443)) (node (lf 109964384813188) (lf 115455096930364) (lf 109964384813188) (lf 109964384813188)) (node (lf 16980549813) (lf 118754235842620) (lf 16980549813) (lf 16980549813)) (lf 963849490866044944)) (node (node (lf 120957017759884) (lf 1008905279020630068) (lf 120957017759884) (lf 120957017759884)) (node (lf 62128917192783) (lf 134155384815720) (lf 62128917192783) (lf 62128917192783)) (lf 2056439) (lf 1638424))) (node (node (node (lf 872488965) (lf 6862999529118679597084) (lf 872488965) (lf 872488965)) (node (lf 16174669969) (lf 131955086458964) (lf 16174669969) (lf 16174669969)) (node (lf 51133398294557) (lf 882795694166409252) (lf 51133398294557) (lf 51133398294557)) (lf 3260743)) (node (node (lf 10537246859) (lf 105565196386356) (lf 10537246859) (lf 10537246859)) (node (lf 12953526453) (lf 1004410480049553444) (lf 12953526453) (lf 12953526453)) (node (lf 16040911015) (lf 7748515317645549535288) (lf 16040911015) (lf 16040911015)) (lf 963877533110681628)) (node (node (lf 1677910023) (lf 123159664394326) (lf 1677910023) (lf 1677910023)) (node (lf 8486430125394151096454) (lf 1098986069003329604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248985305) (lf 7969939303522319876164) (lf 17248985305) (lf 17248985305)) (lf 113259361976336)) (node (node (lf 1826967) (lf 8855301948771138011194) (lf 1826967) (lf 1826967)) (node (lf 8929206034056095482002) (lf 1098953083654209544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8657838145) (lf 981883680853491736))) (node (node (node (lf 4765048839) (lf 8855274910680699322396) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 8855419053356566134862) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008927827197264028) (lf 9002983975657512042532) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3178841)) (node (node (lf 3154255887) (lf 123157516910646) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 105014501015590) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449731119) (lf 9002956965054864048184) (lf 7449731119) (lf 7449731119)) (lf 1671363)) (node (node (lf 1269787) (lf 7084369478396991160372) (lf 1269787) (lf 1269787)) (node (lf 181425458995210) (lf 1098989367538212938) (lf 181425458995210) (lf 181425458995210)) (node (lf 16980598971) (lf 990907372917112912) (lf 16980598971) (lf 16980598971)) (lf 1080976070419546128)) (node (node (lf 15100813469) (lf 1008916280579457088) (lf 15100813469) (lf 15100813469)) (node (lf 103366625961301253300994070) (lf 9002839847275296391180) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326211) (lf 13691846680))) (node (node (node (lf 1188959098322862084) (lf 1135017067730141212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852236853) (lf 9298167939321234718810) (lf 7852236853) (lf 7852236853)) (node (lf 106390194929471084095537232) (lf 828755796904312874) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3482023)) (node (node (lf 44531361882121) (lf 12885590080) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581121) (lf 122607492726834) (lf 1581121) (lf 1581121)) (node (lf 17181843694) (lf 1098986069003108412) (lf 17181843694) (lf 17181843694)) (lf 13423370324)) (node (node (lf 14698111115) (lf 112163609280564) (lf 14698111115) (lf 14698111115)) (node (lf 120960038027460) (lf 122609640243282) (lf 120960038027460) (lf 120960038027460)) (node (lf 141304224719069) (lf 118754504409176) (lf 141304224719069) (lf 141304224719069)) (lf 819740897712504856)) (node (node (lf 819750800901554310) (lf 9298167925027583557696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53332287348821) (lf 747687702123823140) (lf 53332287348821) (lf 53332287348821)) (lf 3326229) (lf 1080977167783411736)))) (node (node (node (node (lf 1138821) (lf 13423050780) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 1008926176720978010) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410684874907) (lf 909817289648865316) (lf 120410684874907) (lf 120410684874907)) (lf 3506491)) (node (node (lf 11476885643) (lf 8265123215508996046876) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 1004418175020449804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768120737954) (lf 9002956961756329164850) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 1597464)) (node (node (lf 945853788618670227) (lf 13825114190) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1468220762757849094) (lf 14966128700) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2023667) (lf 120953527566396) (lf 2023667) (lf 2023667)) (lf 6862891436130552741904)) (node (node (lf 86441664369572614215221262) (lf 9298140896832749518900) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1513271053890756686) (lf 738665109706276872) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023663) (lf 14362001432))) (node (node (node (lf 303109) (lf 810733700471226396) (lf 303109) (lf 303109)) (node (lf 131954281660560) (lf 1008926176989413466) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057693) (lf 909817290051633188) (lf 68725987057693) (lf 68725987057693)) (lf 3244363)) (node (node (lf 9731940485) (lf 12080283700) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550665754) (lf 122606553006116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365720617126) (lf 9002893914660080746552) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1135014318951071772)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (node (lf 110514274869385) (lf 1004418178912763974) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753999134936) (lf 9002956971651933814852) (lf 140753999134936) (lf 140753999134936)) (lf 138548129792016)) (node (node (lf 1318945) (lf 1135017069743407162) (lf 1318945) (lf 1318945)) (node (lf 64327135158341) (lf 74774039101448) (lf 64327135158341) (lf 64327135158341)) (lf 17249050817) (lf 1008906378532012056))) (node (node (node (lf 13355786375) (lf 7600923335263932383260) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 1008923970718318676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232406172) (lf 1098968476817391652) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3318163)) (node (node (lf 9731956871) (lf 13423296570) (lf 9731956871) (lf 9731956871)) (node (lf 35738221977629) (lf 122606687453222) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175194287) (lf 990893080071340088) (lf 16175194287) (lf 16175194287)) (lf 1597524)) (node (node (lf 3959644179) (lf 8043600170231632674868) (lf 3959644179) (lf 3959644179)) (node (lf 129207314784459) (lf 120952655151184) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250171) (lf 1098997064119550032) (lf 16846250171) (lf 16846250171)) (lf 8855364976076177129488)) (node (node (lf 1008911880453062800) (lf 1135019269169315904) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 135804250415315) (lf 76973062193164) (lf 135804250415315) (lf 135804250415315)) (lf 3260681) (lf 123158724870168))) (node (node (node (lf 110510650499207) (lf 981896879422521372) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702322573477) (lf 1004413776705437704) (lf 134702322573477) (lf 134702322573477)) (node (lf 106390194929471083827036192) (lf 93465468174378) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3449251)) (node (node (lf 10035389081661512712200) (lf 131954281152576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11806492703664705568800) (lf 1004413779926663224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443662515) (lf 111056043720764) (lf 16443662515) (lf 16443662515)) (lf 113263389466702)) (node (node (lf 4093878285) (lf 1008916279774150708) (lf 4093878285) (lf 4093878285)) (node (lf 120960037978252) (lf 118754235899992) (lf 120960037978252) (lf 120960037978252)) (lf 139105000128732) (lf 112160655245336)) (node (node (lf 8486322024707295297670) (lf 117661436018774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12691792317210438565912) (lf 7748398213060121411620) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3490077) (lf 131948912214040)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 113263388557390) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 90166933291044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440961)) (node (node (lf 1155085) (lf 9298239962830412316700) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 122604942622732) (lf 1515577) (lf 1515577)) (node (lf 860197) (lf 1098976173398786098) (lf 860197) (lf 860197)) (lf 117660831105048)) (node (node (lf 5704458245) (lf 131955220676686) (lf 5704458245) (lf 5704458245)) (node (lf 127007486189767) (lf 1004421477313478724) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577880279) (lf 134148204101692) (lf 16577880279) (lf 16577880279)) (lf 8264843985735028801552)) (node (node (lf 1564833) (lf 1008906378532257846) (lf 1564833) (lf 1564833)) (node (lf 12470404365078758055954) (lf 828737103596027912) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 1958079) (lf 16912449560))) (node (node (node (lf 13221568645) (lf 9297969746852769595420) (lf 13221568645) (lf 13221568645)) (node (lf 1378133375302656018) (lf 963883575726997582) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 139103053766861) (lf 990882084149657636) (lf 139103053766861) (lf 139103053766861)) (lf 3178833)) (node (node (lf 13758505101) (lf 138550545711156) (lf 13758505101) (lf 13758505101)) (node (lf 138001260044443) (lf 990896932388569124) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250155) (lf 972878680488017976) (lf 16846250155) (lf 16846250155)) (lf 13087719478)) (node (node (lf 14429905047) (lf 138554572243056) (lf 14429905047) (lf 14429905047)) (node (lf 972888033719779464) (lf 1098987168514957382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753998905528) (lf 9002983993249698086980) (lf 140753998905528) (lf 140753998905528)) (lf 7084387473004291375120)) (node (node (lf 2214797329) (lf 9298086856935755857978) (lf 2214797329) (lf 2214797329)) (node (lf 64327403610181) (lf 738667310071709708) (lf 64327403610181) (lf 64327403610181)) (lf 17248952545) (lf 1135009369000722456))) (node (node (node (lf 13355901063) (lf 9298023790048298139676) (lf 13355901063) (lf 13355901063)) (node (lf 4094074931) (lf 1135026961187029076) (lf 4094074931) (lf 4094074931)) (node (lf 778327) (lf 9002893904764476096550) (lf 778327) (lf 778327)) (lf 3473761)) (node (node (lf 13892706443) (lf 117660227125306) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 1004410480452206634) (lf 532543) (lf 532543)) (node (lf 16040911023) (lf 891820483057057852) (lf 16040911023) (lf 16040911023)) (lf 15033983072)) (node (node (lf 6107389979) (lf 8855274923874838855732) (lf 6107389979) (lf 6107389979)) (node (lf 8043708269824413548682) (lf 7248535632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727732084845) (lf 134148204101712) (lf 68727732084845) (lf 68727732084845)) (lf 1134986279256752144)) (node (node (lf 1466531) (lf 963875879145603136) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 76972793921548) (lf 118211661586583) (lf 118211661586583)) (lf 3293453) (lf 13690896408))) (node (node (node (lf 109960357789828) (lf 927827290783072284) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152566751396) (lf 122604674154504) (lf 134152566751396) (lf 134152566751396)) (node (lf 9445746397716005191840) (lf 1098971775352242218) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3416479)) (node (node (lf 10805715085) (lf 1638484) (lf 10805715085) (lf 10805715085)) (node (lf 1614019) (lf 1004421476508172344) (lf 1614019) (lf 1614019)) (node (lf 16846315699) (lf 120952453726268) (lf 16846315699) (lf 16846315699)) (lf 123158389325908)) (node (node (lf 85837127663781805736280076) (lf 963882482523619380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100949364644900102929465358) (lf 1098997069152944216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007727) (lf 1008892084880637976)) (node (node (lf 12550791339) (lf 138552156946556) (lf 12550791339) (lf 12550791339)) (node (lf 15101272265) (lf 7969795170742057713700) (lf 15101272265) (lf 15101272265)) (lf 3162407) (lf 1080981565829988376)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 1080977173957705806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 7453367401470543560740) (lf 53332555817045) (lf 53332555817045)) (lf 3547567)) (node (node (lf 1206980094371930122) (lf 13691633710) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953542169) (lf 860288694903832612) (lf 35737953542169) (lf 35737953542169)) (node (lf 958533) (lf 101162049568824) (lf 958533) (lf 958533)) (lf 878297595318222876)) (node (node (lf 10182981059645284696068) (lf 15033172052) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 127008023109831) (lf 107764958199876) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577650871) (lf 990899676335702084) (lf 16577650871) (lf 16577650871)) (lf 102264245534736)) (node (node (lf 1564827) (lf 918839889582620730) (lf 1564827) (lf 1564827)) (node (lf 1089990970954113218) (lf 882780298319200264) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8658067553) (lf 112162266054680))) (node (node (node (lf 882795696314450053) (lf 900822190524940316) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 102816485367955) (lf 1135020364117213262) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709890863261) (lf 7969939285930133831716) (lf 123709890863261) (lf 123709890863261)) (lf 3277139)) (node (node (lf 7526974222789667537028) (lf 13691699254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1126004372998013082) (lf 1099000915631702052) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 200119438671981) (lf 1098979471933440056) (lf 200119438671981) (lf 200119438671981)) (lf 13087801408)) (node (node (lf 3825410057) (lf 927851486078681134) (lf 3825410057) (lf 3825410057)) (node (lf 1663051) (lf 1004421477716131914) (lf 1663051) (lf 1663051)) (node (lf 8255135803) (lf 1098986069003436100) (lf 8255135803) (lf 8255135803)) (lf 927853683088670736)) (node (node (lf 6509830161) (lf 9298239979323086733370) (lf 6509830161) (lf 6509830161)) (node (lf 7852499029) (lf 828739302619283468) (lf 7852499029) (lf 7852499029)) (lf 3219847) (lf 963875879145439256))) (node (node (node (lf 13745036271623) (lf 963880281889751068) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825639461) (lf 8265123247394833252438) (lf 3825639461) (lf 3825639461)) (node (lf 1827031) (lf 7305739408983605051434) (lf 1827031) (lf 1827031)) (lf 3342701)) (node (node (lf 7600842263877932630150) (lf 138550948364346) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581247) (lf 1004411580500721714) (lf 1581247) (lf 1581247)) (node (lf 62129856946281) (lf 972885277557686332) (lf 62129856946281) (lf 62129856946281)) (lf 16913031292)) (node (node (lf 14698127515) (lf 7600923348458071916596) (lf 14698127515) (lf 14698127515)) (node (lf 121509793849541) (lf 1004423677276291154) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792364093) (lf 9003002015344788996178) (lf 68726792364093) (lf 68726792364093)) (lf 9298140877041540218896)) (node (node (lf 161631833481222) (lf 1135012667535818816) (lf 161631833481222) (lf 161631833481222)) (node (lf 9076798002144061571222) (lf 990868891083964428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178773) (lf 113255335444504))) (node (node (node (lf 5033271307) (lf 9298086840443081441308) (lf 5033271307) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 860278797688422412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990887) (lf 828760194950823986) (lf 1990887) (lf 1990887)) (lf 3539327)) (node (node (lf 417811) (lf 16107765872) (lf 417811) (lf 417811)) (node (lf 1613893) (lf 107764957872188) (lf 1613893) (lf 1613893)) (node (lf 8389566549) (lf 972892974139195452) (lf 8389566549) (lf 8389566549)) (lf 109960826650640)) (node (node (lf 990879889489084556) (lf 1135019268364009524) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1071978770998051014) (lf 1098999263142862940) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105591) (lf 12080021528)) (node (node (lf 15772115115) (lf 1135020369217814606) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357961242) (lf 7453313358275015016484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867) (lf 1080987063388209176))))) (node (node (node (node (node (lf 155659) (lf 100066027552796) (lf 155659) (lf 155659)) (node (lf 1351821) (lf 138551887888468) (lf 1351821) (lf 1351821)) (node (lf 121510733373595) (lf 9002839860469435924516) (lf 121510733373595) (lf 121510733373595)) (lf 3522871)) (node (node (lf 13624254603) (lf 1134992876326518812) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 1004413776973873164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 882803388868755506) (lf 1990851) (lf 1990851)) (lf 107212048072720)) (node (node (lf 12013756563) (lf 15034056800) (lf 12013756563) (lf 12013756563)) (node (lf 112163408068740) (lf 122609640030268) (lf 112163408068740) (lf 112163408068740)) (node (lf 138554908754100) (lf 118754504278076) (lf 138554908754100) (lf 138554908754100)) (lf 1008885487810838544)) (node (node (lf 270351) (lf 1080962874132299828) (lf 270351) (lf 270351)) (node (lf 53331750412305) (lf 134148204101727) (lf 53331750412305) (lf 53331750412305)) (lf 2056431) (lf 1671192))) (node (node (node (lf 73733) (lf 7084360458003596869660) (lf 73733) (lf 73733)) (node (lf 1581201) (lf 138552156323924) (lf 1581201) (lf 1581201)) (node (lf 68725718605853) (lf 9002893903664964468772) (lf 68725718605853) (lf 68725718605853)) (lf 3342663)) (node (node (lf 112710479093899) (lf 13423247412) (lf 112710479093899) (lf 112710479093899)) (node (lf 105565532897460) (lf 1004411579561197604) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781959) (lf 7969876246530466807864) (lf 16577781959) (lf 16577781959)) (lf 981891931620196380)) (node (node (lf 3691192343) (lf 131955757547606) (lf 3691192343) (lf 3691192343)) (node (lf 8486466154191170060422) (lf 1099000917779185732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248985273) (lf 8117513256112264724548) (lf 17248985273) (lf 17248985273)) (lf 9664364560)) (node (node (lf 1564815) (lf 927851486883987514) (lf 1564815) (lf 1564815)) (node (lf 51133264076883) (lf 972852292208951304) (lf 51133264076883) (lf 51133264076883)) (lf 2105597) (lf 1080962874132037656))) (node (node (node (lf 9597689991) (lf 9297996768450533867548) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 8855446074954330406990) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1135030266232520860) (lf 9003001990056021557284) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3359067)) (node (node (lf 5301739535) (lf 131953610063926) (lf 5301739535) (lf 5301739535)) (node (lf 33539064504349) (lf 1004410480183771174) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175194347) (lf 8117540271112959230008) (lf 16175194347) (lf 16175194347)) (lf 13825761358)) (node (node (lf 1946378259) (lf 918834391621746740) (lf 1946378259) (lf 1946378259)) (node (lf 120410416455883) (lf 122609640030288) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315739) (lf 1098993765584617552) (lf 16846315739) (lf 16846315739)) (lf 927820693713305616)) (node (node (lf 12953329809) (lf 1080973874617516096) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038939215151126) (lf 76971183144972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761) (lf 13422460952))) (node (node (node (lf 1188963496369373188) (lf 927853683893977116) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7852171301) (lf 1004392885984198664) (lf 7852171301) (lf 7852171301)) (node (lf 106389051217826615441096736) (lf 828755797172748330) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3506545)) (node (node (lf 10035389073414974177288) (lf 117660629778496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11806208975238779568160) (lf 122607492759602) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577896691) (lf 972886377069330492) (lf 16577896691) (lf 16577896691)) (lf 117661167542358)) (node (node (lf 14698373275) (lf 927851486481334324) (lf 14698373275) (lf 14698373275)) (node (lf 990904631520952460) (lf 1099000918718709842) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153060609606975708) (lf 1098997064119713880) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 837755296490422296)) (node (node (lf 1035927981531652258) (lf 9298239982621621616704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48934106603545) (lf 765702100633337892) (lf 48934106603545) (lf 48934106603545)) (lf 3424537) (lf 1135020364117164056)))) (node (node (node (node (lf 1204357) (lf 13691486236) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1080987069293920352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407855771) (lf 90165322678308) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 13624369291) (lf 9298140883638609985564) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 972882532268441612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 893033) (lf 9002983983354093436978) (lf 893033) (lf 893033)) (lf 13423370264)) (node (node (lf 5704458259) (lf 117661569302606) (lf 5704458259) (lf 5704458259)) (node (lf 179225630400518) (lf 134155384815676) (lf 179225630400518) (lf 179225630400518)) (node (lf 2023655) (lf 1098999263142838332) (lf 2023655) (lf 2023655)) (lf 7084252365015470014480)) (node (node (lf 1319067) (lf 9298167918430513791028) (lf 1319067) (lf 1319067)) (node (lf 1513271052884099088) (lf 738665111048454152) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2023647) (lf 14630469656))) (node (node (node (lf 565253) (lf 8043591149838238384156) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 1135026966556016730) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 7969903257133114802212) (lf 68725718556701) (lf 68725718556701)) (lf 3359055)) (node (node (lf 112709673787525) (lf 117659824472116) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816351084699) (lf 1004418176631062564) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943819) (lf 891813888537444408) (lf 16040943819) (lf 16040943819)) (lf 11678277678)) (node (node (lf 14429642899) (lf 138553095848026) (lf 14429642899) (lf 14429642899)) (node (lf 119310502125705) (lf 108858631249990) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753999134904) (lf 8117540277710028996676) (lf 140753999134904) (lf 140753999134904)) (lf 6641611572038928285712)) (node (node (lf 2214830105) (lf 1008918479200059450) (lf 2214830105) (lf 2214830105)) (node (lf 5704933445) (lf 1098953083654373384) (lf 5704933445) (lf 5704933445)) (lf 2105585) (lf 864793387331960856))) (node (node (node (lf 11208351879) (lf 864776895999770652) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1080981565829988436) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 828753598149492774) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 11745239183) (lf 13691732026) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311925) (lf 1098983323579875366) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943823) (lf 990893080339775544) (lf 16040943823) (lf 16040943823)) (lf 14362894422)) (node (node (lf 6107127827) (lf 9297978767246163886132) (lf 6107127827) (lf 6107127827)) (node (lf 120410282221707) (lf 122610311200848) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846119099) (lf 120953259130960) (lf 16846119099) (lf 16846119099)) (lf 981863889644453904)) (node (node (lf 1351843) (lf 927847081992372288) (lf 1351843) (lf 1351843)) (node (lf 119311441748119) (lf 1098955282677465100) (lf 119311441748119) (lf 119311441748119)) (lf 3178765) (lf 131954818023448))) (node (node (node (lf 110510650499205) (lf 1008918477186793500) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 74773166686216) (lf 134702591025317) (lf 134702591025317)) (node (lf 141302345474265) (lf 1098971775351881770) (lf 141302345474265) (lf 141302345474265)) (lf 3187075)) (node (node (lf 9731956877) (lf 138551351017536) (lf 9731956877) (lf 9731956877)) (node (lf 12953526433) (lf 122607895183416) (lf 12953526433) (lf 12953526433)) (node (lf 16577880275) (lf 972888576092618812) (lf 16577880275) (lf 16577880275)) (lf 123158993854560)) (node (node (lf 6241361933) (lf 1135017069340753972) (lf 6241361933) (lf 6241361933)) (node (lf 1695823) (lf 122610042863704) (lf 1695823) (lf 1695823)) (lf 140754468896988) (lf 927827290380009496)) (node (node (lf 1400875) (lf 119860459274330) (lf 1400875) (lf 1400875)) (node (lf 123709622509769) (lf 9002776810074652622884) (lf 123709622509769) (lf 123709622509769)) (lf 3359007) (lf 138546787287064)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (node (lf 11745419407) (lf 963883583645859918) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 90167201726500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473729)) (node (node (lf 9887580933094851559428) (lf 98967723868206) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558581) (lf 1098955282677751820) (lf 35737953558581) (lf 35737953558581)) (node (lf 958573) (lf 882806686598266936) (lf 958573) (lf 958573)) (lf 123158389325848)) (node (node (lf 5704687641) (lf 138552290541646) (lf 5704687641) (lf 5704687641)) (node (lf 113812943986823) (lf 107764958167108) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577880247) (lf 7969885260326791331908) (lf 16577880247) (lf 16577880247)) (lf 8855139796094808195088)) (node (node (lf 1826977) (lf 1135007169977679926) (lf 1826977) (lf 1826977)) (node (lf 1522263958689046546) (lf 828737105206640648) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9445859000902036996286) (lf 864786790262095896))) (node (node (node (lf 11074117765) (lf 7084369465202851627036) (lf 11074117765) (lf 11074117765)) (node (lf 102816619602099) (lf 981897974504915022) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733389981) (lf 90166933454884) (lf 121510733389981) (lf 121510733389981)) (lf 3211601)) (node (node (lf 10537246853) (lf 102266795671606) (lf 10537246853) (lf 10537246853)) (node (lf 855786745484361882) (lf 105014367158308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772246187) (lf 990893079265935416) (lf 15772246187) (lf 15772246187)) (lf 12483584058)) (node (node (lf 963870385950048390) (lf 864786791604420654) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 110514207752328) (lf 111057050402890) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753864687800) (lf 9003002007648207601732) (lf 140753864687800) (lf 140753864687800)) (lf 9298023783451228373008)) (node (node (lf 4362346521) (lf 1008908577555513402) (lf 4362346521) (lf 4362346521)) (node (lf 5973385285) (lf 7969732107153134878732) (lf 5973385285) (lf 5973385285)) (lf 17248821441) (lf 109964048203800))) (node (node (node (lf 13356032135) (lf 112163609083932) (lf 13356032135) (lf 13356032135)) (node (lf 3557187621) (lf 1080987063388209236) (lf 3557187621) (lf 3557187621)) (node (lf 778319) (lf 9002956955159259398182) (lf 778319) (lf 778319)) (lf 3490145)) (node (node (lf 11745222791) (lf 119859250413626) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 122607492366386) (lf 516155) (lf 516155)) (node (lf 16040714415) (lf 909834881834975292) (lf 16040714415) (lf 16040714415)) (lf 16107462768)) (node (node (lf 10537361555) (lf 9297996781644673400884) (lf 10537361555) (lf 10537361555)) (node (lf 8634004080183119200394) (lf 14966161488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329366109) (lf 8117540285406610391122) (lf 68727329366109) (lf 68727329366109)) (lf 8855401004873196158992)) (node (node (lf 12148056197) (lf 981890277923520576) (lf 12148056197) (lf 12148056197)) (node (lf 135804116164759) (lf 76973062357004) (lf 135804116164759) (lf 135804116164759)) (lf 3326221) (lf 117661435084824))) (node (node (node (lf 109960827576454) (lf 8043708243428550230044) (lf 109960827576454) (lf 109960827576454)) (node (lf 134152768102564) (lf 122604674187272) (lf 134152768102564) (lf 134152768102564)) (node (lf 1153045214564941984) (lf 1098971775352274986) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3539325)) (node (node (lf 10805715081) (lf 14362935382) (lf 10805715081) (lf 10805715081)) (node (lf 1630403) (lf 105015709335608) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 6979977276) (lf 16309182643) (lf 16309182643)) (lf 1008923977362178134)) (node (node (lf 121506572230797) (lf 981896881033134132) (lf 121506572230797) (lf 121506572230797)) (node (lf 100949364644900102929432590) (lf 120953259155548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974959) (lf 1080949679992307736)) (node (node (lf 11745452171) (lf 113263120121934) (lf 11745452171) (lf 11745452171)) (node (lf 123159866687688) (lf 9002812838871671652388) (lf 123159866687688) (lf 123159866687688)) (lf 3309863) (lf 1008926169741606936)))) (node (node (node (node (lf 1335443) (lf 6641611578635998052380) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 117661435084884) (lf 1581231) (lf 1581231)) (node (lf 68725987057755) (lf 882795692287361060) (lf 68725987057755) (lf 68725987057755)) (lf 3162439)) (node (node (lf 1206980094170578948) (lf 11677630510) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106115288719541) (lf 1004403882979688484) (lf 106115288719541) (lf 106115288719541)) (node (lf 958501) (lf 101162318004280) (lf 958501) (lf 958501)) (lf 878301993364799516)) (node (node (lf 10182981059645553131524) (lf 16107044948) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 127008023044231) (lf 107759388057668) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577896665) (lf 107759119499332) (lf 16577896665) (lf 16577896665)) (lf 105562780467216)) (node (node (lf 1826971) (lf 7600923351756606799930) (lf 1826971) (lf 1826971)) (node (lf 981902380672499858) (lf 74772159889416) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658067521) (lf 927840484519739416))) (node (node (node (lf 1105927) (lf 918836589034422300) (lf 1105927) (lf 1105927)) (node (lf 133603213615283) (lf 8265105228598277226574) (lf 133603213615283) (lf 133603213615283)) (node (lf 139103322218653) (lf 9002956954059747770404) (lf 139103322218653) (lf 139103322218653)) (lf 3293523)) (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 860280998456541222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1957999) (lf 7969939296925250109496) (lf 1957999) (lf 1957999)) (lf 1638563)) (node (node (lf 5972893705) (lf 1008916279371497518) (lf 5972893705) (lf 5972893705)) (node (lf 181425459019851) (lf 1004423676739420234) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980599027) (lf 108858899759174) (lf 16980599027) (lf 16980599027)) (lf 112159850397712)) (node (node (lf 6510092321) (lf 112163609378880) (lf 6510092321) (lf 6510092321)) (node (lf 7852433477) (lf 8117396131735627300876) (lf 7852433477) (lf 7852433477)) (lf 3227907) (lf 1008911876090232856))) (node (node (node (lf 13745036271621) (lf 981894680399265820) (lf 13745036271621) (lf 13745036271621)) (node (lf 7852204085) (lf 8855446079352376918102) (lf 7852204085) (lf 7852204085)) (node (lf 1827023) (lf 7453313361573549899818) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 1187857) (lf 13423345728) (lf 1187857) (lf 1187857)) (node (lf 1564859) (lf 1004413779524010034) (lf 1564859) (lf 1564859)) (node (lf 62129722695761) (lf 990899676335603772) (lf 62129722695761) (lf 62129722695761)) (lf 878301994572759086)) (node (node (lf 12550627475) (lf 864790090139303988) (lf 12550627475) (lf 12550627475)) (node (lf 112713566560397) (lf 115455701016658) (lf 112713566560397) (lf 112713566560397)) (node (lf 114852675792889672658288700) (lf 1098993765584797778) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9298167898639304491024)) (node (node (lf 100617059360903) (lf 8265105220901695832128) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061472918) (lf 76973062553612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195157) (lf 963883575726948376))) (node (node (node (lf 2885902347) (lf 963856087936303132) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855638) (lf 1004403881369075724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 828760195219259442) (lf 1892547) (lf 1892547)) (lf 878287698908119056)) (node (node (lf 679955) (lf 16913072252) (lf 679955) (lf 679955)) (node (lf 112713432342661) (lf 107758515421244) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727329169461) (lf 990907372917112892) (lf 68727329169461) (lf 68727329169461)) (lf 112159849906192)) (node (node (lf 120957017759898) (lf 927840484922605620) (lf 120957017759898) (lf 120957017759898)) (node (lf 999912930287337614) (lf 12818677864) (lf 999912930287337614) (lf 999912930287337614)) (lf 2105583) (lf 12214255640)) (node (node (lf 15771984011) (lf 117661166649428) (lf 15771984011) (lf 15771984011)) (node (lf 104576584825608357357895706) (lf 828752496758816804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359023) (lf 1135030259721961496))))))
set_option maxRecDepth 524288 in
private def p21682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187616a8d6c85cf0b5417343ff88a60ffa1bac45706e90fee22983fa8bdf18742f7461b8c3a186a303c61d0c0d063632c818c8bdb19642f646338cb218ca307c6590c95176e32c85da8bd319642f440098c1e00222ebc60f0bad170e32685c28bab19342ea463f8c9a18fa331c6650cc518c633286308c8719b432146498cea19ca323c6750c91182e33a860a8be319ec2f845c58cf6171231bc67b0c8d18be33d862e8c1319ec304462d8cd618b22e8c66b0ba117ce33886368b7319bc2dc45798cfa15e22f8c6790af106362f8818c8bdf17cc0c645c58bde0632004c5c50011170e2e180088b7f16fc00445b98b720022156c2d705590ff622983fc878f11541e343c588aa0f121e4c45507910dde22b837688d31144234446588a21192233c45108cd38760df8e1c860b0bd4182407988b601e223cc45908f10bce16e82f29b2f0bd46cb4dfb85ea37ea700c1d31c0137ce16f8df29b9306f46e44e218b4a368a6dec2f91b7936a617c8da89b430b5c6d04d99807236626bec4391af90876171821c83b3073c0ec4d6f85f235ba208c45b08210c0617a830086b70be41ad435585f20d521bfc45f06fd0df622f837c8707117c1c1428d85c20a32148c2e105210a4e1708292873b0bec1ce42bf85be0afa15cc2df05710ade16f82b683d707440f541e783a2079a0f6c1d103d9084e0e98212848b0754122424983aa09221d2c2fb07490e7e17d839e83cb07440f2432785ee0c9a1f0c45d07c10f7e22e83de87bb11741ee428b85c20a2a147c2e1051d09360ea824c848f0754123424b83aa092a100c1d304010ca617b8328864b0bdc192432185ee0c82191c2f706450d5e17c835686b30be41ac43a385f60e8a1ecc45d07b10f6e22e83da88eb116423a441988b6106220ac45b0829104e22d8412882f116c20b447388b211ca23bc45908ed37fe17b8e209be30bec6f8448b891637fa6edc1cf1bb5365622e8d94830b07540c24d9b85c2366a713c6530bcf19b42f341e9895607a2302c66d0c0938960fa82b698ab056c0bd4c5398a63152711c4a90a5d388602b84ab0651035e0ea85450a7e0932069c0d701a6008a70fc47f003636c270ec4510b4a11a26bac1631ae9386e70684e49c2f0ee470b4e198586384a70bc3b1077e349270ac8df0f0a0a6c45d43a185f60e82629c3b1077e314a709c42b1c05349e1d88d269a530efc1d88d289c23059406581aa9c0706fc7014e0f82aa14f41c983fc88db11442364305806a0c12706c4c9098e1232705c0b10305382669a83a91a59357669b83af1ab90e8627b83a09c0f0564052817a9c0b16a42b44c5788ba146418c83de98ab315c1d78c5496cf2d9c1d78b269a0334041d78ce48743042c1d04e0388a216942348da505d5380617c84b7091937fe23f801b03d5365e01c8d9685770b7c15d4dfd8066012c038430786ba0c1a6fdc03b060d37e6009801b00e137de00b80709beb0ea41d78ab306622a926f8c45b08ba0e7267fc4a9094a165a66fccdf07760ebc67f4cdf9be2337a6f9c5450575337e66f8cff06620ea46814df187660eac0b88cdb066233f2179c5ad05e5198617d83a08bff19842ff4def818a083a15ec2df057937b616f8545057937ae0ad81809bd3378c6f344d589aa13442464de780f607ca23cc5b508f1379603d8d9d03e6378e2fc85ce9bc316142bd85349bbf0b7c27484ed0571377604081f29bb700ec0ec45e58c1e17926ecc5870af613926ebc47b08fa15426bdc4ab1af537562c585870b0a078414981a104390e0622c80d10701374e16e85b703960bca6e8c5b708ed373e2d6856a9b9b0e2c2d084c30caa199433184e1091e138a6e5c4c305b6031410642e98b3e0ba26e4c4510b420e2c2354d9d80f636726e3cdb30b4e165a6e2c2f708be11741944dc38b6e11640e584789b83034407c4d239a46348424e8d549a47125c24c8d2284ff0b6413f4dbf87ca0fa43ea4da385aa368a0f4c1d100ae08640f44dbd810e0d526ddc45d1b02008c0ab81aa8e7b0e2c1c2873c9b7318446dbc67b0bfd36d60ca81a701f117ae32886750bd536ce2a0853f091936c60e881e89af707446bd4daf85ba0bca6d6c543087215aa6d5c14b07fd15be22f80db0add36a604383589b4f11440df8da308d6369630c86578cb2195a6d1c1bf05d9368629e81550559061627b810b0491060e0c1818f03090c4602283109b3f0234240847f08f608040af80228b9319c42e445378a8a165a299c5370afa14ca6cec02501ca026a6cdc51d026a0a3a6ccc4871b2f0d8c1834d958a3a04d41ee465f8366063423485ef0cf6193a2f1c65f0bc518a6314866f0b9d364e0b780a080f3150c20a407780f2002c03b4d9188b211e26c7c2f9096e02441ab456f89ae0e02181c2f5060515b62b6857b0add363600183429b17117c1c046618cf6198230fc66f0c5116ee2dd861e9b130bd418345f98cde17e231ec5bd0c5517062e0863c8c43000418745bd8b7a18826c3c2f5060936162cd84e28c03081c5e545f58cde17d22fdc6010cd617ea6c1c6550bb319942ec4d81825e04cc0114d7f826204b40114d7d8a86057420a4d7b80ae07aa175c2d505d5084e0448213040135e60c88199030135de0c9819b030135d62c1857b03f60af26b9cc9d09be327a6b8c9f107161ce26b7c03906be0c1a6b6c1bf05d1) (ReplayFast.packedGroup 6 0x3c764438881883e220278dc54f02ce0af2763c2d105961eba2b0c59f0a72158272ac0571ca9218e43188588ee71dcc76387749e3316bc29a45378b5214da729c18f1ca518fe2d88e308ba708d42fd8de6823f047c2f185d28c0718fc3014f178b5e14b478ac58d09c93c4e1fa84789e2314441ec4097896e0d62030c5af09c900160308005012d3c3e03e809a9e1b110c0ae844c9e17057420c434380fa0d0a764c51d1d913c260fd8163056d3c1e72c85c50c2117b60d885ec9e0b0b2c4d04f0385be0b84276826d048d3636020813d00c118f617182dd045918960218d8c84a3189412885950b06139417182dd0c7936361b8830e823b050408e463d816a08b2310c3711b1a18f43104f018c7a0d0a128c2511dca16542c18db585c60b746da894f89ca08b22fec94f0bab17f42ea8ac29dff13ac3304efd85562b4a774c483040118963128b179dd22c5c24c8b7e9dd3123c2498b1c95473ba424a849315453ba658b84a1156d228677488a09df7173c04b4ef985be0b8417181e5002e093423e81e69def01ec04d4ef585be0b8c778c4b701220802312cef104a117062e086249de7115c064818c9de30b841718d8900160792777c32d06093bae00a80bc9dcf013403a4acf87962b2e0268326959301f404f4a9985860b444dc425184a22a6424a8ac8958b0d8405e4ac18b0616442974abf821613dc1264a7d80723622128c20714fa06540ce8203158a05ec55f816d1dce2b1456582510b160b7c2c182dd10760aac560826d159e15a42ac88549dcf2b14128858b05be160c40482ab058a2b0440e826d0ad1255e1618956958701ec04f494f8556379a4a3c17b02da25164138825058a20d21cbc101072d250e198830484a30b84561825115823b9c45042519dd62a6417082dd04a22b0c56282e105ba251416f89430b16160c16282c3129e208c2b58441128d3bae56182df05c23bbc5608eeb1286080c56282ab157d3bbe16f82e1048a3bb600781d895870b8416e82a71dd60b745618ee98efa0a6c452425184a23ba2775cee715820b8416e82531dd30a9c5614ee785be0b84123824509da003c0ec8acf04ce2a62772c2e105c63b8e02581e49dc3130c2704e0f8326066c707439b87360f82278c4f509e13b7e0cc84189d07032474140838116020c1b44375837a031c1ba846c9dbb07040c04edb82ce153c20a4ed9819603340114ed58b623b5274fc5ab1d3d38be71782ec855b052429d82ac9daf10ec76b464d8396193276bc5ab0ad53b560e284749da707246c84e99837a0e1c74c4175885a05d2768c42d12413b3e6bf802304720a3a766c23d05753b2e213842514b1218e1c288629d9304d41f04e278372389a763c41f0ef104260dc8142820b042408281aa9d8b056c15e4ec388520fac7014ec189ae036c1c14e4b82b20354725460b8c16184a75fcdb9041938ee0df8e3a9cc314f47304ebd82b637ca75dc1f5057936ae22883e9025236ac2364eb99d72058412241dd8082077275cc185048e13d420a463189820dd61ba86310ca9383e05d817a84ff04ac13f4607826a0f7a2bcce0f0abd09fe22a82d70a1608c413f86070af13ade17d82f908253ad61a3857b0afe105c759c19b1b153ac60a583fc9d5f066c20b4ead83e601042e185fc9d570fac70e4e77838a39da6f5c0bb1bd515362a681fd05793aa668483bf19b93a9e6d380709d4b00d41814e4d8a863932751c15d08660602750c16705750f16094839307893a560fd8e949d3f10ec23b46518c8e194274ec1c5087a39da74dce2f1c410fee1c983fa8bdb0bac0ba85ed0c313a6606380e8887f16ac21f4e97867a15ba74ac2410045055e0ab815900453a4e09381429d2305740c04e8f82b637b2746c57d0b0a15aa32ec5d70cb93a2e05d81829d1316ac743c5450ad53a1628a85969d0713141ba44f189e2165a740c4c5041939fe30c865708d939f625a82009cb30b4472c4e7b885a16742354e6985a239a273cc1ef1b9539de2da84769ceb167c2b0c2eb0ac219243094e7382ba393271bc1bf1c6d389e2368e27028539c619e83749cdf16ac21d8e309cdb360c2364e6b9afe0a42734c1b1085a398a733c54f0831028e05680a30045399622684168793142c09583c89cc70e2c71b4e35898238d2730c15507fd397e0258db09cbb13342724e5b8252050a72cc59f05d5395e0ae84169cab12ac1934e53833603e2728c14b084e393e29c83fe9c9b0d1c20b4e4b8696024a724c3470add391e0e2843d08ed3916189837e9c870c4c1c1858d07bd39060d88e3f8b460baa71ec43308ed38be2ed8618887f10fc7174e3b8b4a0baa71cc03303b138de2d282eb1b4a11aa71ac0c706e938ce33184e28cd3186c3344e31839211da717c1c508ed17a62f486189c5b052c29c8e2b87260ff2714c46b0ccf195c3334e25844e01da708c53907f9383e32486509c13360c0754def838a36426e8c36d06d20d1c2234dab8b8a193a6d3c047009206aa6c9c4cb070535b626584e48cfb0c4c1ef467b818e03aa33cc59d085a11a233ac10b09ee092a32fc4510cbd19ce70b8e088ce300a46c9466f85aa369a336c2df1c4919ae22d8e108ccb114c707430785f20c1a32cc2db1bdd193622c8dd085d30b54174464b88a636aa176c2d505d9083616d820c88d71144235420f85b6083a13ec2d904f9)) (q (ReplayFast.packedGroup 6 0x3c8422c8197033e2a340b7848b02fa1d245a3475b8e263c843fd8a931b2e2cb42c9858108ba117c272875b169e2d7459f8b7b1483137c1b883c314811d6e2c9858109ca116422f8a47161a298c59d875b168d298e22e83c3074e0fe452784df1671291e52285930b02139422c845b16ca2d1c26f846314c5291622e845b07860e9c52547fb8e26365c5968f2107222a4c22d845f167a2dac5ad83f916c22dcc5a584df06e22912389c4930e251d4e13582488e271c4c7908b128e272a4c1c88b150786122c22e89ff15260c24199439189260e44389849515491c4e247875312860e447908b5709162a4c0d48197033e1fec07c8a6d06e2291c3e7817d152a1c4c5bd4a47948e2a1a536c45f0e8e039424a8a7a8ff7116c22f8d97165a2dec5a18b0d0ff51d4e4a18a93091629c453b8b6109be29c40d48459032e117c51d8a5706e20e1c5368753165a03e21c8c48b0722250c5b78b610f162d04538845908be2d9e486891d070a247a5a0c1a9032e04f4577820714fe03e4523c0e50e4d0e462498f21148e2a4c58980ff07212b4678e8882959b13b4572824a95372b3454d826115ad2b3612b825515412b1e0188b4094eb28ec52b83870ea5291e2478acc8e2705bc389475b88c6137c1b88a468e93118c441448b892a1d24245875b14ea2a941df8abc94eb117422d8a75158e0efc5b38b7915a12b1e22e845b158e2c4c5bcc39f1be2003c00b847d16f207623adc48b0e923c842498b1289171d2454983af076203fc1d48aa5158e2c9c58a839187220c2422c845d066e0fda1c8c1cf072206940cf858f0066012c5c08b531c722c041478adb021a093c24581e5004607dc1038ad50eb62a0a3a4c74912860c146fa84951b8937d63a489431bea16042c78b6f0a6937d63a4858112863c8a6e2cdf515662abc1dc8f21157936f62478a768e931d245494da382f6111a5c4c569088d1d36072837109be1d323a4c48f09222e240d481971e42368c5bd8d970f9e2a5453b8b6516862d5c07c87489b473c841d58b649527123c5494d9984de0762549c45d08be2a4a460c32b11812e163c8878d07ca1e2a08ec0ff075204725c0c26f1c712d060258b4096f30a840f54b6f84de376a5b0c5930b0213925a9c26d1c712d060798070966300e46c34b2d88b6117c1af8dbc96370cac6c34b0d96860fe45b2475789be03943ab4af9884e10b4528475788ba116c3ab430f86e20c3a3adc2ab0ba51d5e3a9875b07261d5a572c20305792a4e5998dff159929d62c0858f0a5d29ce148824894b706fc2d282ed1b4a3872460c45908ba0fda3a4c37101ca1d223ffca730fee2cb23fdc371146d1fe61c380c7037a39b40754557812a0daa07dc0fb11822de207dc7fb1636365c54987ff16de2c342ab8f2116c203ec22c845d032e067c0bd816d07521fe251ec3eb146923062ab87fb16363c845b080fb08b211741d587ff16de04fc53a87f716620f0c5a9846314991ffe3fd8b1b0aae03ec4a18a750a5204f457c47fb89322e023fcc87f07d2220a2dfc8e505362302187c045061d155e3fd8b1b0ffe1fe45bc85bf170a164c2c4858108b2117c5a98b810ace13942ab8a59147a0e1452d47ff8ff62c6c2c0858f0ffe14b4400c45908ba0cc41fb47ff8ffe29d454987fb163616fc0d4819716a603e407285930b0211643a8838509ca1d4a3ffca7515261fec58d85bf0352065c22f8b5301f203943a345bf970a03ec22c845d08b604541d883b9077a043c5b08b6f16f237c41cf83f71b32003c1958331060e2a4c5a98b3114ea2d04021807d06e216fc3a5c62d06851d2622e845b08be1d241c9874a8ff712745c247f98b12160422c845b06c615a422147f788ba117c026832d06450e9624183a48fdf116422d888714aa108452c47e9812212dc1ad47d989da092a3e7c35d0ff51c4e072871281f7368c07d8b610f9e164c2c0845908b62d4c27287ff07261fe43fb47cf88b6117c3f083930fb9177607283710e0103ee3ec87ef01f62a4c1b18f311e5e2c6a07dc45b1be2120c22f845d073e00741ad8b4108fa005c6e28b3109d62e141d08ae504b203ec22c87ef0f9e154c223816b0fd22dbc014807d023617742dc8043093a29d44a18b1a8fd320047968da30fd20e4c798c5930b022d4c27287fe8fd3116422d87f707ca1fa2400c3e31e491fe61c287f88f9f1f3c3ecc7ef1b4616242c0845908b6110c3ec87d507262d846f884eb0ad11fee22d845f06aa00346c447cf8fde164c2c0845f0ff611045a984e50ffe3cbc58d836306ba2a4c5a087cf0ede05b458647cf835211640cb837116621f3c3fe83890e0e1f3419680f88f9f368c1f2838516de0cac3e747ff88b2117c3f587dd070a1fb23fdcb5308b21ffc22f87e70b2616041c284e510011fbe3f78b7908b61fec5bc845908b63cc43fb47fb883e3cca3f7cb7908b2116c79a87fb0fde1ffa79ac5890b0215aa3b9c7731e6a1fdc21687fa9e6b108421387fe9e6710a43f44f3188461faa3f7c41d0fdd3afe27685069d0303247404da38b2616042728b5308b2117422f87df0fe60e143fa44c58b4a368c06484c51d7d3cbe1df83af170a3cb67908b609e5717442e54f298b4613040dd83891c660bb2333c5a10716372433384e29e4f17442df4e339c66185a792c5811e47163c2964f2189d637c278fc04d0645) (q (ReplayFast.packedGroup 6 0x3f1e0e48dc09f8b12940f349e187d227823ddc7bb0fda3f0e1f287f48f770fac3dd4e298b4238a42704fc182da17f27dfc11310153ef645b82c3100d3ee62bf85871f713eee1f389249f7314142b44fb789460ce26cecd9d121139362528e4c9f3b23cc47e88fb070a3e6e46f866f11f522f63c388e1053622f26f1c8e10cde241a6cec907070a24020f8cd9d1bc607c25f7c8f311f60e1447e40cf819e03e2334c6691c7d2fb67ce89f28cd319a47cd4be997de2fa41d68bec9f6b107440b4fb3944a288c1c28a149b7f36fc4824fb18932124c6244faf892a126c2508d389f5b12946d84219894a08646d84cc587aa1062656ccad077e0ebc6624cad995a0ec46524fab875e30fa613c9d9070a273a610cc210762309a7d2c8db0586206a7c5c2c31f4936a62678da912c53d6628287489a63123c24c8d3096272c4c7ac801707453dfe27b8f7e92ab3e2c4aa4fa98b0e15fc2b54e338b4638cc7204fa7884228827d2c1490bd93dd6682848f1a0d25567ba89549f4704141cf4f598b1a128c7ac8f709de716542c98ef29f4306dc0d8876a938327144e089c69f3f168c1764f9d870a27a27cdc5a309c127061c289c09f3306fc7cbc5a508da369471d4f958a0a14ba7c9c5050a613e461a3837e9f1f06440d080f89f1b0bdc17a83349f173dd40db81b10ee93e267c482c505a2210a7c4c9bb0586224a7c3c0b506d13e160fa8ec49ccb14e40a5842707f91cde0b08e648e1b1c3439b4f83889611da39ac6751d911c3e2c3857f088215aa386c70d0e1e0b2c39a4855858e0b2442a470d858a0b443864c7998f2095c5fc4f81837e11b27bfc10b0745197e11b865f05753cb67968d909dd7161c2bf8568996b002c7754ba7974e04f465a4f4b8b0e16347a5499b858e266a7bec2371e1126c642889a30596279241fc9b110e60b1441f49b19e7a0b0c4d849b5858626d213ec12704f93dee162883c9ef3128c1944f7789da09224b1c0d106fd20ce4198963134a0b1c4294f75837e06cc0dc87689ee712c41004f7189460c827b7c0cd026201627b6c9e710a60b2c4d24f519eae3d42423c2c1059a0b3c42349558f7e06bc42848339eda20cc16189549edb0b3416088449ed712bc1ab4b4396861c8a028c0510649197e0cc828e8bd710840a5865e82eb10b42f581749ed3044c4564f67847e396226cc47d090613626fac1491be91d6e220875a9d4308fc7504f65851e0a340988db09ec70fd47694f61846e0aea7afc1d103aa0a32522c4d314893d7611f82ba9eb710f47184f5987ba0f6409983249eaf0bec17b83d89eab075417d84f709193d4e11d828e97eb09645fa4f519b020f7a7a7c24309f13cee1ef8f3b07b13d3633084189e9710640cc83e09e4f045c409409f9e4e027a7a4c2371b353a7e09a82928397072c74f4b4388c22d0a095c12b078d22167a4888510653d260888113130d221608b88849e7f15fc2c68f3e9187049c09488c29e8f0a8c2974f45837206d439445eb8bd611a27a1c59d085211a27a0c393078d3cfe1fa852c9e7b10b416880a09e7704bc1d14f39846e37ca79bc5a108d939b62d08464949f0cdc1f98dfe8f770fa452745f1820e06aa042c0d1010a021c3dd8e6d06fd15562aa85f09e67059c0af83a29e6304d41484f2f87e214d2796c19107bd3c8e0d882d105d13c7632386129de704141d14ed788360db2392c72b0e4a3b2e1c28728918f1e4c476829b118d3ad61b183029d5719d41494ea3914e1e14088880c9cff1e4c48f83eb1261159e21a85669cf7015c6d84e7393b6028452b4e6d80aa0f441934e638b8e019270ec00d002a01d230ec04b00920a4a04ec1bf0139028670e8da50c3902762d28e7f0c39000e0508003013939660ad82ba9c9b086c26c4e3d838205ea716c04d064936ae0dc8daa94db06ec5364375870e0dd20bac1b302e914de16f85369beb0b6c7794df188423b2a6e2c1bd1cc535f62128e2c873714541cd42ad85960ab25bcc5451dad2dae0e28e3c96cb06c472c4b5d838a3a8a5adc1b31cf52d5e21a8e4c969f10dc739461d8b4a18725a5c45b1af92d0e4808387120d07c603d81f0968310041ac4b3f883a3aaa59ec34b01aa0dfa303c51d0c0d2ce60fa8f1a965b16342c384f91c192c56257835a9627128c1924b0d80a206aa538c26104aa2fd2536c2e71b721962531c4f104951eee22f80d103551a560e882f7095636ca349c6930d2a12323ccca630f32257c08887ba8f330464089879894c71da44138117109d20c616082c31061291e25b8091088210e41ac4a45899e123251dc431068e3ad423b818f0326105c2c38d8a8cdf16943374377818e0e24260837688eb072c2db84748ff7023c20383588eb715fc2c385668e93169c2964713838202cc6e0448b838636ba1d3c65b0c3638821c8ca93032e067c1c887130eb60e9c548848b0e9205f43fd487587f221b23fdcb6b02de164c2c0845908be220c43a8b4b09ca0e1444247498b26160422f87cf167a2dcc27287fb16950e9e3898f211526164c2c0845f074e1d245ae87cf09162cec5b284e5168e1fee1b884df14751d2654983910e260f0c2c0845908ba163c22f848b146a29345b08a4f070a14d45b7849515590e9e549875b0e920e9c1e1841b08ba065c0cf87fb02fa21fa3fdc3a70786116422e8a45084229323a4c41b0eb6) (ReplayFast.packedGroup 6 0xbec50583990dd629147a583d3063a2ddc24683530ade362c49f819b034e034420b85970e7616bc50789f10c722d5c2d989c51fc6400430884b91b6e39e27a5ca4506fa0e0c1a981a120221232505c45508a2282a5b1c45508a22d8c5a2803f204e29325b1c3ad06820f6c5b1858d1dbf161c1bc8edf07b92d8e1d68f4b0342362c8128b4516c600fa812c34706013d2e1a08a3e87b70f6c1ec81a10b1a0e0a6e0c1c11b8128fe28883dc875b0d041d68a3f0b622c6622a84531bde222422984550fe2044c5254a3f86820eb451f845708a62c641898a371fee0714757c7e1022621da58ccff7032201a250cc45708a62862530c5b11da528fe1a08a3f08a6115453c8a08947f16c41d643b5876a2c62514c57f0a590eb6228845312550d06229845508a228a41a083ad14b913f61be837f0b1a06841f0434186822d1401f8a3f1d5e13f4812837d06fe161c0cd841889fb28fc1a08f4b06fa0d0451f8f4b08260bec514845109fa10d453083990dde29127a5ceaf168a409401f4a6188aa1144814841289fb3abc7a58a29007e115422883f309fa2982814c43514553abe51483f706823abc5148a3f08a240ac17b90290dd640ba814c3411d5e3d2c51484510b0e3c2c759c86102261f32757c341145228fc22882fb07ee0f2c1cc837d0dd62912209c37d06fe161c75744118822104c2c38eb2947f115c2288a2908aa28fc1f989fa9ccf059c7334f4b868228a48148f4b08a2280a7a5c45708a6114451c86f314a21bd4189902f1e960e645225029945211542288a4c9453115c22a83f1145240a451a8a3b143d40a65a2803f206611c481450338b6211dc1fa8a2908620fc4818c45513d928a61f88a28a05f0df46c583cb063a066c5bb8418a0573d2c1be4b778a8e152c2464341a05e0fc41a08b4516ee40ac01f8451077a288a817d02b0bae0d045a29029007d40ae22a845108ae40ac1a3902f147e0fd44fc502fa0560d1c1a08b45007e0fc422b8451205228e2816c0d1070540ae1a08a29168a00fc229845107e22944814c3bd16ed28a6229845108aa40aa1a0c45308aa11441a08a29205240ae52e83f5141140a622b845508a210c41a38a3ea04b0cac5b1c49d163128a61a0845308aa40945b18a28a04b1154811c45114552d8e1a0843308aa287c58fc86b02261f5a582c58d06f20f821a0c3411493114c22883f1075b0fcc506434187e200fc5a28341080229241d68b5e949300fc1a090230802115c2288431086a0d1c51c8a49075a2d8c2ac8b04868300fc22b8451204a0d742188435068e2c7c1a08a48a04b00fc5a28401204a409e1d88b5ea04b0fc4811c451144540861088e7aa03f0cbc315501d844239ea773c5b108e52df601a8d88968b124401f4acf865e2b3a59ac45708a611542288a5d0626290a592c5ab1da518ae0198ee68be717cc3154aff8996018254bc5af14f3144429649058b6a139231cc45308a210dc21e8a0c8c6b003403845d788aa287a1c6c08700450d062ac8afe807f4074592845708a600fc53c838d0c6a18e42dd861f0bae2e0c59a901f152e03944828b7d06822d125bec35d0ce22df280fcb83166a0cfc5a2835f120b115c22a88f112020c4c482433f88ae114c19f403f871a18d42dd803f203a2c9401a8b83166a0cb403a4b8388ae1154185438d871a2e0a1a0c07d068140762498b82970f00cc03a439588a6115407f8394871b115c2288b8709be0e3280dc5b11c8d0c362da847283e716d46b6403f88ae115401f804d061a2cd203fc5f900fe07cc0a685b8a03311042b650178b4211aa39cc73913e20e1c4f450158a022912809c2e10a26165a04bc091012d12ae02b84aa90eb05bc43a44ab89560c92808c51907bd2bd627882468af313cc277859689d313a4273859689ff0aec086854f0a920e72232c59d085213fc29d857908c92bce57a8af303551436287850d0919403e2d982a509151386260838909c138be0dd8e2ea01b1444805c3130cfa06841c150099e1e18a41a14e2f9c5e03aa2f4c5e91c4119762a1853f0b0a0fcc79d83191b6512f62d081bd071611b2035c4bd0cba000a034c51107bd0006035800100d1401e2d883f508e53dc61908f71200b129c2cb493d8982130c49e500383a208724b3c38912cd3b5621e8ed493430b2416789a0a00306ec17545ff898613842ff820e9fff38bc0744fcd9f9a34ea7fec27109da0932039c073008e01341c14ffb833602c471e4eab826a181c6ca8e7b1d553fe61c880fa9fef16c46c84ff5858a20227f9cf0d1c7a11327f8c8cd101a0b0c46f4ecd81223bc476680229fdf21344cf82cb13a53fb640588ef0596232a7f5c41f12352256162889493633e244d84fe984363f3a7f3c5a10b3a279a7f2c92b1266109c40c4fb588563ed27f1ca11138a0b444304d8d804e36327e5c1fb1f9539362588e4c9f6312847d84f538a2e3d4a750c54f1d413d8e2d88f629ecf15247b34f318a3a3cc273dc4ab1cf50e6e097839a9fc311047454fdf801e005c03a4fdd9ee608227edc80f119e0b0c4704fd98022006403a49db93b60fac3e04fd7876e19ca3ddc7bb14ad3f564ec884f0842275a7e9c9bf14b6241a7e8c1430bd20b9a716c4a306f238b27e7c04b1f591036047840d02d13f361d78d5e9f97058c15e4fab877e3eaa003c00701313f2621584251255)))) (q (q (ReplayFast.packedGroup 6 0x3ebc7d88c25091e308a58ec50109191ebe3e182c90f5d2c6675483b707723392584c09106d12bf6253851106511cde39b844895e716ac21d84728fcb0e1c3f24ae39ec601c256cc4cb1ef12b4e0d9842108d525761c2895c956316c41f88ed2951f147474f45d58baa379a540c4b3080a0d62526c579074529262758a1988020e8a4a3c25704c232124a2c1b11f3e3ca430b86630b46123c2704855885619ba39ac2c31c81155e39a8d9a8a630a6c74941a79612155c3748195033a14c40d3816d02e22a3c6cb8b688a6305fc6cb817a834f069c402853104c209545588f0315c520ee4a2884710aa20ea298cb750a62127c558453196ea162c2c1856904ca081c0d382df032a067416e8947151d060605d8180834f28645ba81a715c6160c2c8849f0a622ac250cc1a715c63c0c50c8ab0834f28645588207161206540ce8a8f02f605b40d38b751612162c2c18b710ad2156440e41a796122a3c0b68195033a05ec50c8ab104a2068c16f81a705c20b741378af304f63ef441b4a1989362dc2298c2690a61155e24c8b708703186431983890982031c73880c7071218642ed855701d10d7e22e8e84830f13c41264087842e36c2042c1c9010e0e042bf859509a6021476940ed81a2390c1898f8f066a0d7c4b140e781ce061c07645ef85b2049c2f7465183320aea2f6c59f0296109c2f643ff88d619441ff4a0d87ea370a2a4c5491eb9282e1898962941311f428349fb8b66122a151c5b3054527e62828532938b144c29a493f875e32aa435cf7f1d9108ce080823290cf16347e78290904b074c0e782088fe71264249849d1ad51f5e65383af197d1f4e0e990028f9b07147fb473b8c0e39ec79845f185c204b42f886f38a260a3a377c23905151bae0ab817a860700ec18146e995461ba456c80fd0dde093c3748ad90406081c3758ad30ba62a02377c6e915b20b7c0ca819d040e1bac57e817b150209540b688248dd7080c77e8afc8dd32c747818497164519f633e8d33075e356233ec3b7075234aa323c869144e10b4511464181f6123c5bd45b980f616e231dc03b1b0d18d624a80fa8baf005431a45bd8716244a2b8c3bf075e32320b0c161021911e60e284788a2b12f46d28f9e899f107459f86510cc9113e2128eb08823191c320430b838202c40c0403f88220c2c01f845708aa0fd41f889f888230c2c01f845708a610442278a37099e10f475744e782261f82267c03f1431113e773830a8823115c01f830b1fee16c4239843108221f4c0898a1488230c2c0e2803f08ae219a1c6c1650e750d06018838c861700fc22b8451122500fe208830b089e0e641a0845113e21044185844f07320d0401f857b08a22d3c501845106821044185844f07323aca227c341007e0c2c2bd845508a2113c5a784039116100c526444f88aa0d04811403f861616c4185844f0afe00fc22984510a4a4034506444f88a6115422885b114b910461858525007d0d062d8830b88a20d04185891c85470a8c245430b86160fc46c881910326390c1a08453140228ec4f5430b8682114c22a8a4b06820c2a14fc29f1ba50dee0b38e6707420dea201c1130fe50f6e0b3837b8a9e0aea1bcc6770c360baa1a0c37906821154228892486f30d041bc83f51bde2c641a0845514761f5c1a08455022621aa1bcc34106f60de21e9c19508ed0dee51d903086f30d04229845514110d061a0819303420de41bd845308a228341dac51107e619f21d6c33316fa0ce21bcc34103260de41bdc3f11b210de61bc834106f614440d381a1089e165c1d6831308a227c21d6c3e108160df21bdc379068e0df418e831305ee0d040d3844f007e13a40d084510a22165c2a583b506f60f74201836486f70c4c51d83470796104421b8eb286f30d040d084510b1a161c1bd83df07e60fc44f887cd169e139a1a0c34107e60f4c1d6845106f20f6c6c54379875a161c1a083d3099e0f2c1bc8f0b08a23aca273c11310c1133e228837f07b70d1c4f843d387e20d021dacd87002212321d6ca4906810e56269831d07050d0601f845308a20d041d6858d072a13ac1ed83dd062606446c88a0c872b16347ab8f3b06260e5452243ad8682114c2288383062628346f784530f96044c42f439588a61ba21a0c39507060c741898d8b06a60d1c17c803f089e11441d686e3091a0d0427381a307b90eb617c84eb0802123423986ee872b00fc1d684eb0b1a3d5c26784d3072a12321d6c58d1dbe0f6a1cac58708a20e540cc81911b221bbc1a38cc506fd0e562c684510cfa1b8c51d86ea86832ddc2cb8d8b0a2a0d4c246403f868200fc53c8394873315fc2be900a807f16c401f4395807e16c401f83ad068211cc2188455143e00fc1a083ad08e610c46f78455163d0c2e51d85d6807f0d045a2803f06160ed42b883d308aa11441ca83990ae20d0422a84510c750e662b883ad0682115422882fb073215c41e9845508a20e52185c57107a60eb41a0845508a224fc185839505ea11542288399949a0e643798f4a86170d042b883d3168a24fc18585bc8c770f6c52645bd88aa114419c839586262932185c45708aa0cb45978b5f072a18ec2de830a927f00fc1a08b4507722db239dc161004515c601f8b45068215c21dac3b516d915c622b845116da0ee451c43d388a2115c4fd83ad0682113c2b8845116c6) (q (ReplayFast.packedGroup 6 0x169609485a50d111ade2d484e48d6b0d1c34246b380524022358c1b71fa11a0634083688d5f14441f98f188d5b06745db4175836605d21ffc2e507fd1aae1508c8c8d4f04b437746a58b4a3f9a01fc03f16211a8e01f8a6e8d4300fc5a8469f807e2d3234ec03f15551a6e01f8a888d3300fc5aa4693807e2cda346c03f16b11a2e01f8b2881a700fc5a4401f8026082c00f80d28d0f36a4816468186da10dc1ad44d18d861344340468581a2362a341c43906151a0634c86cb02261a2a33fc56b0b0e1392107ce3b1b72083a2cec03f160514561f58a5a890317ec1ab43778176070c7484225854207540e88100803f1abc00f8377044a19fc1c38680844b145411286c7070a1b5a1bbc6af06ee0884340437786ee1abc10f86ba86ef007c0de80df0d5e145434184810b3a38ec7cb83e306ee1b1a240c4810d5e0b0c16286db0d321b0c0e881d308821c3c05d8d768d07088c36b448189021aba33fc5150d8d0dde30c86330bb6106c1c0867b06ee016c18483390dc5120624086b6803f007c3694673818e38ba2cecdc51c6e0e14342401f8d5e088400f448983763e7a00fc5b1003d12060ea81d3056e0ae40cd85870fa5007e35786c30d7e16741fa85150912007c00c848108e6364419c84310322064c19483a30fa616341ee45fb88620d6a2f6c5b108ed167600c801100e1145606d84d70fa5104620886648a1702ec5ae44d181762092267c4d1043911b60dc83eb08d90bde17b85330a260a9a1d3c1af055a10b4306865702820f1a1b3c0130b5e386a19ac51f0a4a165a17dc58d14510be628784ac85eb385c3398e711ab5071e212842f085629920d6cbc702de33d2015c91d1026239479e89208043394c0bd40138d8200ac01086bd037e06b473c802b00421af40e38013066a0bd417c8a5b05f6106c1c283670dd900ae19a802b07ea1b52010c227004106b60e38013066a296c28a81ac85f7004c19a823485ef16bc29642358b4a0e9a0e3c6d90456008436041ad88361a1a095c50b0255008617a82f71bf20cda009c68d035a004c7b186c0802708d401080131d260bdc17d8ec907ed006e2d981c71b5d004e00d801300ea00860d68f6300420a5411082271c3e1af414d859d0bda1ae436686d5090e044c26781990d361b4418584370d8906b66fc81ad1d2517ae2d38f94835b1b041fa83f300420a5419a82fb046a06b435e86b90d9e1b3436a8113099e1a6c3688cbf1696106c34986dc835b0b942d98d6b035908d614a859d0d7a27ec11a459d85361ad211ac6cd02261a6a010c02105361ad4010829d052a08d43598c8d046e0664336423580420a7415482350d650b6616a814b1e0d008614a8d6b0d7a16cc6d781c705b2008434180c50d610b662d981ad9b5e064470f848680430a546b586bd004216cc24581ad1ba61a8c16c86e1024e1b5417d82f91cce1b7419a85eb0da1121e2898290878f167423441ad852a308c089833500420bec17c8e670d7a374c22385fb0b6636bc0e381ad1ad61ab434e86a70d561a8433f8f4307e6194c32786a50c8636dc1c98129078e15dc28586590d3e076c32840218d7a16cc6b58335090e00842a28daf031e064415d802b1c3e15a428f850514e508d670f86b9046e08d234bc42914b51a4e1628e028d2306dc7cf412b872604aa1d3c3a71f011a3e0de8e088bdb0bdc17d86cf1d921ad2242c2d10bd911fe05d8442866b11fc348847f066a1a3c1f386e4866b0f8c19a447f87c634ac23f86f707c61b9c19acf63066911fe3788487090a11fc34946918d2e1bd465386908d2f0f941f386968d270fac349433585ea0bdc6fc8334985714e42cf855e8c17182c1564bb7833e165a2fdc2f505f633041d583bb1a4908d614a81018a260a32015c2fb05ea30ac69282f91a3200ac00981d9049e08d41368cdd191204041018c72846b0bd46158d3505ea2eda080c101055608d42fd8ddc985712642498d64976f127424b8d329077056c15b43ff90760ffa364cdc3088d17ae2ce85ea86cf02d41b3402b8d92128417b8c2b05f230bc61983710d92345c06f8e790dda02d45db802b2011345e6fc8e928d933a4c6fc82f505f2346417b8d171cf21b241b88d1a82eb16740ba4651846e0a3414585850ca13a4e7c686c09d0b169c7c94d5b875e356a36fc5850ad10b6616c82db0dbd39e617b82f912c539c61f18fd681d306f40744e41837a0e2c714494784ce251a6f7c28703d51a261f48e268d0f1a24343447587ea11d2344c42b083a19fc65f86889bcf070c1794d779aee08726b5c21f0d7935661528dd29a5714447ab4cc587ea2bca660c2f505f6355c1d78d2e997f057475b4ca787d2329c28886f0994f0f8c1f48f570de1323611b86f298471acc34681110d352a5e279839c92af0fcc54b48479846241a41dc2d110750ffe41d884712ad05560aa83fe97ef0a847a4426397ee098c4a34bf784aa09945fb4c859f6a3f92205c59708162932612cca9075e3302611c80f1e7a242a5bdc38511e52dd61d78d4696e310d41ad4b6d853a0a6445c4b698852242a5b1cf3d0e152d7e27585068eef22143bb81190f4d2d3e2d38534937b1004223489588420282422cf6d112a211416889bc912b0b0c44a49e18f8227844f14915922a0e1c4984a5f87d6297a5a2c12f147d2cbe27583a2964716342bf8534963f) (ReplayFast.packedGroup 6 0x16142f54a578a8a28f2526c5130a5d29062548dee947b141451cc5a70ad128d62c2857b0a5d28860bc8177033d251e09b819e84cf099c650491984ce33ea12fc25f183103be07a80ef033d23066f48ef691031b5c3d94801871a10523ffc4f909a91fde08181368f9f0fa479e411f9dee16e42e740038052047c00147bd855e08223d9c4b306b5103e20786ac8ebb1c841c388f28eaf1b5c20b474d856a08023a5c54302d11ce61b890088deb0e341a7809284af099c12b8c8e8db730cc12b8c8a8d7f058c0af80228c832e940728cfa8c6b251c37a4073a05a01ca313c8fd0e4223ec8168b7a8beb38041b445f1803e08722f2c053009e067a2eec3850e0d001e003811a8b8302340cf45978a263d1a2c9c1c318a9086e10d8f728b1f14441f9853480ab244420f89168013002402a458980123a9a2c0c00914dd10460048410866b002419a457980122bd2205c009081514de0048a4c830f00240c344f1801217c2277c0091f4513a60048a6288ff00242bc445f801213a222ec0091ee1116e004901288b3002429b43c3801213c2082c00902090e460048da68357002467f41a980121afa0d2c0090b2d067e00481aa832f1efc1f287bc83032e140c0891d07d224620c0c3eb1f7503ee0048055064901062d883f114f100be23e84ef1cbe0a4a004c009092603ea004c02f00123c92017c041100200ba08ec22b0e71002600480419642123c07d400983021904790802f12861fdc01a8d97060e03ec7fc8b61032e0104004848f16e50106017805b0ffe2cec5a3830f06e21d2c3114009805e1fdc07d8b6108b211741d4800916562ccc26f87ba801300bc0c086411e42250c3fb8d97006a0c1c07d8b61032e0ea407f80291ff2010422e845f144201141e185c10c4e002451a89810eba179403e826b023a2bb20cbc45d08be2a4454a8a8715162a345208a84805f18d40cf82950b02163c29a802f14ce067c0c086410352065c22f813d034a23046cb87cf154e29ec07c8aa90bba2ab20d2c39101f5067e01781810c82164c0d48581032e117c0d2845b0c6a299c53d819f154a23043e780fb154e2aa455d8aad01f213943a6419f805e18d40d2819f0a52127455e445b830219046cb80fb005e12541c8c493154906960d2802f1566126c5b941a5834a00bc533849b14ed09ee1088208834b069413d82bb827e1e2a13dc02f0c6a2af479083a9155d06962c0858f09f614b20cfc02f0c6a2a7a01bc38711c500be2c0802f0b1e14bc01b80fa80cf0f943d14037805e124c0c086411e42164c0d48581032e36f401b8af115d6365c53f8aef01f213943ab8afa806f00bc6de8391027a29cc01380670b8e17d40ee827b03b6123c573826d034900be2c48581005e00dc6cc85690302190422c845b08fe111a017c02f0a520aea017c7b30db600bc07d85810b1e14b41378d99001e067c101888109262b6c5418fc115a922062498b00833f16240cf8acc8f6716042c780371b3214b236dc5890b022dbc2b48207032e06043208459033e116c6d142bb832e067c0bd81810c8216242c0845908b62e22020c0fb008218d42478aba8083010412782bb01f6124c6ed8ada857716240cf8203057a0aec1278ddb01f61b6c2498b268db7093c36d42bb892203ea020c255045e28e42c4819f04b22ba454d82bb161e3c845c08b0714d2009c7fc80410a522c2c44083a900ce171c2fa81dd04621eca51cc25f04b628e47fc8b0e9473096c12f8b0f1472094c12d824f03b60a5456b81a58b1e06941488589033e13b4572824694730a5451c402f805e009c5354a39947209741308ae894732a7c12d8aa08b830f0c51085c1072d28be3c2829d11bd0e961d2835a94430f0c188488194d204fc585486d947a21923f7ca57147106060c0841b1e691d7656f8ae106e22b720c0c18110da1d743f7486d88b2116c0e3886d083a108c449486d88b611640e3888f085222323aec18108b2116c3ae888111051d7622c845b15f10606436841b032e067c0c0474f8e9e10a43ae486d883616242c0856b08b2116c4368a2d1466108c511486d944210a420e8a2e885b10b45198a2d084e21ba216c42d10e6107c4364a21944e107c510442d884210b4517486990d210ac7d3486990da10744344a738082010c5494a3d9ef621223b3cec70ece0b143b447f5858a02823efc3e9070a28f23eec3e30fba0e143f683e5147e1fd23eec3e30fba0f9451f87de94af0e1c1c48a5694df00c47534a658a061232522ce7b0c0d28a678d824c924f173c56148258b42138a373c4270dcd1f4e21d836a8b6f16dc723405580aa2c32387c1670a9e3d8237bc1670a9e3b6c1d082ba82fb055c0be46f5983209645f946f181b2008a377c927070a243a055c0ab1c791bb620f88f88dd702dc05286888dcf052c7088f1d1e451b961c48eca8dc7088c77846e18a8615a236ec58d0afe14ba36dceed0fb11046251900482571044095401380263b3236cc01316390d0600983408daf004c5bb438d80260e3236ac0130dd5055e00981568cbb004c32e450d80261432369c0131cd51b4600990148d9f004c74a46cd80262912365c01316591b1e0098ed88d8b004c76744d580261352051c01301451b060098e0c8d7f004c6e346bd802636ea35dc0131b651ae60098d7e8d13004c6c040238026008a246c0130919))) (q (ReplayFast.packedGroup 6 0x16c42998ca10e8f116c153473787161d1a2bac5751ce9152e67a816d17a5105e1c6841701261cda1aacf6b06ae0d542a58a6e94530d5c1aa848314512f6e0b68bda941f347424e8d50887310e40c14843908623ba467c2af1dd209322fac5130d89157623d84830be905ce46788e1058a242a035c55d02e601aa4e3c9c71426283c3fa89aa94bf297c7e187fc94bf0f9c52f4a7f94c229fa653cfb9095a29a2518cfb9095a06a250dc74314360e245184ca589be211206bc0d71479220653582f9205a2202650c5850af614b2646cc8d1de1025e04b83db1de1323e6738bc9068633ba53fca7f06d932361ed87e897db2fb44f84c8b8bf60db245fc789117e0a6c4714c89858a236259bc781058a1e52545c8d311ca0b14490486390c6218248ac3851fdd22462688071166e1232441c7670f850ee61dc84a1151521fe3bc83eb1f1121ee0e9810b157e07ec01148419082221c162884e8e4b220c43f83e90ee11c5e0ca817a8dcb21ec38b8387112116f639289150e4a1b942de4c738d9a0e0a623c9090e460e2c4834c2f846e0a2a611c00f1bed1b5668483bd1a050b660c8817a836306c416c44f789a21b52017c4f7005d120625b848097eb00e475a475389da1d4a5e3c3891c692c2e27a8b0a8357076c0d542d988a60b6227fc15f09fd119616484648a3b147475546cf83aa1b3a362cf5f0d892ede5a1890682f305e40bb85808107020c06e4baf94fe113427c8aab09190ee61dc8d2f077a34d21dbc3b7075232922fdc5fb06d112060488480975333ec1df8cd8861f0c3c1b44175923a24840ba8812971323ac458829d0f212ace1478f5f0d710a2e55981d105152e163db811110910eee1d583bb1a591b4e36988b096f700546d84a2f945e229a369c81902221e42317c4f71e6619d2233cf5f0da5042604e84670ca6193c2f3862f02121e5c74187b896ef041c0cf42cb859626c22dfc5bf0f152dce3b08805053a202a5b7c80d11fe0b4446f4a8d8b5e14ba4e6c8a9059e242a41fc9cd13e10b2e41f82ca91bb23745b74843951a1e52418c8431062258416389a2906320c4166895290872144418884291bb3fb416882c311b92dbe40e8ff510152d8611e82b690df21bc3ed4b5d847e0ae252cc791144724744dbc113103121be43781131445111652c89b7058a27621ffc56d0dc21112050c3ff014126b677885491c0121b643682d1058626b24e6cb5d013a26fa4cecb4d0141212e04682008597267442582cb13992d7641f89be93ab35744ea8d26969b11845a64b5990522564168896e96ab0ffc7f64b51820a14da5a6c64710e710a4215887296973fcc7054b49939e1ee4089884c8be717cc3e24b47827a2ea21afc35f03492cee2ac8bae8cff39ec19b45a98b5219fa59bc04b05f12cce0e080b301f12cb61df83b119b52cae26384c9153d1fde3fb82749653131c2648a650db92c9e0ed81e7035709440d54aa788222a9a590c4e51ada2c52522ca45151d08fe11f8243054d2c760e480f894f30c6418d8a7896233b444094b0f8332024c35c4b0d87420bd2585c2b3020e09322a7c54f1e992c1e0b281630aa12c0e09b819e95f309d462a824c93331e14453811711e91eb658087ac8fd7394c76e47ad8f5a2bb44cc412794b6265457c8a5b024e1faa580c1270d612bee3c888eb05362312494c9290f2a0fa44994af994b61ac43f54af59446272c6df8a5a928f0e444a34a2d885610a440e486990d228b4511842510dd2bc6483880f0856240a577c51909591d5628c875495db04a43584aeb899a3f3a423c84711c12ba6223836c95cf0b7c0cf4ae599c2127468949ed89a21b642b440fb80122a6c07d495b8b061654272488f883a223a480c57d1e290dc64a18534841f0324107430f86b6101c1b6408f811e0e341ad408181020dc4780830e8be70fa44f644c592f2296c4ad438f91c2241c48084c511390d0e1b883430be60e3a570c8df046a23ea56fc08d00452b7647d878507d223da56dc9331f3223ba56bc9071f32238256ac2b114d51de63b38778959b117c1e182749587288c33789ca957b1f443db876b090a1f2a55dc9bf046a27c249bc9371d02273a559c51b051d2abe1b684310fd1180e46c853b12650e5e3018396955b161455649e38f0a19e6406811311e907b6711852f0a2607b20a1c9e312aa050c2f386530cf2214a556c4b90a352aae1b4836d069a111a554c48308f60cc42fa4885895a123215fc15f033e040c15f4137802a04da330c47f0cc11fb61a58d8a8eef22143bb87ec8b2f16cc2cb4aa780120c9a2f2c5e503c92a963c3880f154304444544a9b95360cda54fc2fb1646299415347378e6e008a54dc33b07e63de22f5c513054217aa54ac5a708b52a4e7df87828e371c6c37d4a91806e1c7a38dc29b0e352a3614d88c883d706ac0f54a8b87760efc62349d5877e35721afc35f0a32123212bc25717ea31120cbc1970f1627541f489d88eab0c642564197832e0fac1f389de8e9f1d3c20e841f0ea92a2636c86dc950f1d1c1c28750950b0da421b87e8950704143304a7f889a26f41b443b9876e0ee41d98d3694f71044192451b8a36145c2464a798dae0e3420b4a7789660692539c167033d29be2908527034904de00e813694d7148c29581a494d3134435d8a3c94cf143429743d1866e0f4419d4a63947a) (q (ReplayFast.packedGroup 6 0x284548417589a2139472e8c230bae1b041048f7304861b2c1ed839e828b035c0a283f517a505160a289750fee08b476080d7054e181c289829500b605d401a87370e9201c40fa861d074206040c38c1118661f7c22241878b7a26cc2d2417592ea0ccc0a2c0d70fee0cc429583e312ea08b476082a70c0e144c61185d709a20a540a2849f162a1b840ba83410fce02ec30e89b5005505d6104836d042a101422d414581ae1fdc198852b07c625d41168ec1054e181c2898c230bae134414a805b139600c4563820500e2007c0c3861d099e11f41d084f5047e27b40a280bd02f219ca0a2c095045a3b0402d80bb06ca073420d85810b7a1fe40a28ba902e9272e116820906d207d410a88a909d2098a48cc919181d26ce1308cf28e6f308c39b40d781ae1fdc2eb84d112ea0fcc2888f111ea201a401a83ce935f2a644204885935e0b1451947e78062175c0bc8ac48e1b13946b68f6a8a8f3eac610446f88de34ac225418789aa08740fc851b1109035e3fb82a101ae0fd478b822d07ea3fdc0c785b118463cfc6508ebb030e09d206bc0d704e9127e1ab84b30759035e15087f71846035c38687e712ea1fdc150849f0e1a0e842a383bb1205151e61185d71e1a1134221817902f6064c6c985471b1e28a22a3cf0b1cce151c126470d893e2df41d089750fee127c386822d1d820a5402d8673877619ca386c22d1d820a8461185d70e19265e67b8495181d1c36786844307422ce4126848309ea0d5c20c449f8fee308c4ba849f07ea265c13a82a10e19265e3f383328e1b0fd47fb818f0b6208b479f8ca11d76061a24fc7f71846127c31ac2750542035a24fc7f712ea127c31a8035066201c417d804b008e0e0c78b822d1d1608740fa85bd11ba0604679463584ea127c1d083bb12ea3a2c14a833307c600aa24fc7f712ea127c198835d0fce0bec1be85bd139e060424b8d4c893f09d415087f712ea0a5424f83330a560f8c20d85d709a20a5411184e51ada3b8c2638367047e080410480bb06c218d467384a111ba336231ac9971362296c7f783870e19127e19983e30bae08b4760849f02f208245548680893f106c02d844716721fe431a84a1093d1fe64d886a514b63fbc3fc870c8e6f00d41988071003e0bec025821c888b111439b8a748fcf0cc478b47e1870a19ba206ca1f0faa2bb44e54143820a10344a3412794b62d240a14109824e289408489d885cf0fac7ea82e70c32195c4098b5b15a629523b7c38513660fac3f3876f1ca21f824d9c9b31cc228da303c3f30c0d273e6a9849518711ee63dc838513b51ee64e783eb0f7128966138e728fbf30f41d88c448eeb222c1f387748fbb1eec3ef87dc90f70fcc03447f780de01b407b80f109a228543fb82a70a262b7c4c8819f0d7202443fb82a700de134407b80f100da28542898adf10f626460cc82930422367c72f487b80da285407880f700de13443fb82a715be25d41bf8f6304560a540cf813504c6016c68b85a48fef03dc0788a1500de01b44ba84d11322008c046819f05421fdc1f98f1110f609d250ac0f3041127861b686f5088d26d61d083ba81032fa47d58c1f1836020460e4997932e128466a8cd718a20204634499798162f9c5f280811819245652d8914932b0b444da4993968206a241cc4df0f751f064e58a27059e25ca3b6c119022e1db23b8c06f09ed0ebe57a886910721dc41d78d56898b21a4262414393c2279c0a187c08dff1bfc3a183e90e8125d67778b1e8e6f0e1439b46478c8e25d24c8c3d504e925d67d98ac28c6b302424e8c1884c7098c31a44c58f3a25d44bc83e9098920e66df8a2b07ce1f6a3e7c7731faa37c45808a5107d2292a3b8c1811a5d1cfe4c987ab132e26443e789948e4b20e4392884f16021dc2339c673142a1cfc1c48a24893f127c6724adf85060f5456f819e9aff0c541a4848c85b3066416c4d778dc6082255dc8fb11fa23cc1c28ae0943b26fc55d822b10ae27c45f68a1d1e7a40b47dc89f49ad70e3420c47e58bba0e2c3f24d5d95820f541394d5b8dae105257ac64715e922fe57d88c7070a22fa5a4c385169134de65f82009a6b0a8471c4d338b22160c2964aad8b1a2ab2696c24b09b213a2520ca411cbe3f3c6eb81a496ef008c1eac10316ed0f3e1ea83cf066534ae36b81a493ab16442c18534877727541de83ba938b16c44e24a5f8a2614b23bfc77f052e1e0a3ddca5f0f75349e49083eb0f292d060f082f894332d042418a1899f7103c5a84ae78f8e280c4ff83e919f5091e083810315ce091a692c4af06b119ce39f8a25139628542d186729a3b121c1244b0d8b4e14ba31fc4310c7d1efe3dc87c1070a1efa53bce5f08fa06ac2b18506895f12bc53b4257961a095a50dc71911660e2c458473d8e7a286a68cc91d123e0e2c3934b158f662c5422d4a1d8f8a2594088885692f71b348164745930a296c4af44b3895e12cc535440188020e7a39ec73d0e8a0e1c50e497192e225ec1c28978915f070462a45a5915e22c43be85a51149345e45888ab070a22ca67fc9f113d227cc1c28aba99f7281c4e189ff12d21f1c1678aec930f25fc4c28385130d1c0678f8acb09a61a120f5c04b1fd2116c0f545f38be627c22eec7090bba1c02673cc3b093a307a66ec5450401336e6df8906998318741534cbf896a12c45374bd39e7e) (ReplayFast.packedGroup 6 0x137c68a849d19c5049e00f804704420a8477180330a46407c653826907c603dc07882071702073c14a806d1ec60fcc27b81091fe62bd41dd8105073e008c0b289468213007c01980f7040e13dc4aa822101e208ac1018b81039e0a5402d89e106d20db4011833d08360d944de844702c20d1c090812702ea02ac084417580b62ea44d881750d4a068e7138882824f0a5402d812714b1011e00f807704062e0402383310e6e3c5c1164047803e00cc038804d008e0ccc03b4047803e38e403b83f507e6148c29583e3003e00cc0388047009a37f461185d7040e080c5c081cf052a016c13482a10346069c6ec8e0506ce1c3415c84f9073e240c470840114b6106c72b8872880322143d687da834f08b4760873d1a45068e61185d706d20db420081a3045a1b2c20441a39d82087412b87fe803f007c0d1858308de14a40d384331da62a8c7778069030111be00f8d33003e250c55144338b2a160c171894e8813018411643b993620fac3bc876710aa1f0a1a0c51306810ebe2828ca114790e3e3108738868313544c9425786da0da420287b2817b27d44df82d110ad02ae4d788411e0a2772017c8ff11be0b14466402b859e0b34432401f803e0c1400f8fdf00ee03cc07880f7005600bc2948a610a4e14841108e1d052a02ac15380bd1a6e082205ec0770442291407988af07b602f41b684c50eda240a05eca77052606646f984468157007c7ef807701e603c407b802b005e14a453082211c3a3f6414a85050a0608240f78cbf1a6e299445783db088e0e8c1b683af072a0e3a017c26b0ea61f6414187bd033d00ae00f8077044203cc70e802b0b4e08242b484b519b900ae01582a7003e01dc11080f701e202ac05e8d95026a14740178f33033d02f600f807701562984015830507720a5405e8cdb15ea095c45440bd803e01dc0558a61060a0ee40798b4a8157007c01582a70a260c141dc8077044203dc078852b015604d41f880bd033e0f2c1a040ab854e007c03b822101ee03c40798fdf1c3a3f641fb8e310156112c204844b04120f6c7b9820108f611ba204c28314e61022055c01f00ee38c4153822101e63f7c70e88af0866102430e807514820a4c0cc80aa88133f7427443b980560a9c289801f00ee088407983b908121d24530829500b629fc6ca82f515cd102600f80771f0e03cc1b6802b054e144c11080f701e238747ec852b081210d47378b1507ee0e5409a80bd03522b3c5824409803e01dc07980f101ee088401582a707723e1c1b68409026a0fc40cf8407088d102600f80771f0e12cc29583e301e6088401582a707720db42898fdf1c3a0a541fb84010bf601dc11080f101e63f6402d82091de21024026832708220ac413184cf105a26243d0895f13020b4457645a59a523f32267c77d093f044c4024409a05a31cc2c38f4e87733e1c4578ef1041100ae00f8fdf0c6a007c150802b093e01dc53084091d4a11341dc89ea8813007c03b802b14c20a8424f80f3045638747ec82950812133c777836d1f0e29fc20d8447068e160617a84f5940628144e187e113ed133e2888f111ea200d453f440980ee088407b80f101e63f7c70e8409128d0c3e555830e88131024104449f80ee088407b80f31fbe3874104817b0813233c13a42b597da20fa015c01f1fbe18d400f802b0a560a8403b822101ee03cc7ef8e1d056a14ac1f1801f052a102403b8e31108d102600f8077044203dc07880f31fbe3874226844b07e2251c20481671fba29aa15ac8af1fba127a015c52b0542007c03b80f701e203cc7ef802b009a3bbc7c3836d1c5a29ac202849f088e0fc419389471bae0ad4104449f959a2be2015c01f060a148c295801f00ee08841508ee31c3a3f6414a8f87096622042c3807701e60db47c380f701e23f7c70e8fd9093e0d1c366802b07e23d6c4a3840102d21ef427c402b87ee111c0158274893f01dc079836d07c608ac70e85fb1575111652d89c2881b270443182d111fd0f864d182c913c90d964578f1b088d0d0678683bb13d505d652d88d9058a24ca0a2c3930dcd02f628981351d92067c3178cfb1f9e0a4a015ce3d115e066455f83e0803f007c01589750456134429485210a4e0ccc01a807109ca0d9c59584ed0c39028655783688103341c0408d04803f007c037806d01ee03c4079802b12ea0a547b185290a42028405e81d30ee205d4153860715be26440cf86b9012207ec079805b075a06041b5841b12c6037c0a286db0b4905160a28a71106620c452d895c82eb07bc0e985291ec603c407982950a0a140c13583ad18e632341b5841b088e0f6c0ba8341132e25544d88845202e19bc3278fef1b6e3a0449b83eb0f2d0d060bc8187830e123c24d8c14830f305c24a8d1082f326c442287b9070a26bc4ca887e82eb037c0ba88dd19e505d606b8145991e341c26f8d0481af26c448a8844817b285400f40a18442007a040c4df19e5007e0158975045a14a42908333006a01c400f850309da330200fc0710096308c00f84d109aa29bc10e84b5112100ae4ba82950fee13442eb80d7054e181c0a285af05ee37642728d6d1cba0f8c19883f515d61b040ba8031040a1ae47028b5d005e020438687e701760eec0154081840a00c42eb805b010202f40bc83bb0f821032040c0bb06ca106c0158c53010212843698b5519b2))))) (q (q (q (ReplayFast.packedGroup 6 0x23f41c588fa8bbb17743f183890ff9035606a86f08e3b0b0441e471b9ae227ca38ac57f09591c461c287108e0b0c74577406787d6019a374ca8f09b23652010c1c100411b6e04986888567067c15980728d731ae414946d78a862a5a36ac3f507e20c8a365c5f104591ac64c4841f13051a964d089dd058226e21f0c41d085226320b0c16107c20b3c16089ba8ceb2c4448e416182c22582339c933191223aa279cf1b1efe0ae415b84f31e65191e449842311190ee677c83b88af315142bc4635923a08d447244d99efe3c6c33a43b983ce179458581aa8257201c40a8817025620221cec39d09b20ee2318c6e50e2a0e2443c435f8b0a16342c8835e848f091c12441a79d8235ec0d3462f8c5e24621f2c38b07ca0fac382462f84c2099461d462181220ac4100461d83ce06ac2a281db04a2079c0f285e50356005400b874a8bf7228c40282c3114917ce36b84188b83241c5b489028a9f3cac000416782ce0f6c11e854e8b5310bc40c458b91c2241c485880f12060b44709458196ca238a293c6bb0ad10f261e488e688ff10ac52d445981121702224c5111e5d10ce1fa833a8817003c33040838816020c16583f50b6a13441148527145d105e42789d7084e2772205c08305960fd4478808305960fd404182291d3a10cc5b7843b0b5110261e6840a810710242d784ef090e06446d781991e620b840418417145d102604184ef04520e42041c4ef0106144c08085af0a5e121c09687d91d7e112422c40838812020c114820708fd020e04184c580c2112626884c709922a22041c4ef045210cc26280610996112404186dc889302ec224820887a323ac16789328107102427784330452088c2d7822b039a237423180610b0e132c1e88ea3040a020c15c815f1eed149e59484e48a370c5418e83f689f31cb438f82c50e3913be26884d796520182267c71b0e3d1276394871f0e5a1fd438e409d8e3e027439444638e3e1ca45b1872c805700ac5ac43598e3e1c2c168872c8117022c1ac43d188c60f4223fc47f1dae1272262c9cd11c1127611583d108c61c8a23fc22b07a2118c38f8a5b0e5111be0d08b0e88c711bc23180e509262e4a237cb9701ca2f02231cbc109262eea1e8ccb90926328a041c33712b608ac20b800907a2020c0cf4449950a0db2222c585095910ce64e8493192d105e272833700122b6220ac93f198510261f182ca88033f2c15c823d057a008c0cc819b00b10f7e1118e7a87af02dc052846687ab2cdc3c143cf82020e421dcc47f07390e960fe848c873f015c233439182ea22821b2c20704ed0c3e3b387790f860b0c3da42f5827e2e52173c3d71505033e0e480ce85c7395432842df8b6a3972165cb2300c10ad63ae88fa84cf146c14841a789ae036c10e41a389261264668417987aa0932057c2ff015e00f20bacb6d0efd0596214878a82871b3434241278e76079473d81e702664042090c78511f60fac47a410984ce2fe2039c3d50495011e366837c803f007c5c080471a66007c02382e1054e162c51e8195040e06740bd8b81052a407c039812107ea0c0c084412188660f8c50e83e305be0b8402d83f311c20b2c4ce840080e7011c00f8b8100e60fd431d81098fe61ba206bc86d11bd01ce00f901f008e165417082e308123b9417c82a704d2162c51e8195040e06740bd85911702073c039806d0c762ebc1b64073808e0b84171859508120f8c00f82a704d2162c51e8b8707e60cc40844047803e035c5c3804d024e0124034804701ee0e440198e1d1fee08ac103820317020a5417d807302423c6c0ae8d35054e0ebc0a185f30569050e0ae8305061d048600f8033008e035c5c3804d024e2e0417d8073009201a407b8fdf1c3a3fdc1158207052a04842f98cfe82432e04182829506da0da420d83a50b01035e02380f7024e03c400f820704062e0401981cf00da050c65080d71bf60e3437a8023020a10541ae841881af011c0a18eef024e007c5c08ddb0542080c019826901ee01b410384f7075e0a546fd80f71fee255407882fb0706328415c822b00b6111c1b5833d02ea14441ef852d0242166406b81650ee605e47ea8169038e21420bcc6b10766247423182e682cb343424b8d0e81af26c4055816901ae05943dc83b882eb111c02d817502f2068c39287cf0e7d068e36a8169038e1dd20bccd0319ea343441c8d0a82eb26c4055816901ae05940cb4169838e10a4447416592aa26c435282ed0c32183c42280d70ede19ba0a1c01f1a6a050a0b0c953058a263a0a1c04700da03dc0938ff701e208ac00f820704062e0401981cf052a0a9c13484f702ca32841d782b902c20e340cf8169082e113420a83cf028505a600f82a7008e03c40b280f7024e2e0403681cf00660a54103822b04d20ebc1018ca1057205841c6819f1fee1bd434481810211058627b8ff702d211244348161141e0c4c3238b1902f20b2a0b4cff715d10596093833282c32bd427782f481af21144d8816101ae296c736818b0c623fba0b0c05b1362035c3528a5b0345049e4a18126805700ac4e482d31091049e00f8e39024e23c402380f7003e049c5c383911fbe387411082a11dc6148c80f8ca704d214ac1f1820704062e040e7829506d20db4440841b080e161c15c81691eb605842228a0282c305840178ba882c308ac4e3802f15ca) (ReplayFast.packedGroup 6 0x60c2998503075e378411080231f960d3c1a883a30a1a12341ec85350d4a076c0bec22b02fa1f5c3238d031ac2358c6528d4882fb08ac18787bb038e343467a84df1a15040614a808f0a6613ec5918de101ee03cc110806f00da2b8c0788e39072213c439d8a9508b6008c2cc810107762d7c7778801070605f44aa82091aea02445aa836b085a065c3414101852a023c6f08b23072201bc03680f701e213c454a80f30442144c2998ae30201065e115819712522e241758e370c261bbc32483e918561e3a080c0230afa07ec62a87ae811f03dc079822100de01b4571829501e208ac1978331011e0e44170851309e2008c1dd8e070b5a169c58685011c72158c639820903d607ec69681008b5b1ebc584844c8afb28243ec8f6487770db43f3423b8476097a047c29514c60fcc198832f07c601bc0368ae301e603dc0788109011e140c13b82731aba080c11d83a1004616fc3d783ba811f0a545318221011e080c2c5855586da106c3d784470a323c6c2df8afb11ba380c549408f852a298c104827118e6162c2ae8369096e023c00942878b0a15f40d5828687ff169c1ff440b8816362227bc207030510e615086f287bb240454643d7992a123c64942d387ae0b4c16888a487af2014167880a83c3029404681e1034632aa0f0c1e1014a023416cc48f195107860d180a5814a298c6f38390814b13442d385130a5e02942b186bb07ae078416c43d78a260f5c6bc848685b3382c1598674814b169c289852f0a020b8453184d1034a1b0426a86cd0652393474780a50de61f6400b8fac814b0a2416c80b7014a2aca194c51307ae0b64243421587ba134437582d883fb03547224109838201bc03684f6811b1b6404684d10fb6060c16c87171bf636242b2856304120034007821502120ca40fe8ebd091a06ac28285291a390ca638b81830aca082410a856309a20cd426a8f728213023438b81830aca1f6c6fd82091b12003426887390602291c0848439001e2cbc01a800b0ac60b6419c8411147e0ca210ac4ed08be3af410a8f728213362c2b786cd1ee613b475e408d8ada40646fd86d90412291c36f8eeb087e1ce404685550212362c35b862f0e7a007c01045559dd61b7c36c90191bf6082404687390ada291c21f8d8b0d6e155439e89710042007c13b408d8b5a070c10f808d02f5155680c8dfb0f5a15543fac49b1aa51b7e2be86de8e2f067438b46cb84061b2a36cc0bb016e3622159c4d10d6e3bac26384c90db1091e15982468fdf061476d8eb8875b0eb418043998fde0e623f9c1f5034d1d7e0a58e2a80ef08ac03b439987de0c4c1cc875f07051fbe189857f0b1a0fbc79646ef8dde24923f6c295117a1cec66d47e791c21e1c14e88a88fc7134453247e1844e007a3efc93311b22064305c60b16c919d64fd822c8b5316a433a47db8882060a086c19b0219093656a824c850f0a1c0f343c9879222e23ebc7d702e22f6a3ebcbc902de340a2bcc5a71dd615e451c47cf90be2cfc42d47c392da20a44ac889512d502ce05980208ee30c941f783288ea31d443b844459dd611123d7c4470dea11321dbc3b70fad1d2e62084df188515a62a285ab0ad11c760158df30a4f1d2c3d782cd0e3913fe2688526847b08f427f474d9976126c5ff46ad8a8a28e2046c08d0d5a12d43a643238646002c6c347c1814603e220bc86b1b35083e5b38634838f191c6f881c71282294c51b8a51082e130c10747bd9806126c66847b98fe61ed63da8d3b092e34e23dac48f092234f23d7c99b10911eb62aa8c49092e312a2aac4950922123c62644dd89ba1552086c1a1021a035212ccce504b23202222c569088a149a3cbcbd702da33e23bfc313008d1d6638c88ab070e22c238ac58d151e0a4c0988ad8806f296c01b46db8016005c18b45a98eb216a449946c58db601a2352c57d0e2905860b086a483c7078c36247559af20f721e8c3d11161049e093875481130804425808916051de65a6886e875325e44b9842912f90aee1d482ba8be717cc223476f8b620fd429a4737862a31ca382c3371cf6020a358c8a3116a0b1445246838306340c5e48cfd10ea33ba187c30f01560fac4d8416182c20fac39b43e18d620f844c784231315188661a84951a9d05a623081688beb05743414519854217d2053c0a71c950f6628c83d889a7134c38244b7896e1882224c5b108911d9e05888ae81f7165407d401383a6004a388c5a713d9191e56881690c8d1ac635889848a9729d42a58a868dcb1d9c18bc3170edd1b6e0cc81a10db518c6372863107161c423bac1710a2d1c4637287110c61152e1c587ee835b06b42a54517993605bc5dc446f817200f2147c46f051d097e23e85171ec90426084825d04b6097a084c10904c20994603435f8afa0d7a1ecc31907b105661fa87cc8127056404946418c822f3a193cd8b06fe134c1934751877a1d4206cc56f1cf603623b9c6cd1b1506b60b881ac8ee31d441d88d448ea3351c1d58d508e9f1d3c3a8476f81aa0e0a3b3c02301aa1fb23afc1931b211b562d58e308013002436a475d990a19d23acca2d0ce91d463a8875f08461d623a9c1c5087a37aa3a5c95112b20b0c414473f8582202206cc37f06fa03647d647398336064c0bd42b385060a1415986ad033d1cde3d782c1059e1ed2392ca1314220e144fe46f18e42)) (q (ReplayFast.packedGroup 6 0xc0cf4459800611641004531836e14c22aace7b1f5a40b229ac22b1b3912a60a08ba683c712a40f1411d823a2fb205bc003038602dc35e451782d62a843ea876d0f3913de6bf877289e300140ec427584ea001413943d3800a38e21b8c7a905a21d8a181c0131f1d0b866ed820885bb070c153419d8f1606563b081190ef9000e2c18595162e13c40ca800317ea36d2001cb17000616442c18370832b06540ce817f00060c0c17082dd09ee2b041e985a90a0a0e4454e849515ed13de18184f715690f4e2c183d2860713c431d8b16800713c458b85170606000c6ed44f189e2081c28bc4f7156e123c55c44f7892a126c5bf44f18b2a160c6da895b002618f21e0c35d078112e61c186308357158c2b281aa89230f2c77f442d87e60ce2137c5af1cb909a64f889eb0f8a0fac7e941f1800a376a0b8c0d506fd05a61158792800b09bc00287b88133089c4df4027841607c2002c03b1b12000e1378005083615b401383bd0006156c04c4003840e10b42128ba304d2320c07e8027000a0ef420d824f09e22f3467c80e5000502660b884f7110d00161038027000a05a404c84971a210266013816d0131001625c802702d2001404cc49717bd001629a842504d2093c014842d1762354c6b48c9101ca0d7407e80051a8604fc03e8d6501320cac2e781271a7d10b624b802682d31244013c26f0f7209bc0138169040e2f8a0b4c26f004e355413780271a2a05b42aa826907ae03f429a824f01ca001409f8d670656350402181690859009e13780270a2e05b4103857c8a2f09bc2478d12804f09bc2c58207179e1554013826907ae03f429a8425049e1904002813f1a120cac6758043023e145a2c5c2070aaa009c134826f07ae080c2be85fd091e31d22bec48f17c115561378425174a09a41eb8207171600a40b685fd04062e4229ac63b0971145e1018c6e89e313c40b8816d17b913c65e6816f1a1912e613787b889472cb4680421d845a080c10e417b838605ea22dcbd102da3362216c20318ed1096152801e881300cc026862b0803004c038409786ba025a1eccbed087e215a016c02d004e2e3a173c2e713550f1e1508486878702c401041978086065a08dc6bb0ad50016012811b0bc2177c2e885c900090f066c4800d001e2862124cb451b2a0922095c4d102550c5e212875e8033006418b43bb80261c02076c01301d906e621481b8810f013c04340a5852a02920afc15f16c10e8e2688400871f11843ee40fb894603ea1a0c2e106810a3e7af828e871b1024330431780160c5a0b3cea102cd0dde21b837686a310ec2b643438b6207247c143118b62116a0dcc1b907d60f1a173c9a7070a26a216cc3bd075630fa169c2d311de22d4166881c857f1dd428b816d177d0a26009807484a310ac4f5424784562fba10cc22b00262fba0ffc41b06d610b20a2c78d0f161e3c3ca8761028a1e0a0f5c2a5045907465008a07138606c442d41c7838e30dc2498c1e838f12542508d1e835f378459184b8832f009407281271cc505f6114801e80a7076c1288cb5009e014c51041278b76189204dc3f3147d01be2c2858d066901ae21b818280271f8400940458786091a009c06b024e004c07980df00de3bbc04d8bc318fe313c657804502ae080c64f8c6702d301ec01480fd02da16e477d415799a21254602409b80d6004c079809b091e31f204dc09b01be058c101848f18ca055c64e4163891e04220abc2ab0052230204dc48f178101be00981a300db0b64655406b802601ac7778b1f16a6068c3da406b80d6004c036806f0136334410181098936300a04dc0f101ee026c07980df091e32ec10181628137075477a809116ed01ae0098a1500d633445a9815680d703cc009806b091e2f0a035c01301be05a404d8c6718ba316426f834300d6317c631801318b203cc115816d0212124c438835d18b5026e00980df024e01ec2478caf189e0114014809b023e173c2dd8311078203fc1d08cc282d332ec2478cb882af125c2478cd282571afc6f64127824e11f41108e5e824f01bc03681d1002603cc07b80f101be08847718e7b09e2008c093812b1e12055c77887bd0e9a058e24a8bb317f60e3c5fe415781e6049c104412b824e01bc0e8806d01ee03c407982211dc613c40118e5f0e6e11ec00d8ae304323b940ed801304560a240cf84590cd6058c0ab80730bd609dc3d78b07066a04ac05589b1061e05a4663412780de074403680f701e2088477184f1004639ec3038e5f0e6e006c5718e390406298c7be81268257071c64d412783b6074400980f301e201b403781090f5e049c1988dfb0dea05f2093c36d0ef23f6c64d4105820a3c9c402410582223da2009c227002504060d78df480271344009408f84561efa009c0f30212041414a808f0a66040428183af13aa2c8c6f080f701e60884037806d15c603c4223844d071a067c0098eef06ba35ac54182e71ea21b1409381ff14c9004e14a89d5075e111c1c6819f089a378411085ad06d21a240098181075e1552082c08f02020ebc079822100de01b45718183020a0db43f6858a820b03cc037808f052a04046c4836b164603c4777838301ee01b40c183af13aa37845718197020a13c45a288010b7e1fa415f81810fae191c095419781e601bc0478295020236241b58b2301e23bbc1c1806d15c6) (q (ReplayFast.packedGroup 6 0xa262d88a4c84d73d24171411b8236232a0fcc51107e613447a8804d004505c62688170835316c4533419fa05a08620c1c4ed026904de26684c909962dec7b5410d9f5a1392045c1bb009101c63fd85bb011604dc0cf40698a26378432f40498b3e0de461540478dda23fa01ac069040e01a46fd81f9060a0cb41988013006a1344144804703060dac2998b2304d6298c773803300e2308c17c80490db6299443d834d1dfe1d740d4404780d20a2401a8047021a0c141988dc303f2004c0198c23040608b459185f0821b07e4135404783f20a24034826b09a200d40fc8307021a0c14196828904e6011c00985bd19f2123c67b428f955a0a3a144cddb00d104360348e3900d207e4182833104da14ca023c04706fe13ac276810c80d301a40fcc305066207e41968013006a01c4024887b075507e66e1801e835333d4009863119be152a034c305065a0cc4009803500e2012402580690a6613442818b2300c20be443d839f091a0604506900703f206a2034c305002600d40388049065a0cc42998d8900d22c8c14483ab83023dd21cfcd05092a304217ccb2305f10e5e1a48046851316c4579845f0a0d094e63c825d04a62fca03ac40100e900ce0198dfd00960a2217acba709520bd21c6c48707210cfe1ad858a864b33242478cca863f0f1c09886a70147028c7c7431d8fca177218dc3ab077a357a16ec9ef10ae109c4fa42cd86560c02163cccf09363002157c3a104e90a1666d884684670e5c11941f983f208b2141c369101d09ae0e784d684930f8c29942418bd2396a10ac1291e8107562b18565034906161d08f31030906ae0d58a08833b23ec46f81211c05046e3c0829b116d042e00a839e820f229c47f82cf11bd034e082819c80a30c94028813301a503be268810b1eaa131c1c685c90a6e1d5c1e6840e80e717ec039880b058e232a039c2cd0e7d00f6113826b054e0a0c01e8073001e041c0ec80ef041101ce135803d09b213b429082a7050214a437480730b4e007c14a81d50fb215140d2856b0d9a106c115833b14c22b7427a8d310cf900f613584ed054e0a0411085a700e6007c0ea82030b5a0814246803d02361f642a286cf08223dba08dc01d04820802039c26b0b4e14a41538073050a09ac115829509da07546c38301001e01bc3ec8545034a1b347d4841b1f3901ce1358ddb09da046c0c7819b00e601141578fa90353365c104411b85020a0c142826b1bb6007c077811b034a08247db833e823713b40ea85870ac6150c2a286bb0236092c18a800f003a1ecc1b58d8882f7360c25e413589a21b0205bc0b70a52078205bc0b71d1e08142d38dad016e3af47bf85050a02092474384411d1e056c2a284d1087e05ec71e81e10b060cfc00f86d10d8210441d6833b026902de05b81e0826b2b740d440b7826a023405b852909a2140421f81830fb6158c2c186d10d8206a43f0802083531cf46a584991a3504d60468207163d037619d88f0816f10fc0c085290a42169c6d684d10a02141409a82a705ba02dc36884d51e762c4c18d82271c0e03747798214816f14a428085a71b5a148479d850509a204d416e82a7034a06a42b1831d063e089c10f8e0701ba165405b8754826b3cec09a851d1b2a13547bf81a50d2a0a4a01fc03f09b90e6e01f85ee831b00fc0c6437d807e171219fc5ad0e2105be65b8ccf09be3332069c5cf196900fe1cd868b06fa034c01f816f00722c6a069c0d3082612841cd868b007e05bc22a84511b2e1a7c1d98403065a1a8c09f83ed0c8a35bc30f833f0d25104e2f0816e87370e6c1be803e88072cc40b7439b82de2e0c6b786230c4a1a4a0b7c16f06fb126434c41fd8c522b220b7c69b007e07f41be869b0d3e05bc2f2845708a61154228839b05fe401c43c86a9111a222c1a38a7908250e6e22b845308a221644308a3b10bd0df62f2869906fa18ec24d869c86fb115c228839b06fa21e40b6859c86fb0d742fe840306260df427e84d109d61b32201c45508a2100a1cdc45308aa10c41cd83991496222408987f08737115c229887709ce28da0fec1830bca115c229845508a218e41ae8437087a0bfc37c8a4314ba2cd40fe839b0efd1896316833e8bfb1a3424b86988bcb37ec35084950d391786103869c800709d413b82a10005177e3798390895b144c23344778b623d6a1adc5871502362a1a8c0250bf90b060dd8ffe857f186c80041cb89822432057c013015d01e603c87ab052e1e8203cc29d05362522037c3510a0a2de41a884d1087e10ec0e585ab198a1404598863b1b0e003400787d9095a112477f8af300de1f4c2578477031e064c03c835b0da231cc19a8695079e0afc402880910160b0463c44ad86a214a4579411b9d1a12b408d4197997a32cc0cb8cb082f306642ad4003800605e2037c00300dd102e001840a8013000c0044579800615e2022c00300890936001824c873b000c1ce4089800602221c6c0030719173e0018a208b93000c3304073800601ca2ddc0031a4912ce00184b28b5b000c65f4599800628c2257c003095d0d5600183548b2b000c5a845918006251a2c5c003154d16260018a7a8b07000c537457d80061792077c00301dd156e00185888823000c208433580060cd229bc0030a6d13a600184e888bf000c22f445d800611720d4c0030351069600181a4833f) (ReplayFast.packedGroup 6 0x376c71e824f0456029401d8203039e088411380df05ea0cac4b1816d1016200c40885a301920a3c1368a63103a092c0cb8bd719f217fc0038cba832f0ee40cb428f851e0d46403829b19322e545de8c6106a231ea0b6c30701fa004c0f8879702da0ee609e8168874b32dc0d68b470ec10c1e24c84931aa5033e1b78e81023a033c49d4303803e3f1a17ccb8512b10bc6481878705d3044c407411b90860b1408d42ab90f606020cbcc990ab2065a025c04b00ae0ce2154c48f1871092e5d68b3b173d07e624b8c3a835f0c0c1d2824a82d3123c5d540f582d20a047e282e909ca03d4116416985020bbc17883b881fb348407e849b183d03f669180fd190e09b4276820708b62f44014820318e217541548eed049503f61038bd1040631c466c8255055603f42e9406f866e1c82019c3d30066250c29940339c721414103803b1b0e004c2eb8c2307a6250c0b4806f040600cc7778dfb039e2c8c281806105f207e4246821d035e0d3480783070eba06043eb84b91a9101be10180330076361c009894307a6073c6e1806f02d22c8c0e0821c80df37ec03789431daa370c1e48ddf0a0d0a663ca82cf0ef9091655f8b4504890996456878b053a239212cc25904aa099214bc297104e1d8c14d8822852f0a643b482970ec90a6614e8299106d07de0fb85f083230054006807482db2ef40b68c98825b06440d0812d0f810afe23882be87db0fd47ac43d787ae24741f682a50b660fe42c788f487f31c9c1eb80a5043e227c0c08dcd09790fb61f68727014a0fe410f889f080224847f089028803130c48183771236107c25d8e4087f324741ebc3d71ab20fb6409878b022222b21edc3f50d9211d21ebc5b712050f3e0028208879b03b473283f90ac10f265aa803485d30a041dc42bf85de073214fc0b7203223c20e0c5b507ea13bc27282a1165502a6054836a833709b475f41698336064c2ad40f98452029648f879300d2045c45940698382247c0528069126205a407c881b0f26403c76188ec80d305a407c881b014a01a4395829f11da167c1e488db0a760f3417482950a260f3c27d82be85d3029429d829f11da167c034872b0f2606d417486130c92157c27d82a105110f3e2d8852e879b029448f84231212142c49643c9853e03e440d8069079105a607c881b014a01a40b488ed058a236c0e083c9865a08b20e0c0a502d223b448f88c7038224c473f8696838303e440d815911f905a607c900f1035029649a80a5103603e648f81130f2502967f0890880d301a411388ec80d3247c03483cd126101a603483cf103501a60b483c9053a22cc1728069118e0a541f58461036e070405289351e86196c30d80b11ff603e471d8013058a0fdc7a488da87930f5c214842b083a0f221ebc51502d10f3e0898168879b247c2d881691212391c089881a80d30b940b48295053a231c45985131d0a24d40348429123d01a62308e7f05ca0c94701829d118e0b14459806911b50f2649a881b0bea24b21e3c49b092a354a0efc00b002a077c2334375898216841ba43bb9c061f7a181c483048608020e1c43108e50656214887c820b04140ca419d89ee31ca0bfc1c302ba05fa076cb651e3a394206cc22b044e036440d816911da03b449a82d11d86247a076c8ed1036247c73f8e13022e3e9452b88b281b302d4113841b070a036421a83bb01da23d43c2819d1fe2045c2a28a3d114d03b605a822700260c0c72983c707c603b448683eb0f110f1e11583b51022243447187891c32045c52d88d111563ce445f43bb8b42089c4aa818108d2194c327865b0c8618dc30d83c907760f1c4868911121e0ef43c443c9901a23e447a8785077a23da1e3c0d1044e004c72983bb0792134418583c6879323943c188e9077a239a1e3c735078e235c46a88d3077a1e021e3c5450a9a1c421ddc80b0ec2296c14a829d14c6201206cc2270836111c06c83bb078e0d1c50543c7922e204448688e30f120b4476143bb96de067206cc5a1044e25540c084690ca6196c321861b07760d1c06c43bb922e160440840d9816a089c06c89630d6a0c241dd858d0b0e394c7c7841907420f6c14988dd1c7e0f221e1c6591d5a08321dec3170ae608521d9ca7d066d065e5e281971735099613283d6857f157c15f8676800f009409e816d1b1a17342e585e30ba2001a1d6cc9d073f123c64f421587ce08520bcc19102f1042e005810a8033005c00c437f89a211120b0c24f02c10d4e14a83ce861711f439b40d9868e0362180cc0909263052128c30106a609440ae841b06150946128880e86a7118408e871b09961adc4fa842913d50c064f7841d13d504ce2ba8668825f004c0688e43025e04cc051403f89f6166c180803e865b056c11b866c8603142429642c78b82378a008c39f060200441fa90070ede16c42248ff702b2378459189f9075a112c268850d0816063c6c4841900160d4c57e401186fe0c041cf8dfb07662c8c4fc83ad1b1201841968011188e089c1e1901d089a1de418f88bd058d0ece166837f073e1b0c1d986dd00c2311c8168d9c8767140c1b38c4712f636721bfc30106fe0fd41d9437f86020eb4196837e87670e7c6fd83e314c61704310844d0886403c56b8de302e61c3c45e43ab9b8236721cfc7871206045c454437f85ea1e1a1bcc11d205a1c6a171cdcd1b91)))) (q (q (ReplayFast.packedGroup 6 0x9a005c03b0442002480e820900ca004c15081e51f8a002c00b8d87067214a4126827480130194004822b014a000402682270026394c71e84d100461534246402394d22372004c03b04120a5403280130442089c7c78e531c7a134423d802303920c0c58e8459017e1aac2878ab114c23d8c2f68009090216640b3804b828a230c46f880d11fe06c447c40238046004c1138f8f1ca638f4000822b09a20294025805917de315c0c083af0e9616a452c849501b2358202cc22b014a13440688395033a2b7404083af16dd012e000822b0095008e000822b09a2008c025cd9d11e203441854023845602941048295002608841138f8f1ca638f4000804b0046013601384df092a305a025c3e3000208ac2688ef102860dac10780d9136e1e42011c001045613440fd85290a561ab4025840d07e6004c2688275015e08f415886c70046104402c404b81a21b3428d8382807700ec23d80650026089c7c78e531c7a13440258267009a3d8c11580a5000238544788d731cde2dba026c22b0026029423d84d11f1e099c1138e531c7a00040268e151ae6298c5b7404d89a2298c026831500e901364bd80748097082401d847b002608841138f8f1ca638f4000822b01be4074252902d009607246ce8627066e0ce417f827714c60cd403a828b03c608dc11784b70152036402640758b5208ac05280011b3a22fc52c80d902dd012e22c8c2f0af900ee00984d100760c7c0328221044e394c71e8209091a12d411580a514c60004268848d135a050c2a684b104ee237419a8d7314c222fa01dc01304423e3c000822b01be407404381e71b622c7435580150412086c73e86270076012a032c0650026394c2a4848308fa08841138f8f1c7a134410484591de207243ab836b14d207fc7ed8c1309363432032c47d002608842418e530a9208247c7845903923bc471e84d114d2140c13a8f550be5018e000822b13ce0e144f24043857a0adc1368a34805f144c0858f5f0026407409684868027010c0098e250fc200bc02d822b00ca02943c288df0b4606dc17686150bce018c45d82490a61018e3f0802f0dba010c3f0802f00c501961448e1480c728d418840438002004c3f0802f0dba067c20480431c4a09dc517404d8fbe23aa023c22b0149010e3f0802f0a66000410c813f00263f647ef87e1005e1b74342819f11e2019465688f4805f03cc1258013005e049c0238e2d081204fc1b68fdf032203dc07887e10a3e149419a81d5095e117c20282570aa21d9c6e883f1159628241358042808f00bc09f80131c4a3f7c0238127009a3f640c8822101e21f8470a8a2f0a3e1494764823b095e0fdc6398c8a809b004c4788013027e3f7c02387e1000208ac05288f5082a137c612402f800200bc5308218805f092c0098fdf027e00bc023c12714920db2017c0131c4a04fc3f0804d00c6002c0098e2501a21f84193834703f229843f08013005e2b74192402f80262b2c25387e1169e2b7470a8a2f11f6237c1358047005e380a026c075009a07e6591902c827f004c1824127860a0da2032c49107960192031c0131b2a38541db88f4808716441388b0b00770cd413b4035892a0c02013c13f03f2091c01384ef1bb5009e1238035174233dc1038bcb01ca094c0fc80271ba6093c01d8d050e0e1c2437e831d06720c4c1f287028077091c01a8ba119ee0394012803b1b122c6c674804300c6171c2e581270ba233c4338835d1a15009e1038bcb19ee091c01a8ba104a6080c116802718d907e668881f103f1094e09f8601027e093c12380351742009406f820318da153c77b424f848e00d40f88c9d027a2e82125c01311e1091e67084991a2107e624c8ce0827f305424d8d1080ef0b2c57f84ef1c7208ac03b85d7066207e405d813f041107e61158107035a2eda0fbc1bd1d3619ea08ec11d020d073e0838d6d023906b603b89010edd06a61df8b7482ab23ac0aa88e8820f041c0d487f5186d06a624a82a8820f041c0e78ddb0351041e0d68223045233e40fb84ef1bb61c14262810683ef38e40e7c4ef035b07c400341a9893203f20cbcbd5091e2f5a0b6c91d121a0e1c393416984a6096c130825517e104fe2ae86808247406c4b2407380e6265a00ec01d001a07da064c123024a170a04bc247000100b625182550ae20962000c02d0836025c00082270f0a23c409e8f9b087a19e2016c001012e016c01687eb13c500b605a802c812f025c064813f092a2e3a09fc001060e18ec07e40c99756025e0008307060a03f2032cf1f07ee0d240d4402d91e200060008007860e03f2000c001016a29f2000c3c70192004c003802d0442037c61c8bb5171e00042e385cb0ba23c3c3388c2d186a0d741e08c3101fe019461480430b722fac0e980971b1e07e4276897a80cb2e3c16682bb186500060098b8f01be01940008043027e30a41958c3281932c7c003c0131f1e394c18380fd1bb638f40f88203044e001c0d683a510161d8440982f501921d442b682af07de16a2064c26d08720d42003c0131ca60c1c07e8ddb1c7a080c113841b000e1e0c3b080c904da0adc3c082c31ec638dc3c840c980260c1c07e81f11bb609cc1178e531c7a001c3b08797044e1e0c6fd835d0406037c0b48a6300021e542e382d10c1617e46358ddd19d9001e18380fd002607c46fd835d1ca6) (q (ReplayFast.packedGroup 6 0xa40058295044e00244858787101e23840888a5b11520f8c1d74009800208ac009802f1b3a089c00480ad11e2029401488eb0f22206449985a3022222c47dc8019103202541028f8b02562362017c0b5001100a60048065044e00242a980b50456004c005829500023674361828507e604ba004c00b0012034a009c0471ec600bc01a802908ee004c3e888650226281a009c029006a00bc0e4800b044e0a540008013045602d41108fc7163a24f405f85b114c22ac42f6863f20360e741f1841b007a3e847cf86150c3218442f3860f1b6e012c26f806300ce1f2c3e38d7d0f91019e08989ff02520742031c03d1f42002c14a800110be216c3b5885d10420e4c3328e5b041a37945ec404b80160a5401780290c7e406c01e8fa11f3e1864307880d05a20f3447c403d844e1edc4e18113109100a601780290f0e16c45b582e9120500a601a89f5006a00f404c800b052a1e1c4f486910c3218446db80290162018a014c60f13de14e43c381b705aa002c14a80010026037c16e880f0c9612140a586e706e6025401480ff031a033c092811e807b00bc01a800b044e0c0c343808501a207242d88ab10bda0d0c0bb833e806b00d40178e6f0016089c1818b250b56034436a808506b610fc29181a51f723a8a01ac02f1cde000411583d90f0e044c481402f812e23ec009802f1b82089c01a82f9002600bc7298dc1006a002c01e82951c42186432b804b101e1dac033886516ae1f3a033c0131b821dac761885a8097002c14a8013005e394c6e08035007a08840258f3d00ce0f8c0058227054e291456e406780160a54009802f1b8200d4729803d0096019c79e83e30aa60dbc08887c5010e3afc03a40878aa6089c06f87cb157a1acc076407585f61ad2033c79b009f044c4b4403d8016089c015871d007a149a025c00b0026394c0258067022225bc027895080cf002c3e887b1009f37cc01ec03d0d59012e025896f02221f42025c14900160a5471086110c1218643078227054e09e40098dc11ca6012c4b2879b16ae044c4b587c3084214f41fe8da107d208ca025c11902221f1a01ac02f0016002600483ce805f00bc0058227052a000405a804e805f02d44f84017802602ca005c227001602c405a80351549002e01a8013010e005c00982211f1e00d4005802f071a0b8433f402f802e00d4170806300160db420d8013006a012c19d83e300431e6452d86d2802f00d400b809101a5005e0058075006a023c00b8221009600041158021204200bc0338c8d1f0e0cac1d683251bc2345c1698e5902c1019e00b80131f1e061404d80a28043002c03a8035011e005c009820304423e3c43d80a1014632341b5841b0042012c000822b0f321b4c0b48a5b00ce261a051c0131f1e012c000822b0742018c3cc86d3071e296c20d87ef0eb902860098f8f01421bca00bc0131f1e0e442ef838d002e02860108013005e181c1108e5300960e84050836b1d7e111c51a84188143181c0098ef10fd21bdc1ae8336802f00bc0e9822101a20c2c2aa8b3d002e06ba047c013006a021e025800104560eac5524035810e00d4000804b0a69018e0098020806b02d401a80098406002201ac013016a394c043806300ea012c01a83251bc20af471e830f075900d600980b507c6023c59980a102ae042401a80008143004c729804b008602841cf82528143000411580a0811f004c05a8e5300960004115808f00863fec1d680a1815621144d883851fde11fc0ca8a5a811f02d4104408780c601d4005809101a2012c04380b5011d024600980b11b81021e025822b0ef211340b780a480c701d4005806301220894043802f12f5024603180d10096004c45e80b50e26023e6e884d1033a140c29986dd065640b2031c04b000214d400980b504423e3c11588bf044a00bc35586f3085a0cdc155822f04720bfc3638b3300c616a446e83ba80c70004047809100c621344e983a7133d018e000822b070a018c42983a7134902464e889e5134621444ef8939055a04a4080860c810f088411d407594c60784069406988fe240a005c0650015013e12882688017012c009800b1b82025a005c00b00123a8a005c01309a2394c7c7804b009e38545178f53005e38f44bd800a809f004c1018e5304560294000804f03c237b46b98a630a4d013e00982031ca608ac05280011ae6008406b80430055012e0258f630c76012c1038f630096374c0098b1d019a032c0278e15145e075c28c404f80263d8c02787871206044c0108856809f3d8c11580a50096004c1018b1d0196394c0278dd3000239bc80d8257057a035c6b9404f8026081c7e3404d9bfe12ac18c87708097012c0e480130b6217b4110804d163a013c04381ed001206aa026cf6300c9012e113804d1ec6012c032c0b511e1012e7b18ab100262c7470a88f1017e39bc31f901b009501663b0875307a901362898f5f00260a3414881310206028a01dc5af0e19006e00d8b8d009a07c46ed803b09de01a2026c02709262e7201dcb9f004e137c5d1403589be011a00dc495004d002e000822b10c6006c21c85eb0d56270411787250c160b9a004c0131ca638f4032803b0012002c0098221050e4074268897b066e08241158e4d203a089c0008023006a0de47ed80bd1d1207542b4403581420da42ae836d081a02445b84023806a) (ReplayFast.packedGroup 6 0x360118223191a0822005caff0016032c083400b800a3a744f140058b5e35b402688f1000a00441f18dc302490016114826f00160a9c2d7800d00220f8c52f80b7000a2d7c7338045016e0f8c5af8d950301011600883e3061a11e4225400d80220f8c00582a70b5e297c0228023041216b4100800d11e23624005801107c60072022c00b02fa002c0f8801107c6037200cc45f0006141a008c0190022203c0e28f1311e10066114800b052a23844838aff012a08d2008c51704522384005829511e204940348906801708a447886af00a21e1c02281ad00ee255402d88e1002202b400c8241001500460288787008a06b403b895500b6238457f8107002238841c38615142e179c1f48e5a80231e1c02281ad00ee008c0028011050604442778978808b23c4008804506762bfc527405189de1f9a002caff000900ee0118bc1092a2eca01cc5af0e8d00160118d8f041208a401c8005007600341ab82a70b5e0d542598a5e807713c401ccdfb0072020c09b83df066e241408e4039832200ea015c0c301d5008e011826f032202ac2d784e51f9e00c4114801f09de1b742568f7706a6008c02d81a30065008e01c8023067616bc78b80610992131c3f1802b0f9a3a8a015c1cf01763a8a011c02300560ecc478402b807200ac2198aff0046013605a81068057008c01585af039d00ae6ec85b503e61624208809700a239da011cdd900da16d40f9802307ea0fc422e402380720cdc026806d040a3a741038dd9056608a405c802301ae0e8c015404d80da16d427284bf00a60b7c1028e9d03e6376401c82950566076c02680f5066e0ae411480d7066e01bc44d8a6d11bd01b6114805315fe041c1f18295056602ec067403994fa02ec01c805300830a840694039807229f4102836300a607c414a82b304520a9c03084c90452131c05183e30fc6376411185af164e35b4083806d019e010419183a311ba061a036c3e3200e033a029c053059616bc1378dd909de081403680830e0a39ec59383f70aae3c6c20b406d89de1b64069405385960fd459883f50106014c2778ea280a716bc80d8e7700a6043202fc087042202ec104405d9672021a019c03300d9015e06c80908067015c019816302ad015e5cc848f172d0096012805d013d01160088082805b130c06282db037a3cdc0a180e90c9e196c02e805f1b6e372c32c807b008a01fc0168926808b0e6c1be81dd019217da016c0c50292051c1e1401d803e0cea007c0b70b4e159a001c00f14c6003c05b80030b4e001400e84ff1472015c77584250d6e0cdc18a80a1038d000e05b8a39194202dc77586b7001e02dc2b688f108760fdc2d3800509fe0a7c08f8a390a7e295c15281030006134c5f7802c8007085c001402d9fe2265a00ec00f14c6003c05b8a390ada295c29f8541011a32840028d97023e08241098002801f00740468169016e1b7c3a4801d0ada365c1958a39146a07c4007859705de169c1bf827b0c390076007822902d2049c05b8a39146a0bbc2cb80990dbe15042b685a70dc20074038901902090076007822902d2049c05b8a3901321b5c00e82070b4a12542a3401d816e05a436f874907ea00741b483fe803b007405b9019115100760b480b7001e165c2bc8229024e28e404c86d70059003e05b8a391bb2007404680b72032021c0b48a39146a1b7c3a482a701321b5c14a83f507c615b420d853f0a8a3bac2d384ff0166146c6ce80fd001e3754101862f1151003e274800f035207643178744803b021c05b8169147228d436f8749054e14fc00e832b0165007605b8169147228d436f87490ada047c04383f50a8a3bac2d3801d008a13a406d800f03b201ca00ec169016e1b7c3a483f507fe28e451a8087003e0a9c775816d003a0a4c08081a1021204c20b6c169016e28e451a801f0d2a0cda0b4c29f1d4501ce0508072811312c404441679b9a11aa0b0c229024d02de05b850501a5015e2c283ec809b015c0264145820e021a028c05106410466241811881d30e2c0bd80e882870e2c34784bc827f0cbc760413185fe11ba097c1a901f901f605282eb1c6e18642ed8633025e01f40048429005104be48b8429121901f67cc8e371d322f1c0128d2700fa107c0fe8344819f16a4067803714b10436111810c825b04b4600825b182504b6130825d19350006000816c80df0004037412b89a2356a093c00107ad049626881c0823f000415f411989a20e5a028c00100a1042e00081788213000410e40538002014a081c00103d5040626886b881ff000436540f780021d62079c001093903c626886e481bf00043a740d589a2035206cc4d106bd034600086f0819f000423140cd8002133a04ec0010139032e00082b4817f00041ac40bd800213e205ac001176d02ce26883408163000468c40af8002286a056c0010dfd02ae0008c228153000462340a389a22a7a050c0010b79026e26883668133134432e4097800232d204ac001168502462688f50811f00047a24087800208b2042c001039901d6000873080cf0004399406580021c8a031c0010e31012e000870a808f000438f403d89a2123201ac0010e5d00be000872080530004393401980021d0a00bc0010e51004e00086fa801700043a040098e5a00060098001002e0022000c00b0a6a0002005c0910013004c0178af1005e))) (q (ReplayFast.packedGroup 6 0x45407580e7005600ca028c3f300a20d2c189833302320bfc02b404f800a227c3bd804f0226200a027c89f0ef6403c08b800a80932d9430c860f05a210bc29c80490762113a016c03700ca00b444e4047834e245a022c38b004a19bc6e2829504ca16fc1628f4911a5010e2b78144807b13046c2402591c2010c80d88e5004a237a019c0c1013d00964758783000623bc0dc86550bb200dc0238043007a0fac0168899085200cc465853b0b3606d4012867b11c639242b7833d02a9009601b80470f0600cc465804302d60fac00188ef0372009405d803d08ca002c32d864f008a03840cb4045806e000c477859b0066232c16b80470f0606d41cd837d1b5622e409d88e705420fcc1924025831205340a880e9004a050a01ec047006e0e2c01e88ea80871e0c405811311c900ce0028b3911be000c01b8047006623ac1c588e511c205140fa80431f0a02ec41d820909e6066c51a81f1025d010e3c18037008e23ac1c588e50b4211b432786370ca6190c474841d07d6202c22383bd1a920fcc47340338066202c3a988e0807b056446f403391ca044c3c1401d8626013200cc2d105aa1584024803d16c9003e0ad80430411002e007800b00622292005c04f0c32176c0318033003a002c0dd8019031604e4075401980a6003c02788a9114e401c20d85b107ea070c0318033003a186430785db0c22168c005804503760b540018019106a20bc02d837d1c9e0314063833d103e15bc415405b837606240a78153058200940754019801e22a445385b107ea070c00580190226260a00cc04f0c22002c03181bb05aa000c0a5837d018a031c0898989113e00644bf4053801e229c02788a90b620fd40e186190c1e1854321800b008a0b9414a829b0892271414b807912960ef44a6404f8066168c031804505ca000c169900080670114019400b80061ea4005801d114e003c02280630376000c1b89007083612ec099404580b6003a01ac5a30c2e198c25d84e080333a5c076400f915a013c02988a5001e011401b801d1162000c02e803500ce19bc71b82c5003201d202ec045112e003c4588037003a014c45281bf202e196c30d84891b8a013c00186b100330a547c2857b0b0e006451a404f809e2012029c21f008a225a007c8b1083a10a40278053106a20bc4078543001d014e00183a907c202ec0354045809e22c4029841b083a011402e8dcf0a8625dc7f0882e80bb011445880530852013c1d4883506ee0f82029c063006e130c458801d037a199c2478e28809f22c4215804f006e130c0d9801d202e195433185a11dc2123c412404f912e000c10f88a5116206cc01b801d0856405c32d861b16ca22d200ec01d00c600c402788a480a30ed40d08e44809f016c178805b0006014402787a1105a26244c1848501c6014a027c051009e016c0dd8389000601743d483710ec61e7c3d28e3f073214e430c87a30c1e0c5a02ec05b093d013e02d879b009e20a202dc1590245014e1c4849f105a25a44c1897f03620e64094898080a328ec218900712cd00c66e9864d054a000c0188431087a0f6c7514031941a23c2003c331000e016c09f805300a20cbc055800500ba00c410380bb040a042c07880d502e2374c2bf858710ce3e441b0801f008236bc7e4818f025a0af400e8ffd06c9017609f800500a6014419783311ba601741c181931c1e0bcc6e8405d9ba615fc2458dd1016e3baa029c3d300a5016e1fa800c80a70cc458f405180a20cc4003405187ea0052026cec1028901161058004808300dc40c838b009500f6719803f0c210006000805e8077000402e4039800201f201bc001014900ce00087768047000407f40218002034200fc0010161007600080ae802b0004054400d80020282005c0010f4d00160438001800608a4005890100021dbc00085b50016139409280391e7d000600080050046002c006836d06d2005457f806107ba111c042801f080e03ec19b40018016003400083e3003900060028023001a0db420d8369002a111c1a6806109921f8c1698000803b0074165400195fe041c000801500422e245b98e1311c60e1c023400d802a002c002800d088e0d74042803307ba255c0f8806104de0054011820906f601040444033802a026c28180d2801b001400582ff15fe008c1b5803300c2026c281818303b20032019c00500460dac1ee809b03e200cc11f8d76806700141ee802303e20dac57f800c802b0114002800b1bb200dc00a82ff05fa3a740838aff09b6018427783dd059602dc26481d903062d7c1f180f701f205d40198e590076039401e80f2808b00dc137806107ba026c0c1825e806f08a401b804d0073002c00f8dd90a52011419c40379bb2014c01c82a7026a00dc1218e58806f00140298015054e07c474e810715fe03dc01b828104c500de57f80051d3a041c011800100a603dc17b8dd900721d6c264857f054e0144480801503e20a5401b841b1af20a4c077831b092a0b6201bc10715fe03cc01b81170f21014e00a81f1030e001480c801501363d9c01181f104121b8c1b5841b00a20a5474e810715fe03cc01b867280a30f8c78b800b003e0f8c19c8dd9008a0136281809a808b00e4153818303d21c5201ec41b01be05740954015800a008c005836d086e0da457f85af00c22c8400a8191153500460eb81e30079) (q (ReplayFast.packedGroup 5 0xe6419e80ed1236248c1f38cf2803306dc01b801d0226072c00c401d806e00d4488401b806e0e2400d81131219006e2b7833d01da044c48d40178026000c012800100220bc400a8037036e38fc0028025002e28ec2b7833d01da23e200bc025006e00d44794015903a044c49040118002004480d80648023004c0258007822600a2000c003002600040038a22801b044c48e4007804a06dc01b800d053a0a6c0058011017e001c6d28e3e802300940db80370b460e2c2d4846b1b8a193c46e8db700be003c4648e69100d003e11b86ab03320ada006c025036e00dc7cf86190cae015c003c009037200a2000c015004a000c0098037000e003400b83d10ce602ec00084890c2a18443028db700be20ec762820902be08bc11b858703ae008c46281db04f900060ad854d1ece0a540008afa801b001c0018013006e00340c083eb124200a4545804500763faa006c0250026005400681450176001c0018235052a0a7400587390022003c08d851303be006c1088328803702ec01b820903ae14640538093069e0cf41ba8055122e00cc46840118026009414e800b000602f419680cc801b001c00a80250006004c01b838b003e002405e842907d60b3c0ad8a5b001615342a48295019a00067be865100220002003c0250006004c01b801d000e0e2c0048ec30051001e00e800d0042005400380510301001e00a8037003a008405d8017004e020426f8007179a039400d401d806e009400981b71c7e18543218015000600ac0168f9915b62b8431a8039008600740268347124a0c241e2892a8073027401b80251f3206dc01c8e3e805b00ac0b58003002606040908037004a06dc71f801d005a24cc00b8039806a244a016c037036e38fc30c86570b4611b401c802903ee2432015c0130282009401b81b71c7e18642ed816b1f32005c015891c802b00940018037002a0164005890700ca242c0298e69117a203c01681730b8238da016c013065a2fdc66d802c80bf07bc0fa8dcb009d01660098025053a014e00a8003058d00b600a802d120d012610f804e8027016401b801300921e441c580030f2a014c3b0805d96b6087c6e6804e80a70164024821f009e1e1c0298e8a80b3009401b801300921e441c5805900061e541ea82991cd21d843c380bb0f1610a433782e3052a013c007c1f5001d016600180490f2200dc009838b004a38dc0b28794809300c401b80030f2a166c009802503761e1c02c900120361d8402e878f00921e2a02ec037002610c451d83810f11016601280030f2a0b4402c405b8b52059a02bc5a91b91014e01b80130f22106c1714033858a3712015c13d021e) (ReplayFast.packedGroup 4 0x410f804f001a00dc004859b000e004c002808f0006002c807804b0082016a005c00b0002004c08b8160801b00240038005001e00040018819201e087c4fd82a3052a00440068906802300dc02784c3118a002c2cd88d90c060b24118827f124a0fcc12284bb1905003605d85928013000c00080051266003401b800905c60122006c003083600144998007103a00040bf892f083a2482003c003000e0014004803712660e2c2d0816b0026023c000821f00b6013a003c013000e001401b800d071624740898012801b004c0028001001a017401b400f800200c400780010006008401b88fb005e23fc02e880c801f00048078998800b00c4000c0010b6200140ac8e4711e100160088025000600dc002801505a623740fa800f002e20744218945008d005e00a800305a6237400281f5001e00440098025036e00dc168880705363e7c3f980351021005617880050022000400980250006005400b880d006e06dc71f86170cc6186430786150c8618442d885a305aa0fd480381c30836204c40b85390116158401f8019071220442b78399067a0fec40a4019806e00f427188110aee0e6410a8814802f004c0018025000200441788015006e06dc71f80050b62005c1fa90070386106c00d80190ade))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21682 : (runProg 6 (evenMask 217) (s21682,get4 s21682 0) p21682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h50 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u51 := (R u50 (R u49 Z2509 49) 50)
  have u53 := (R u50 (R u49 Z2510 49) 50)
  have u57 := (R u50 (R u49 Z2511 49) 50)
  have u33 := (R u50 (R u49 Z2512 49) 50)
  have u17 := (R u50 (R u49 Z2513 49) 50)
  have u114 := (R u50 Z2541 50)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5055 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1075,(R (R Z5769 u36 36) u106 106),Z1075,Z1075⟩,⟨Z2326,Z7234,Z2326,Z2326⟩,Z3557⟩,⟨⟨(R u1 Z213 1),(R Z5173 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,Z6062,Z1369,Z1369⟩,⟨(R u113 Z2533 113),(R Z7578 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5277 u20 20) u38 38) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z6496 u94 94),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u124 Z2992 124),(R Z7722 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4743 u76 76)⟩,⟨⟨(R Z721 u94 94),(R Z5566 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z2027 u104 104),(R (R Z6704 u116 116) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3251 127),(R (R (R Z4925 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5092 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5797 u38 38) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2352,Z7251,Z2352,Z2352⟩,Z3644⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5222 u20 20) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u124 Z1424 124),(R Z6192 u94 94),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u50 (R u49 Z2551 49) 50),(R Z7642 u94 94),(R u50 (R u49 Z2551 49) 50),(R u50 (R u49 Z2551 49) 50)⟩,(R Z4152 u36 36)⟩,⟨⟨Z512,(R (R (R Z5297 u20 20) u84 84) u106 106),Z512,Z512⟩,⟨Z1812,(R Z6564 u118 118),Z1812,Z1812⟩,⟨(R u124 Z3101 124),(R (R Z7752 u104 104) u118 118),(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R (R (R Z4774 u20 20) u36 36) u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z5656 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2133 u106 106),(R (R Z6836 u94 94) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3272 63),(R (R Z4972 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5131 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1273,Z5825,Z1273,Z1273⟩,⟨Z2394,(R Z7284 u116 116),Z2394,Z2394⟩,Z3718⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1501,Z6242,Z1501,Z1501⟩,⟨(R u63 Z2814 63),(R Z7675 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R (R Z4216 u20 20) u36 36) u84 84)⟩,⟨⟨(R u10 Z581 10),(R Z5489 u106 106),(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6620 u116 116),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z3152 127),(R Z7796 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4870 u38 38)⟩,⟨⟨(R u79 Z786 79),(R Z5709 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2189,(R Z6979 u116 116),Z2189,Z2189⟩,Z3324,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5153 u36 36),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u10 Z1305 10),Z5859,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2454,(R Z7427 u104 104),Z2454,Z2454⟩,Z3826⟩,⟨⟨Z354,(R (R (R Z5259 u20 20) u38 38) u84 84),Z354,Z354⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2883 u24 24),(R (R Z7694 u94 94) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4444 u106 106)⟩,⟨⟨(R u79 Z657 79),Z5538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1959,(R Z6664 u116 116),Z1959,Z1959⟩,⟨Z3201,(R Z7843 u116 116),Z3201,Z3201⟩,(R (R (R Z4904 u20 20) u76 76) u84 84)⟩,⟨⟨Z961,Z5740,Z961,Z961⟩,⟨Z2241,(R Z7035 u116 116),Z2241,Z2241⟩,Z3415,(R Z5031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5061 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5774 u36 36),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2331,(R Z7238 u94 94),Z2331,Z2331⟩,Z3589⟩,⟨⟨(R u65 Z232 65),Z5178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z6075 u104 104),Z1381,Z1381⟩,⟨(R u113 Z2538 113),Z7592,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z4032⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5282 u20 20) u38 38) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1765,(R Z6514 u94 94),Z1765,Z1765⟩,⟨Z3018,(R Z7726 u94 94),Z3018,Z3018⟩,(R Z4748 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z5571 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2040,(R Z6712 u118 118),Z2040,Z2040⟩,(R u127 Z3255 127),(R (R (R Z4929 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5105 u36 36),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5802 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2360,(R Z7258 u104 104),Z2360,Z2360⟩,Z3661⟩,⟨⟨(R u86 Z283 86),(R (R (R Z5226 u20 20) u38 38) u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1447,Z6204,Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R Z7649 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z4174⟩,⟨⟨(R u15 Z519 15),(R (R Z5302 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1817,(R Z6575 u104 104),Z1817,Z1817⟩,⟨(R u124 Z3113 124),(R Z7756 u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u79 Z755 79),(R Z5668 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u10 Z2140 10),(R Z6865 u104 104),(R u10 Z2140 10),(R u10 Z2140 10)⟩,(R u127 Z3292 127),(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5138 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,Z5834,Z1285,Z1285⟩,⟨Z2398,(R (R Z7290 u116 116) u118 118),Z2398,Z2398⟩,Z3735⟩,⟨⟨(R u15 Z320 15),(R (R Z5246 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1507,(R Z6282 u116 116),Z1507,Z1507⟩,⟨(R u127 Z2837 127),(R Z7679 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z5514 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1900,(R Z6635 u104 104),Z1900,Z1900⟩,⟨(R u127 Z3163 127),(R Z7823 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4877⟩,⟨⟨(R u79 Z793 79),(R Z5716 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2214,(R Z6987 u94 94),Z2214,Z2214⟩,Z3352,(R (R Z5015 u36 36) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5158 u38 38) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1316,(R Z5988 u94 94),Z1316,Z1316⟩,⟨Z2477,(R Z7434 u94 94),Z2477,Z2477⟩,Z3832⟩,⟨⟨(R Z377 u24 24),(R (R Z5263 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1629,(R Z6452 u94 94),Z1629,Z1629⟩,⟨(R u113 Z2943 113),(R (R Z7702 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4570 u36 36)⟩,⟨⟨Z669,(R (R Z5544 u36 36) u106 106),Z669,Z669⟩,⟨(R (R Z1973 u104 104) u118 118),Z6674,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7849 u116 116) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R Z4910 u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R Z5753 u36 36) u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2249,Z7192,Z2249,Z2249⟩,Z3437,(R (R Z5037 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5065 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1156 88),(R Z5785 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2342,(R Z7243 u94 94),Z2342,Z2342⟩,Z3614⟩,⟨⟨(R u65 Z239 65),Z5187,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,Z6084,Z1392,Z1392⟩,⟨(R u50 (R u49 Z2543 49) 50),(R (R Z7630 u116 116) u118 118),(R u50 (R u49 Z2543 49) 50),(R u50 (R u49 Z2543 49) 50)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u10 Z471 10),(R (R Z5287 u20 20) u84 84),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R (R Z1789 u33 33) u36 36) u51 51),(R Z6543 u104 104),(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R (R Z1789 u33 33) u36 36) u51 51)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4760⟩,⟨⟨(R u79 Z743 79),(R Z5601 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z6792,Z2083,Z2083⟩,(R u127 Z3259 127),(R (R (R Z4933 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5111,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1236,(R Z5811 u38 38),Z1236,Z1236⟩,⟨Z2376,(R Z7272 u104 104),Z2376,Z2376⟩,Z3684⟩,⟨⟨(R u86 Z287 86),(R (R Z5231 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1491,Z6214,Z1491,Z1491⟩,⟨(R u113 Z2739 113),Z7659,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4196 u20 20) u84 84)⟩,⟨⟨(R u79 Z555 79),(R (R Z5307 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1859,(R Z6592 u116 116),Z1859,Z1859⟩,⟨(R u124 Z3120 124),(R Z7760 u116 116),(R u124 Z3120 124),(R u124 Z3120 124)⟩,Z4814⟩,⟨⟨(R u15 Z761 15),(R Z5679 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u10 Z2146 10),(R (R Z6881 u116 116) u118 118),(R u10 Z2146 10),(R u10 Z2146 10)⟩,(R u127 (R u124 Z3296 124) 127),(R (R Z4992 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5144,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1290,(R Z5843 u106 106),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7343 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3759⟩,⟨⟨(R u79 Z335 79),(R (R Z5250 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1516,Z6292,Z1516,Z1516⟩,⟨(R u127 Z2847 127),(R (R Z7685 u116 116) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R u15 Z632 15),(R Z5522 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1907,(R (R Z6643 u104 104) u116 116),Z1907,Z1907⟩,⟨Z3175,(R Z7829 u104 104),Z3175,Z3175⟩,(R Z4885 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5728,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2224,(R Z6994 u104 104),Z2224,Z2224⟩,Z3375,(R (R Z5020 u36 36) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5162 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z6004 u104 104),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2493,(R Z7446 u104 104),Z2493,Z2493⟩,Z3868⟩,⟨⟨(R u88 Z385 88),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1650 88),Z6472,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2953 113),(R (R Z7709 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4652 u106 106)⟩,⟨⟨(R u10 Z690 10),(R Z5551 u38 38),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1978,(R Z6682 u118 118),Z1978,Z1978⟩,(R u63 Z3235 63),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1046 u17 17) u22 22) u53 53),(R (R Z5757 u36 36) u38 38),(R (R (R Z1046 u17 17) u22 22) u53 53),(R (R (R Z1046 u17 17) u22 22) u53 53)⟩,⟨(R u124 Z2274 124),Z7215,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3465,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5069 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1162 88),(R Z5791 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R Z7247 u94 94),Z2347,Z2347⟩,Z3618⟩,⟨⟨(R Z269 u38 38),(R (R Z5211 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1397,Z6170,Z1397,Z1397⟩,⟨(R u50 (R u49 Z2547 49) 50),(R (R Z7636 u94 94) u104 104),(R u50 (R u49 Z2547 49) 50),(R u50 (R u49 Z2547 49) 50)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u10 Z478 10),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1799,(R Z6559 u116 116),Z1799,Z1799⟩,⟨(R u127 Z3061 127),Z7743,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),Z5639,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2121,(R Z6827 u118 118),Z2121,Z2121⟩,Z3264,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5120 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1264,(R Z5819 u106 106),Z1264,Z1264⟩,⟨Z2384,(R (R Z7276 u104 104) u118 118),Z2384,Z2384⟩,Z3696⟩,⟨⟨(R u86 Z292 86),(R (R Z5236 u20 20) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1495 u94 94),(R Z6226 u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2750 u118 118),(R (R Z7670 u104 104) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R (R Z4208 u20 20) u84 84)⟩,⟨⟨(R u10 Z567 10),Z5460,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6604 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z3127 63),(R (R Z7766 u116 116) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4859 u36 36) u38 38)⟩,⟨⟨(R u15 Z765 15),(R Z5692 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u10 Z2152 10),(R Z6971 u94 94),(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z3317,(R Z5004 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5149 u36 36),Z139,Z139⟩,⟨(R u10 Z1298 10),(R Z5849 u106 106),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7423 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3763⟩,⟨⟨(R u79 Z344 79),(R (R Z5254 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2855,(R (R Z7690 u94 94) u104 104),Z2855,Z2855⟩,(R (R Z4244 u20 20) u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z5532 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1922,(R Z6651 u104 104),Z1922,Z1922⟩,⟨Z3195,(R Z7835 u118 118),Z3195,Z3195⟩,Z4894⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5734 u106 106),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z2236,(R Z7024 u116 116),Z2236,Z2236⟩,Z3395,(R (R Z5024 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5168,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1341,Z6027,Z1341,Z1341⟩,⟨(R Z2505 u104 104),(R Z7567 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3880⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5272 u20 20) u36 36) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6484 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2961,(R (R (R Z7716 u94 94) u104 104) u118 118),Z2961,Z2961⟩,Z4694⟩,⟨⟨Z712,(R Z5555 u38 38),Z712,Z712⟩,⟨Z2015,(R Z6692 u116 116),Z2015,Z2015⟩,(R u63 Z3247 63),(R Z4920 u76 76)⟩,⟨⟨(R u86 Z1053 86),(R Z5762 u36 36),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2300,(R Z7227 u94 94),Z2300,Z2300⟩,Z3517,(R Z5048 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5058 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5770 u36 36) u106 106),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2327,(R Z7235 u116 116),Z2327,Z2327⟩,Z3560⟩,⟨⟨(R u65 Z221 65),(R Z5174 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z6064,Z1370,Z1370⟩,⟨(R u113 Z2534 113),(R (R Z7586 u94 94) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1760 u106 106),(R (R Z6507 u94 94) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2995 124),(R Z7723 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5567 u106 106),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z2028 u104 104),(R Z6707 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3252 127),(R (R (R Z4926 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5102,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5798 u38 38) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2354,(R Z7254 u116 116),Z2354,Z2354⟩,Z3645⟩,⟨⟨(R u86 Z276 86),(R (R Z5223 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u124 Z1427 124),Z6194,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2632 113),(R Z7645 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u15 Z513 15),(R (R Z5298 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1813,Z6566,Z1813,Z1813⟩,⟨(R u124 Z3107 124),(R Z7753 u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R (R Z4775 u20 20) u38 38) u84 84)⟩,⟨⟨(R u79 Z752 79),Z5659,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2134 u106 106),(R (R Z6837 u94 94) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3273 63),(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5134,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1274,Z5828,Z1274,Z1274⟩,⟨(R Z2395 u106 106),(R Z7285 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3719⟩,⟨⟨(R u15 Z305 15),(R (R Z5241 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1503,Z6246,Z1503,Z1503⟩,⟨(R u63 Z2815 63),(R Z7676 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R (R Z4218 u20 20) u38 38) u84 84)⟩,⟨⟨Z590,Z5509,Z590,Z590⟩,⟨(R (R (R Z1894 u33 33) u38 38) u53 53),(R Z6624 u118 118),(R (R (R Z1894 u33 33) u38 38) u53 53),(R (R (R Z1894 u33 33) u38 38) u53 53)⟩,⟨(R u127 Z3153 127),(R (R Z7815 u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4872 u38 38)⟩,⟨⟨(R u79 Z787 79),(R (R Z5710 u36 36) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2191,(R Z6980 u118 118),Z2191,Z2191⟩,Z3325,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5154 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1306,Z5863,Z1306,Z1306⟩,⟨Z2465,Z7430,Z2465,Z2465⟩,Z3829⟩,⟨⟨Z357,(R (R Z5260 u20 20) u84 84),Z357,Z357⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6430,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2884 u24 24),(R (R Z7695 u94 94) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R (R Z4554 u36 36) u38 38)⟩,⟨⟨(R u79 Z658 79),Z5539,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1968,(R Z6667 u118 118),Z1968,Z1968⟩,⟨Z3209,(R Z7844 u118 118),Z3209,Z3209⟩,(R Z4907 u76 76)⟩,⟨⟨Z963,Z5747,Z963,Z963⟩,⟨Z2242,(R Z7036 u118 118),Z2242,Z2242⟩,Z3417,(R Z5032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5062 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z5775 u36 36),Z1129,Z1129⟩,⟨Z2338,(R Z7239 u94 94),Z2338,Z2338⟩,Z3591⟩,⟨⟨(R u65 Z233 65),Z5179,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z6076 u104 104),Z1388,Z1388⟩,⟨(R u113 Z2539 113),(R Z7613 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),(R Z6516 u94 94),(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,⟨(R u63 Z3037 63),(R (R Z7727 u94 94) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u15 Z735 15),Z5577,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2050,Z6730,Z2050,Z2050⟩,(R u127 Z3256 127),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5107,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5803 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2361,Z7260,Z2361,Z2361⟩,Z3663⟩,⟨⟨Z284,(R (R Z5227 u20 20) u84 84),Z284,Z284⟩,⟨Z1452,(R Z6207 u104 104),Z1452,Z1452⟩,⟨(R u113 Z2636 113),(R Z7650 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4176⟩,⟨⟨(R u15 Z531 15),(R (R Z5303 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1846,(R Z6576 u104 104),Z1846,Z1846⟩,⟨(R u124 Z3116 124),(R Z7757 u118 118),(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z5669 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u10 Z2143 10),(R (R Z6866 u104 104) u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,(R u127 Z3293 127),(R (R Z4984 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5139 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,(R Z5838 u106 106),Z1286,Z1286⟩,⟨(R Z2399 u106 106),(R Z7291 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3739⟩,⟨⟨(R u79 Z328 79),(R (R Z5247 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1510,(R Z6286 u118 118),Z1510,Z1510⟩,⟨(R u127 Z2840 127),(R Z7680 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R (R Z4226 u20 20) u84 84) u106 106)⟩,⟨⟨(R u15 Z622 15),Z5515,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1901,(R Z6636 u104 104),Z1901,Z1901⟩,⟨(R u127 Z3164 127),(R (R Z7825 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4878⟩,⟨⟨(R u79 Z794 79),(R (R Z5718 u38 38) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2217,(R (R Z6989 u94 94) u116 116),Z2217,Z2217⟩,Z3353,(R (R Z5016 u36 36) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5159 u38 38),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1318,Z5992,Z1318,Z1318⟩,⟨Z2478,(R (R Z7437 u94 94) u104 104),Z2478,Z2478⟩,Z3854⟩,⟨⟨(R Z378 u24 24),(R (R Z5264 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1630 u24 24),Z6456,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2946 113),(R Z7704 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4574 u36 36)⟩,⟨⟨Z671,(R Z5546 u36 36),Z671,Z671⟩,⟨(R (R Z1974 u104 104) u118 118),Z6676,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7852 u116 116) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,(R (R Z4911 u36 36) u76 76)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5754 u36 36) u38 38) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2255,(R Z7195 u104 104),Z2255,Z2255⟩,Z3452,(R (R Z5038 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1158 88),(R Z5787 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R Z7244 u94 94),Z2343,Z2343⟩,Z3615⟩,⟨⟨Z244,Z5189,Z244,Z244⟩,⟨Z1393,(R Z6092 u116 116),Z1393,Z1393⟩,⟨(R u50 (R u49 Z2544 49) 50),(R Z7631 u116 116),(R u50 (R u49 Z2544 49) 50),(R u50 (R u49 Z2544 49) 50)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u10 Z472 10),(R (R Z5288 u20 20) u84 84),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1796,Z6548,Z1796,Z1796⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7731 u94 94) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4761 u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z5632 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,Z6819,Z2084,Z2084⟩,(R u127 Z3260 127),(R (R (R Z4934 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1259 u17 17) u57 57),(R Z5813 u38 38),(R (R Z1259 u17 17) u57 57),(R (R Z1259 u17 17) u57 57)⟩,⟨Z2378,(R Z7273 u104 104),Z2378,Z2378⟩,Z3686⟩,⟨⟨Z288,(R (R Z5232 u20 20) u84 84),Z288,Z288⟩,⟨Z1492,Z6216,Z1492,Z1492⟩,⟨(R u113 Z2743 113),Z7666,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4200 u20 20) u84 84)⟩,⟨⟨(R u79 Z556 79),(R (R Z5309 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6596 u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7761 u118 118),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,Z4825⟩,⟨⟨(R u15 Z762 15),(R Z5680 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u10 Z2149 10),Z6905,(R u10 Z2149 10),(R u10 Z2149 10)⟩,(R u127 (R u124 Z3297 124) 127),(R (R Z4995 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5145,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u10 Z1291 10),(R Z5844 u106 106),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7356,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3760⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1519,Z6310,Z1519,Z1519⟩,⟨(R u127 Z2849 127),(R Z7686 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u15 Z633 15),Z5528,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1911,(R (R Z6644 u104 104) u116 116),Z1911,Z1911⟩,⟨Z3177,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3177,Z3177⟩,(R Z4886 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5731,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2229,(R Z7018 u104 104),Z2229,Z2229⟩,Z3376,(R (R Z5021 u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5164 u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6008,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2501 u104 104),Z7448,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3874⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1655 u94 94),Z6474,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2955 113),(R (R Z7713 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4658 u106 106)⟩,⟨⟨Z691,(R (R Z5552 u38 38) u106 106),Z691,Z691⟩,⟨Z1981,(R Z6684 u118 118),Z1981,Z1981⟩,(R u63 Z3237 63),(R Z4916 u76 76)⟩,⟨⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R Z5758 u36 36) u38 38),(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨(R u124 Z2276 124),(R Z7216 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3467,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5070 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1168,(R Z5792 u38 38),Z1168,Z1168⟩,⟨Z2348,Z7248,Z2348,Z2348⟩,Z3619⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5212 u20 20) u36 36) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1400,Z6184,Z1400,Z1400⟩,⟨(R u50 (R u49 Z2548 49) 50),(R Z7639 u94 94),(R u50 (R u49 Z2548 49) 50),(R u50 (R u49 Z2548 49) 50)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u10 Z480 10),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1800,(R Z6560 u116 116),Z1800,Z1800⟩,⟨(R u127 Z3062 127),(R Z7749 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u79 Z748 79),(R Z5653 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2125,Z6828,Z2125,Z2125⟩,(R u63 Z3266 63),(R (R Z4969 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5127,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1265,(R Z5820 u106 106),Z1265,Z1265⟩,⟨Z2388,(R Z7277 u104 104),Z2388,Z2388⟩,Z3699⟩,⟨⟨(R u86 Z293 86),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1496 u94 94),(R Z6228 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u50 Z2764 50),(R (R Z7671 u104 104) u118 118),(R u50 Z2764 50),(R u50 Z2764 50)⟩,(R (R Z4210 u20 20) u84 84)⟩,⟨⟨Z573,(R (R Z5464 u36 36) u38 38),Z573,Z573⟩,⟨(R (R Z1870 u104 104) u116 116),Z6608,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z3128 63),(R Z7767 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4864 u36 36)⟩,⟨⟨(R u15 Z766 15),Z5704,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u10 Z2154 10),Z6972,(R u10 Z2154 10),(R u10 Z2154 10)⟩,Z3318,(R (R Z5005 u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5150 u36 36) u106 106),Z141,Z141⟩,⟨(R u10 Z1300 10),(R Z5851 u106 106),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7424,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3764⟩,⟨⟨(R u79 Z346 79),(R (R Z5255 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6412,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2859,(R Z7691 u94 94),Z2859,Z2859⟩,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u79 Z647 79),(R Z5533 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1923,Z6656,Z1923,Z1923⟩,⟨Z3196,Z7836,Z3196,Z3196⟩,Z4895⟩,⟨⟨Z917,(R Z5735 u106 106),Z917,Z917⟩,⟨Z2237,Z7027,Z2237,Z2237⟩,Z3397,(R (R Z5025 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5169,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,Z6036,Z1343,Z1343⟩,⟨(R u113 Z2530 113),(R Z7571 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3881⟩,⟨⟨Z406,(R (R (R Z5273 u20 20) u36 36) u84 84),Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6488 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,(R (R Z7717 u94 94) u104 104),Z2965,Z2965⟩,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5556 u38 38),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2022,(R Z6696 u118 118),Z2022,Z2022⟩,(R u127 Z3248 127),(R (R (R Z4922 u20 20) u76 76) u84 84)⟩,⟨⟨(R u86 Z1057 86),(R Z5764 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2316,Z7229,Z2316,Z2316⟩,Z3521,(R Z5050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5059 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5771 u36 36) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2329,(R Z7236 u118 118),Z2329,Z2329⟩,Z3575⟩,⟨⟨(R u65 Z225 65),(R Z5175 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z6068,Z1371,Z1371⟩,⟨(R u113 Z2535 113),(R Z7587 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z4018⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5279 u20 20) u38 38) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6511 u94 94),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u124 Z3004 124),(R (R Z7724 u94 94) u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R Z4745 u76 76)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5568 u106 106),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2038,(R Z6708 u116 116),Z2038,Z2038⟩,(R u127 Z3253 127),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5103,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1218 88),(R (R Z5799 u38 38) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2355,(R Z7255 u118 118),Z2355,Z2355⟩,Z3647⟩,⟨⟨(R u86 Z281 86),(R (R Z5224 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u124 Z1433 124),Z6196,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2633 113),Z7646,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z4168⟩,⟨⟨(R u15 Z517 15),(R (R Z5299 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1814,Z6567,Z1814,Z1814⟩,⟨(R u124 Z3109 124),Z7754,(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R u79 Z753 79),Z5660,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2135,(R Z6838 u94 94),Z2135,Z2135⟩,(R u63 Z3274 63),(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5135,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,Z5829,Z1282,Z1282⟩,⟨(R Z2396 u106 106),Z7286,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3725⟩,⟨⟨(R u15 Z308 15),(R (R Z5243 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R Z6250 u94 94),Z1504,Z1504⟩,⟨(R u63 Z2826 63),Z7677,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R (R Z4220 u20 20) u38 38) u84 84)⟩,⟨⟨Z618,Z5510,Z618,Z618⟩,⟨(R (R (R Z1896 u33 33) u38 38) u53 53),Z6627,(R (R (R Z1896 u33 33) u38 38) u53 53),(R (R (R Z1896 u33 33) u38 38) u53 53)⟩,⟨(R u127 Z3154 127),(R Z7819 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4873 u38 38)⟩,⟨⟨(R u79 Z788 79),(R Z5713 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2211,Z6981,Z2211,Z2211⟩,Z3327,(R (R (R Z5012 u36 36) u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5156 u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u10 Z1307 10),Z5865,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2475,(R Z7431 u116 116),Z2475,Z2475⟩,Z3830⟩,⟨⟨Z366,(R (R (R Z5261 u20 20) u84 84) u106 106),Z366,Z366⟩,⟨Z1606,(R Z6440 u116 116),Z1606,Z1606⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7696 u94 94),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,(R (R Z4564 u36 36) u106 106)⟩,⟨⟨(R u79 Z659 79),(R (R Z5542 u36 36) u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6668 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3215,(R (R Z7846 u116 116) u118 118),Z3215,Z3215⟩,(R Z4908 u76 76)⟩,⟨⟨(R Z964 u84 84),Z5749,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2243,(R Z7177 u94 94),Z2243,Z2243⟩,Z3420,(R Z5033 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),(R Z5779 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2339,(R Z7240 u94 94),Z2339,Z2339⟩,Z3595⟩,⟨⟨(R u65 Z237 65),Z5183,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,Z6080,Z1389,Z1389⟩,⟨(R (R u113 Z2540 113) u114 114),Z7622,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z455 u74 74),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6524 u94 94) u116 116),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7728 u94 94) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4756⟩,⟨⟨(R u15 Z741 15),Z5580,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6753 u94 94),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3257 127),(R (R (R Z4931 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5108 u106 106),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5807 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2364,(R Z7265 u104 104),Z2364,Z2364⟩,Z3665⟩,⟨⟨(R u86 Z285 86),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1470,(R Z6208 u104 104),Z1470,Z1470⟩,⟨(R Z2645 u116 116),Z7651,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z4188⟩,⟨⟨(R u79 Z550 79),(R (R Z5304 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,⟨(R u124 (R Z3118 u116 116) 124),Z7758,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,(R (R Z4783 u20 20) u84 84)⟩,⟨⟨Z758,(R Z5671 u36 36),Z758,Z758⟩,⟨Z2144,(R (R Z6867 u104 104) u118 118),Z2144,Z2144⟩,(R u127 Z3294 127),(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z5839 u106 106),Z1287,Z1287⟩,⟨(R Z2400 u106 106),(R Z7292 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3756⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1512,(R Z6288 u118 118),Z1512,Z1512⟩,⟨(R u127 Z2841 127),(R Z7682 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R (R Z4228 u20 20) u84 84) u106 106)⟩,⟨⟨(R u15 Z630 15),Z5516,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1905,(R Z6639 u104 104),Z1905,Z1905⟩,⟨(R u127 Z3165 127),(R Z7826 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4880⟩,⟨⟨(R Z810 u76 76),(R Z5724 u38 38),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2218,(R (R Z6990 u94 94) u118 118),Z2218,Z2218⟩,Z3355,(R (R Z5017 u36 36) u76 76)⟩⟩,⟨⟨⟨Z174,(R Z5160 u38 38),Z174,Z174⟩,⟨Z1323,Z6000,Z1323,Z1323⟩,⟨Z2479,(R (R Z7441 u94 94) u116 116),Z2479,Z2479⟩,Z3861⟩,⟨⟨(R Z379 u24 24),(R (R Z5265 u20 20) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1631 u24 24),Z6464,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2947 113),(R (R Z7705 u94 94) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4592 u38 38)⟩,⟨⟨(R u10 Z688 10),(R Z5547 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6679 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R Z3228 u94 94) u118 118),(R (R Z4912 u38 38) u76 76)⟩,⟨⟨Z969,(R (R Z5755 u36 36) u38 38),Z969,Z969⟩,⟨(R Z2264 u36 36),Z7196,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3456,(R (R Z5039 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5067 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1159 88),(R (R Z5789 u38 38) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,(R (R Z7245 u94 94) u116 116),Z2344,Z2344⟩,Z3616⟩,⟨⟨Z247,Z5191,Z247,Z247⟩,⟨Z1394,(R Z6096 u118 118),Z1394,Z1394⟩,⟨(R u50 (R u49 Z2545 49) 50),(R Z7632 u118 118),(R u50 (R u49 Z2545 49) 50),(R u50 (R u49 Z2545 49) 50)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u10 Z474 10),(R (R Z5289 u20 20) u84 84),(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1797,Z6552,Z1797,Z1797⟩,⟨(R u127 Z3056 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4764⟩,⟨⟨(R u79 Z745 79),(R Z5634 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2105 u33 33),(R Z6822 u104 104),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u127 Z3261 127),(R (R (R Z4936 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5114,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1260 u17 17) u57 57),(R Z5817 u106 106),(R (R Z1260 u17 17) u57 57),(R (R Z1260 u17 17) u57 57)⟩,⟨Z2382,(R Z7274 u104 104),Z2382,Z2382⟩,Z3689⟩,⟨⟨(R u86 Z289 86),(R (R Z5234 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1493,Z6218,Z1493,Z1493⟩,⟨(R u113 Z2744 113),(R Z7668 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R u79 Z557 79),(R (R Z5311 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1866 u104 104),Z6599,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 (R Z3122 u116 116) 124),Z7762,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,Z4838⟩,⟨⟨(R u15 Z763 15),Z5686,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2150,(R Z6910 u104 104),Z2150,Z2150⟩,(R u127 Z3298 127),(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5147,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u10 Z1294 10),(R Z5846 u106 106),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7361,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3761⟩,⟨⟨(R u79 Z341 79),(R (R Z5252 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6312,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7688 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4240 u20 20) u84 84)⟩,⟨⟨(R u15 Z634 15),Z5529,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1919,(R (R Z6647 u104 104) u118 118),Z1919,Z1919⟩,⟨Z3182,(R (R Z7832 u104 104) u118 118),Z3182,Z3182⟩,(R Z4888 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2230,(R (R Z7019 u104 104) u116 116),Z2230,Z2230⟩,Z3378,(R (R (R Z5022 u38 38) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5165 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z6020 u116 116),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2503,(R Z7487 u116 116),Z2503,Z2503⟩,Z3875⟩,⟨⟨(R u88 Z393 88),(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7714 u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4660 u106 106)⟩,⟨⟨Z695,(R Z5553 u38 38),Z695,Z695⟩,⟨Z2001,Z6686,Z2001,Z2001⟩,(R u63 Z3238 63),(R Z4917 u76 76)⟩,⟨⟨(R u86 Z1051 86),(R (R Z5760 u36 36) u38 38),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u124 Z2285 124),Z7222,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3498,(R Z5044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5072 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z5793 u38 38),Z1181,Z1181⟩,⟨Z2349,Z7249,Z2349,Z2349⟩,Z3620⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5213 u20 20) u38 38) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1406,Z6186,Z1406,Z1406⟩,⟨(R u50 (R u49 Z2549 49) 50),(R (R Z7640 u94 94) u116 116),(R u50 (R u49 Z2549 49) 50),(R u50 (R u49 Z2549 49) 50)⟩,Z4132⟩,⟨⟨(R u10 Z483 10),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1808,(R Z6562 u118 118),Z1808,Z1808⟩,⟨(R u127 Z3063 127),(R Z7750 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R u79 Z749 79),(R Z5654 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2130 u106 106),(R Z6829 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3267 63),(R (R Z4970 u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5128 u36 36),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1267,(R Z5822 u106 106),Z1267,Z1267⟩,⟨Z2389,Z7278,Z2389,Z2389⟩,Z3703⟩,⟨⟨Z295,(R (R (R Z5238 u20 20) u38 38) u84 84),Z295,Z295⟩,⟨(R Z1497 u94 94),Z6232,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),(R Z7672 u104 104),(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩,(R (R Z4212 u20 20) u84 84)⟩,⟨⟨(R u10 Z579 10),(R Z5465 u36 36),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1871,Z6612,Z1871,Z1871⟩,⟨(R u63 Z3140 63),(R Z7768 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4868 u38 38)⟩,⟨⟨(R u15 Z767 15),Z5706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u10 Z2155 10),(R Z6975 u104 104),(R u10 Z2155 10),(R u10 Z2155 10)⟩,Z3320,(R Z5006 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z5151 u36 36),Z146,Z146⟩,⟨(R u10 Z1302 10),Z5853,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7425,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3817⟩,⟨⟨Z349,(R (R Z5257 u20 20) u84 84),Z349,Z349⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6416,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2860,(R Z7692 u94 94),Z2860,Z2860⟩,(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R u79 Z648 79),Z5534,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1955,Z6660,Z1955,Z1955⟩,⟨Z3197,Z7839,Z3197,Z3197⟩,Z4897⟩,⟨⟨(R (R (R Z941 u17 17) u20 20) u51 51),(R Z5737 u106 106),(R (R (R Z941 u17 17) u20 20) u51 51),(R (R (R Z941 u17 17) u20 20) u51 51)⟩,⟨Z2238,(R Z7032 u118 118),Z2238,Z2238⟩,Z3412,(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5171,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1362,Z6038,Z1362,Z1362⟩,⟨(R u113 Z2531 113),(R Z7575 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3886⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1712,(R Z6494 u94 94),Z1712,Z1712⟩,⟨(R u50 Z2982 50),(R Z7718 u94 94),(R u50 Z2982 50),(R u50 Z2982 50)⟩,(R (R Z4741 u36 36) u76 76)⟩,⟨⟨(R Z719 u74 74),(R Z5558 u38 38),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z2024 u104 104),Z6699,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3249 127),(R (R (R Z4923 u20 20) u76 76) u84 84)⟩,⟨⟨(R u86 Z1058 86),(R Z5767 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2318,Z7230,Z2318,Z2318⟩,Z3524,(R Z5051 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5060 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5773 u36 36) u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2330,Z7237,Z2330,Z2330⟩,Z3579⟩,⟨⟨(R u65 Z227 65),(R Z5177 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,Z6072,Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R Z7590 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5281 u20 20) u38 38) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6512 u94 94),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z7725 u94 94) u118 118),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4747 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5569 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2039,(R Z6711 u118 118),Z2039,Z2039⟩,(R u127 Z3254 127),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5104,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5801 u38 38) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2358,Z7256,Z2358,Z2358⟩,Z3651⟩,⟨⟨Z282,(R (R (R Z5225 u20 20) u36 36) u84 84),Z282,Z282⟩,⟨(R (R Z1441 u76 76) u84 84),Z6200,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),Z7647,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z4172⟩,⟨⟨(R u15 Z518 15),(R (R Z5300 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1815,Z6568,Z1815,Z1815⟩,⟨(R u124 Z3110 124),Z7755,(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R (R (R Z4777 u20 20) u84 84) u106 106)⟩,⟨⟨(R u79 Z754 79),(R Z5664 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2137,(R Z6864 u104 104),Z2137,Z2137⟩,(R u127 (R u124 Z3291 124) 127),(R Z4976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5137,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,Z5832,Z1283,Z1283⟩,⟨(R Z2397 u106 106),Z7289,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3733⟩,⟨⟨(R u15 Z309 15),(R (R Z5244 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1506,Z6256,Z1506,Z1506⟩,⟨(R u127 Z2834 127),Z7678,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u15 Z619 15),(R Z5512 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1899,(R Z6632 u104 104),Z1899,Z1899⟩,⟨(R u127 Z3162 127),(R Z7822 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4876 u106 106)⟩,⟨⟨(R u79 Z792 79),(R Z5714 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2212,(R (R Z6985 u94 94) u104 104),Z2212,Z2212⟩,Z3351,(R (R (R Z5014 u36 36) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5157 u38 38),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u10 Z1308 10),Z5964,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2476,(R Z7432 u118 118),Z2476,Z2476⟩,Z3831⟩,⟨⟨(R Z376 u24 24),(R (R Z5262 u20 20) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1627 u24 24),(R Z6444 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2940 113),(R Z7700 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4568 u36 36)⟩,⟨⟨(R u79 Z660 79),(R Z5543 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1972 u104 104),Z6672,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3224 u118 118),(R Z7848 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4909 u76 76)⟩,⟨⟨(R Z965 u84 84),Z5751,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2246,(R Z7191 u94 94),Z2246,Z2246⟩,Z3434,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5064 u20 20) u38 38) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),(R Z5783 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2340,(R (R Z7241 u94 94) u104 104),Z2340,Z2340⟩,Z3613⟩,⟨⟨(R u65 Z238 65),Z5186,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,⟨(R u50 (R u49 Z2542 49) 50),Z7626,(R u50 (R u49 Z2542 49) 50),(R u50 (R u49 Z2542 49) 50)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u10 Z463 10),(R (R Z5286 u20 20) u84 84),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u51 51),(R Z6532 u94 94),(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R (R Z1788 u33 33) u36 36) u51 51)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7729 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4757⟩,⟨⟨(R u79 Z742 79),Z5583,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6757 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3258 127),(R (R (R Z4932 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z5110,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1235,(R Z5810 u38 38),Z1235,Z1235⟩,⟨Z2367,Z7267,Z2367,Z2367⟩,Z3680⟩,⟨⟨Z286,(R (R Z5229 u20 20) u84 84),Z286,Z286⟩,⟨Z1490,Z6212,Z1490,Z1490⟩,⟨(R u113 Z2738 113),(R Z7658 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z5306 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1853,(R Z6591 u116 116),Z1853,Z1853⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7759,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,Z4799⟩,⟨⟨(R u15 Z759 15),(R Z5676 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u10 Z2145 10),(R Z6868 u104 104),(R u10 Z2145 10),(R u10 Z2145 10)⟩,(R u127 (R u124 Z3295 124) 127),(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5141 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,(R Z5840 u106 106),Z1288,Z1288⟩,⟨Z2401,(R Z7341 u118 118),Z2401,Z2401⟩,Z3758⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5249 u20 20) u38 38) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1513,Z6290,Z1513,Z1513⟩,⟨(R u127 Z2846 127),(R Z7683 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4232 u20 20) u84 84)⟩,⟨⟨(R u15 Z631 15),Z5520,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1906,(R Z6640 u104 104),Z1906,Z1906⟩,⟨(R u127 Z3166 127),(R (R Z7827 u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4884 u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2219,(R Z6991 u94 94),Z2219,Z2219⟩,Z3372,(R (R Z5018 u36 36) u76 76)⟩⟩,⟨⟨⟨Z180,(R Z5161 u38 38),Z180,Z180⟩,⟨Z1329,(R Z6003 u104 104),Z1329,Z1329⟩,⟨Z2492,(R Z7443 u94 94),Z2492,Z2492⟩,Z3866⟩,⟨⟨(R u88 Z382 88),(R (R Z5267 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1649 88),(R Z6468 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2952 113),(R Z7707 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4606 u38 38)⟩,⟨⟨(R u10 Z689 10),(R Z5550 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1977,(R Z6680 u116 116),Z1977,Z1977⟩,(R (R Z3229 u94 94) u118 118),(R Z4913 u76 76)⟩,⟨⟨Z1023,(R (R Z5756 u36 36) u38 38),Z1023,Z1023⟩,⟨Z2273,Z7201,Z2273,Z2273⟩,Z3460,(R (R Z5041 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5068 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1161 88),(R Z5790 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R (R Z7246 u94 94) u118 118),Z2345,Z2345⟩,Z3617⟩,⟨⟨(R Z268 u22 22),(R (R Z5208 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1395,Z6099,Z1395,Z1395⟩,⟨(R u50 (R u49 Z2546 49) 50),(R Z7633 u94 94),(R u50 (R u49 Z2546 49) 50),(R u50 (R u49 Z2546 49) 50)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u10 Z475 10),(R (R Z5291 u20 20) u84 84),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1798,(R Z6558 u116 116),Z1798,Z1798⟩,⟨(R u127 Z3057 127),Z7736,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4765⟩,⟨⟨(R u79 Z746 79),(R Z5637 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6826 u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u127 Z3263 127),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1262,(R Z5818 u106 106),Z1262,Z1262⟩,⟨Z2383,(R (R Z7275 u104 104) u116 116),Z2383,Z2383⟩,Z3690⟩,⟨⟨(R u86 Z290 86),(R (R Z5235 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1494 u94 94),(R Z6222 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2745 113),(R Z7669 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R Z562 u76 76),(R Z5457 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6603 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7765,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,Z4858⟩,⟨⟨(R u15 Z764 15),(R Z5689 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u10 Z2151 10),Z6912,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R u127 Z3300 127),(R (R Z5002 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5148 u36 36) u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1296 10),(R Z5847 u106 106),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7387,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3762⟩,⟨⟨(R u79 Z343 79),(R (R Z5253 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6408 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2852 127),(R Z7689 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4242 u20 20) u84 84)⟩,⟨⟨(R u79 Z645 79),Z5531,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1920,(R (R Z6648 u104 104) u118 118),Z1920,Z1920⟩,⟨Z3194,Z7833,Z3194,Z3194⟩,Z4891⟩,⟨⟨(R u86 Z907 86),(R Z5733 u106 106),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2231,(R (R Z7020 u104 104) u118 118),Z2231,Z2231⟩,Z3380,(R (R Z5023 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5167,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z6024 u118 118),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z2504 u104 104),(R Z7488 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3879⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6482 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2958 113),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4680⟩,⟨⟨Z706,(R Z5554 u38 38),Z706,Z706⟩,⟨Z2002,(R Z6691 u116 116),Z2002,Z2002⟩,(R u63 Z3241 63),(R Z4918 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R (R Z5761 u36 36) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7226,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3505,(R Z5047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5796 u38 38) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2351,(R Z7250 u104 104),Z2351,Z2351⟩,Z3642⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5215 u20 20) u84 84) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1421,Z6188,Z1421,Z1421⟩,⟨(R u50 (R u49 Z2550 49) 50),(R (R Z7641 u94 94) u118 118),(R u50 (R u49 Z2550 49) 50),(R u50 (R u49 Z2550 49) 50)⟩,Z4140⟩,⟨⟨(R u10 Z484 10),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1811,(R Z6563 u118 118),Z1811,Z1811⟩,⟨(R u124 Z3100 124),(R (R Z7751 u104 104) u116 116),(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z5655,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2131 u106 106),(R (R Z6832 u94 94) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3268 63),(R Z4971 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5129 u38 38),Z88,Z88⟩,⟨Z1268,Z5824,Z1268,Z1268⟩,⟨Z2390,Z7282,Z2390,Z2390⟩,Z3704⟩,⟨⟨Z300,(R (R Z5239 u20 20) u84 84),Z300,Z300⟩,⟨Z1499,Z6234,Z1499,Z1499⟩,⟨Z2806,Z7673,Z2806,Z2806⟩,(R (R (R Z4214 u20 20) u36 36) u84 84)⟩,⟨⟨(R u10 Z580 10),(R Z5469 u36 36),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R (R (R Z1892 u33 33) u38 38) u53 53),Z6616,(R (R (R Z1892 u33 33) u38 38) u53 53),(R (R (R Z1892 u33 33) u38 38) u53 53)⟩,⟨(R u127 Z3151 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4869 u38 38) u106 106)⟩,⟨⟨(R u15 Z768 15),(R (R Z5708 u36 36) u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u10 Z2156 10),Z6978,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3321,(R Z5008 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5152 u36 36),Z152,Z152⟩,⟨(R u10 Z1304 10),Z5857,(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7426,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3823⟩,⟨⟨Z353,(R (R (R Z5258 u20 20) u36 36) u84 84),Z353,Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6420,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2871,(R Z7693 u94 94),Z2871,Z2871⟩,Z4320⟩,⟨⟨(R u79 Z656 79),(R Z5535 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1957,(R Z6663 u116 116),Z1957,Z1957⟩,⟨Z3200,(R Z7841 u116 116),Z3200,Z3200⟩,Z4900⟩,⟨⟨Z960,Z5739,Z960,Z960⟩,⟨Z2240,(R (R Z7034 u116 116) u118 118),Z2240,Z2240⟩,Z3413,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5172 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1364,Z6056,Z1364,Z1364⟩,⟨(R u113 Z2532 113),(R Z7576 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3980⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1751,(R Z6495 u94 94),Z1751,Z1751⟩,⟨Z2984,(R Z7719 u94 94),Z2984,Z2984⟩,(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5559 u106 106),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z2025 u104 104),(R (R Z6702 u116 116) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3250 127),(R (R (R Z4924 u20 20) u76 76) u84 84)⟩,⟨⟨(R u86 Z1059 86),(R (R Z5768 u36 36) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2319,(R Z7231 u104 104),Z2319,Z2319⟩,Z3536,(R Z5053 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21682 ok21682)
