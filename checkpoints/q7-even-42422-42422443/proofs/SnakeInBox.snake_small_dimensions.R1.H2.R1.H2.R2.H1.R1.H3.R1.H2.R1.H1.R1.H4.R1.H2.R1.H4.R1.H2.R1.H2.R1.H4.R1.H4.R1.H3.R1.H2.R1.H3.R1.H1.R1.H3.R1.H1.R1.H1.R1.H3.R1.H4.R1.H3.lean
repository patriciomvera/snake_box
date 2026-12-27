import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 801731996492808228) (lf 57349)) (node (lf 4362346521) (lf 9297861653864642740240) (lf 4362346521) (lf 4362346521)) (node (lf 127008023060679) (lf 7379562419573154644020) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 14496292900) (lf 7449960495) (lf 7449960495))) (node (node (lf 79791760533807327459983364) (lf 107212048367632) (lf 7231925408891845099558) (lf 79791760533807327459983364)) (node (lf 91277957943849737030778894) (lf 8855401004873196158992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 8265042167208377647162) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255135803) (lf 122610043617348) (lf 8255135803) (lf 8255135803))) (node (node (lf 44531361898505) (lf 1080959579020197934) (lf 118759604486200) (lf 44531361898505)) (node (lf 12349513876) (lf 1135017065582231576) (lf 12349513876) (lf 12349513876)) (node (lf 12765570287405265141786) (lf 1080977167783460942) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227907) (lf 765686708812726280) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345582600) (lf 963883583041880142) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 8855364982673246896156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 118756383383560) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 76971183144972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3506545) (lf 828760191729549348) (lf 1597575)) (node (lf 417827) (lf 7600869285471334072336) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 8265069185507607035956) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 1004413778718703654) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9597722763) (lf 113262784528408) (lf 972885282792177702) (lf 9597722763)) (node (lf 131954281660560) (lf 927827290380009496) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026200147) (lf 8265042170506912530496) (lf 63228026200147) (lf 63228026200147)) (node (lf 17249050861) (lf 115455096930384) (lf 17249050861) (lf 17249050861))) (node (node (lf 5570453523) (lf 864791194952532022) (lf 118761349333052) (lf 5570453523)) (node (lf 135801968418983) (lf 119854821228568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794205) (lf 1080983764853276756) (lf 1794205) (lf 1794205)) (node (lf 3457297) (lf 891787497708158984) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 1008923977362178134) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734477227950108) (lf 6862999539014284247086) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 76972189941772) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 891794094777729044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 111055640952868) (lf 4630814725)) (node (lf 1035923583015338118) (lf 837748701165731856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772278987) (lf 9298140896832749518900) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 105015306321970) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094170578948) (lf 878301993364799516) (lf 1062942977796046890) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 864790088797028376) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 8265105220901695832128) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105567) (lf 7231754255613330292744) (lf 2105567) (lf 2105567))) (node (node (lf 46732801155093) (lf 963877535123947578) (lf 1062958370958999622) (lf 46732801155093)) (node (lf 66524279136281) (lf 810733700471226396) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922192) (lf 8855446081551400173658) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3359007) (lf 118756383260680) (lf 3359007) (lf 3359007))) (node (node (lf 10537312397) (lf 131952335061104) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705568800) (lf 927837188803641390) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 105013293056020) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 801722101559345172) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 734172510832263184) (lf 118760812396580) (lf 13355786375)) (node (lf 12550791339) (lf 8265042144118633463824) (lf 12550791339) (lf 12550791339)) (node (lf 129755929673868) (lf 927841586850152502) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147507) (lf 122610043519032) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 882806686598266936) (lf 5301739535)) (node (lf 3557187605) (lf 1008908577555300376) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1008916274136907848) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034785) (lf 74770817515528) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838675991) (lf 981890282822516800) (lf 5838675991) (lf 5838675991)) (node (lf 12886417590) (lf 7379562406379015110684) (lf 12886417590) (lf 12886417590)) (node (lf 1892581) (lf 860268901815189512) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 118756651335692) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 981863889643962384) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 1135002771931463726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441600868452) (lf 105015306240036) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3424597) (lf 1062930883168141332) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 891803990382395428) (lf 548869)) (node (lf 6510092321) (lf 7600842263873569800208) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 8043645206227906461748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 860280998456541222) (lf 16175194347) (lf 16175194347))) (node (node (lf 900799099506311300) (lf 107212852920344) (lf 828753594928267302) (lf 900799099506311300)) (node (lf 11745419407) (lf 981863891657768976) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434513) (lf 1080966172667183162) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 108858027147334) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389081661512728588) (lf 1135014320159031342) (lf 891820483057057852) (lf 10035389081661512728588)) (node (lf 65424633258007) (lf 1080977167783411736) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569931) (lf 8265123242996786741326) (lf 14698569931) (lf 14698569931)) (node (lf 3318163) (lf 7231925392399170682888) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 113262784872526) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 1008892084881096732) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 860268902083624972) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 882782498147827724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3277173) (lf 945853783786012708) (lf 1597587)) (node (lf 10773348927598900822020) (lf 8264952072126085890064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270277) (lf 963869282075836468) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200706640) (lf 118760074952742) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11476787339) (lf 119859854393368) (lf 8707773021182350671910) (lf 11476787339)) (node (lf 32439284424723) (lf 85769960259608) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 7896134310629814681664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1056879) (lf 129749620613200) (lf 1056879) (lf 1056879))) (node (node (lf 14161191059) (lf 981884785264377910) (lf 8707755023276515573828) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1135030259721961496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072733) (lf 123153356161108) (lf 2072733) (lf 2072733)) (node (lf 3293461) (lf 118756383096840) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 1008926174237950042) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 9297969756748374245422) (lf 516155) (lf 516155)) (node (lf 16175112393) (lf 118760074739724) (lf 16175112393) (lf 16175112393)) (node (lf 3195205) (lf 118757188206612) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 129749620326436) (lf 10000375941)) (node (lf 2617548809) (lf 7600923328666862616592) (lf 2617548809) (lf 2617548809)) (node (lf 129207314800843) (lf 1080962874669400116) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389599347) (lf 1004411580500721714) (lf 8389599347) (lf 8389599347))) (node (node (lf 1155211) (lf 927831143905607708) (lf 972888581595545642) (lf 1155211)) (node (lf 8929061901273753084066) (lf 1008905279020367896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 981890279936835648) (lf 1761367) (lf 1761367)) (node (lf 2056383) (lf 666607515668217864) (lf 2056383) (lf 2056383))) (node (node (lf 99516339626131) (lf 1008913531397734458) (lf 972892981789605962) (lf 99516339626131)) (node (lf 3825639449) (lf 810733702887145500) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450596896) (lf 9298239996915272777818) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 138549404860536) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 1008901980485746734) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 882786897200971796) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 7231952420594004721684) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 118761349333028) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 927820693713305616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100948774286038799349235726) (lf 1080963973643927606) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986798647) (lf 6375997500) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 945857082320977976) (lf 9731956875)) (node (lf 3825639445) (lf 900825483422728216) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061472918) (lf 8265105225299742343240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8657838145) (lf 74772159692808) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 8855301932278463594524) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 860278797419986952) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 6789149493632830849036) (lf 3326251) (lf 3326251))) (node (node (lf 1826971) (lf 1134986279256260624) (lf 1826971) (lf 1826971)) (node (lf 13490495621) (lf 819754093865517108) (lf 13490495621) (lf 13490495621)) (node (lf 16980517101) (lf 14965768228) (lf 16980517101) (lf 16980517101)) (node (lf 3359067) (lf 7748515297854340235284) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1062940778772611108) (lf 1106053)) (node (lf 12953329809) (lf 8264925050528321617936) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823))) (node (node (lf 109960827576452) (lf 107214061027352) (lf 8707691956389057855526) (lf 109960827576452)) (node (lf 1581231) (lf 9298167898639304491024) (lf 1581231) (lf 1581231)) (node (lf 62128917192721) (lf 8855446063959214129210) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250171) (lf 122610043633734) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 1008905283517022260) (lf 118760409694268) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 131948912214040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698504347) (lf 1008919574282502222) (lf 14698504347) (lf 14698504347)) (node (lf 3195149) (lf 7231952413996934955016) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 119859854393428) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 8043744272225569259548) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 860278797688422412) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 7748542315054057996300) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 891813885987192868) (lf 1409359877)) (node (lf 3691307015) (lf 7084369458605781860368) (lf 3691307015) (lf 3691307015)) (node (lf 972888033719779464) (lf 98964100251700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2105585) (lf 860288695306485802) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 131952334995480) (lf 7231925411090868355114) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 927837185984806936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 927847084408291392) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007711) (lf 1062972121699680338) (lf 1007711) (lf 1007711))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 945863679390908484) (lf 14161240211)) (node (lf 3825655861) (lf 6641611578635998052380) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 138546787582036) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 882780299124572168) (lf 3424537) (lf 3424537))) (node (node (lf 10478020865789331144716) (lf 1135026963804553306) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564859) (lf 837765193840148526) (lf 1564859) (lf 1564859)) (node (lf 15436906696) (lf 105013292859412) (lf 15436906696) (lf 15436906696)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 89619861889040) (lf 945863679390810148) (lf 1105927)) (node (lf 162731479318536) (lf 8265006115321614434320) (lf 162731479318536) (lf 162731479318536)) (node (lf 13624713357) (lf 7600923349557583544374) (lf 13624713357) (lf 13624713357)) (node (lf 8389599317) (lf 118760075051058) (lf 8389599317) (lf 8389599317))) (node (node (lf 1187981) (lf 981874339434151964) (lf 882803388063383602) (lf 1187981)) (node (lf 1482805) (lf 864791188308672536) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 1080969471739166784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1958079) (lf 666607517010395144) (lf 1958079) (lf 1958079))) (node (node (lf 98966516703378) (lf 1135009371618508858) (lf 129756868477008) (lf 98966516703378)) (node (lf 8120705081) (lf 9297978754052024352796) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564909216) (lf 1135030259722158176) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 972858892767887372) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 810727101253746704) (lf 778267) (lf 778267)) (node (lf 680003) (lf 963865985822670894) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 81370236452884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211601) (lf 7748461254658811691028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13745036271623) (lf 927848735286345744) (lf 6789167522324991524902) (lf 13745036271623)) (node (lf 15839084684) (lf 9298086833846011674640) (lf 15839084684) (lf 15839084684)) (node (lf 113813078204559) (lf 1008906380142968886) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 14967046204) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 95663149137955) (lf 7748515317645549535288) (lf 11745222795)) (node (lf 3557072917) (lf 1008911876090232856) (lf 3557072917) (lf 3557072917)) (node (lf 15034163414) (lf 8855446071655795523656) (lf 15034163414) (lf 15034163414)) (node (lf 17248952545) (lf 747672308961034248) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 105561169879104) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 900805693018800156) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 882780300131205128) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 972868788372684812) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 6862891436130552741904) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 9297978767246163886132) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 108858027065380) (lf 1941733) (lf 1941733)) (node (lf 3490139) (lf 7748524305053594992660) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 909820588183601188) (lf 1597573)) (node (lf 1335331) (lf 6715425569931664982032) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8855337974269622157364) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040714415) (lf 882810541465698342) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 105557411520536) (lf 118758396362790) (lf 5033271307)) (node (lf 1581201) (lf 783712100156669976) (lf 1581201) (lf 1581201)) (node (lf 12396716473473078771728) (lf 9298239979323086733370) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8658067565) (lf 118760813355082) (lf 8658067565) (lf 8658067565))) (node (node (lf 1204243) (lf 1135006070465912884) (lf 111056043720764) (lf 1204243)) (node (lf 101717107859607) (lf 1008923970718318616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843419) (lf 981902372551442516) (lf 1843419) (lf 1843419)) (node (lf 3326221) (lf 7748461248061741924360) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 13087211604) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 9298167905236374257692) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892551) (lf 105012756185100) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 801722100888141844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 118759604289572) (lf 2483134469)) (node (lf 100617059360903) (lf 8855256889685120040976) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 963869284357554228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332403) (lf 1004418177033715754) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 138551552344088) (lf 7231952432688632627242) (lf 15944059559941)) (node (lf 100617462112403) (lf 1080959575597105176) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 1080969471202066496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 115457138689183988937637950) (lf 5460866824533992112136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944596496389) (lf 1135014320695902262) (lf 1062968272469459012) (lf 15944596496389)) (node (lf 35737953558553) (lf 6862999529118679597084) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 8855446079352376918102) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 972886380290555912) (lf 3375389) (lf 3375389))) (node (node (lf 10537361549) (lf 123156242038880) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779568160) (lf 900815591039369262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 860280997248581652) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 6789167512429386874900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 123156241842243) (lf 945864778902454308) (lf 4765048839)) (node (lf 58827831894059) (lf 7600959357463881646096) (lf 58827831894059) (lf 58827831894059)) (node (lf 1941701) (lf 9298023804341949300790) (lf 1941701) (lf 1941701)) (node (lf 8389304373) (lf 882806688410271800) (lf 8389304373) (lf 8389304373))) (node (node (lf 1171471) (lf 1080953531236483100) (lf 882803388868755506) (lf 1171471)) (node (lf 33538661834773) (lf 1080963973643681816) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415303) (lf 8855365006862502707272) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067569) (lf 747672307484622856) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 105564055699520) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 8264979100320919928860) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 105013293342740) (lf 942183) (lf 942183)) (node (lf 3424553) (lf 76969840771084) (lf 3424553) (lf 3424553))) (node (node (lf 1319067) (lf 900799095143333904) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1062954525352886292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162451) (lf 891794094777925652) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677860873) (lf 1008895936393117712) (lf 765703201487142950) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 1080943082922999824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 8265006138411358617658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1693423836756623416) (lf 107758515519556) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 13892968591) (lf 981880387217866798) (lf 7748524324844804292664) (lf 13892968591)) (node (lf 12349513906) (lf 109956800512024) (lf 12349513906) (lf 12349513906)) (node (lf 1794139) (lf 9298239987019668127816) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8707610875103090622472) (lf 3162371) (lf 3162371))) (node (node (lf 10330320810210796666888) (lf 1008916278633300040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 927827290783072284) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 105012487913480) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 7231952416195958210572) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 702640712344371216) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 8264979113515059462196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 6375997476) (lf 7584211047) (lf 7584211047)) (node (lf 3408225) (lf 1062930883168305172) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 828753594659684388) (lf 90117)) (node (lf 6509830169) (lf 6641611572038928285712) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 7600923348458071916596) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 14967046180) (lf 7449927759) (lf 7449927759))) (node (node (lf 110510650499207) (lf 1134996725959720976) (lf 7453286337776762372134) (lf 110510650499207)) (node (lf 11745452199) (lf 963849493148254224) (lf 11745452199) (lf 11745452199)) (node (lf 44535523123217) (lf 9298059835337991585850) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 1062957277017636932) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 1080971124630487086) (lf 1062950674377605176) (lf 44531361882121)) (node (lf 1499191) (lf 113255335444504) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 1135020364117213262) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3252619) (lf 972870987127537672) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 981897981551394894) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 927827293198991388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 122610043125768) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 118756651532300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3539313) (lf 97860561813540) (lf 1204363)) (node (lf 1368227) (lf 810727103401459728) (lf 1368227) (lf 1368227)) (node (lf 14564270279) (lf 8855364995867386429492) (lf 14564270279) (lf 14564270279)) (node (lf 1657386792662171728) (lf 105014501179430) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403029131) (lf 13086916632) (lf 8707745999584586399782) (lf 10403029131)) (node (lf 1466419) (lf 85767544340504) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 900825486644019264) (lf 63228026183699) (lf 63228026183699)) (node (lf 140754468946156) (lf 14497079376) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 891820483728162884) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1135026961187029016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072801) (lf 119854821228628) (lf 2072801) (lf 2072801)) (node (lf 3490065) (lf 909801896486076424) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 1080981571400237142) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900736126696718364) (lf 810743596075876398) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16577781927) (lf 945860934504169484) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 909808493555646484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 5369200676) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8264979093723850162192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 8855446060660679245876) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 122607492366386) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930116) (lf 837759151358033948) (lf 7453367404769078444074) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 900818886352863256) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 963875881427320896) (lf 5704933397) (lf 5704933397)) (node (lf 2105535) (lf 972854494452875272) (lf 2105535) (lf 2105535))) (node (node (lf 46732801187861) (lf 981886984287633466) (lf 1062968272603676742) (lf 46732801187861)) (node (lf 4362543157) (lf 7896017197248293535772) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457250336) (lf 1008926171352268890) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408159) (lf 1062924286098538504) (lf 3408159) (lf 3408159))) (node (node (lf 720662262378037388) (lf 131954482544752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 9298086850338686091310) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 81370236289044) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 7231925398996240449556) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 878297594512916496) (lf 115454224498724) (lf 11208351879)) (node (lf 11745452171) (lf 8855337954478412857360) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 963870381587464246) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1062954527768805432) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239499) (lf 1135014318951071772) (lf 891813885987225656) (lf 3154239499)) (node (lf 4094107701) (lf 1080966172666970136) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061571270) (lf 1080973869248577608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658034753) (lf 882780298319003656) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838659603) (lf 981891934036115520) (lf 5838659603) (lf 5838659603)) (node (lf 12886417588) (lf 7600923335263932383260) (lf 12886417588) (lf 12886417588)) (node (lf 1925349) (lf 666607518017028104) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 1062926485121433612) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 1008885487810838544) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 6863008549512073887796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177963) (lf 105015708942372) (lf 16175177963) (lf 16175177963)) (node (lf 3408215) (lf 7305793440084505690132) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 90119) (lf 3539303) (lf 909818389160312868) (lf 90119)) (node (lf 10805813393) (lf 783705505637187600) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 8265006135112823734324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 1004396186532397094) (lf 16175194343) (lf 16175194343))) (node (node (lf 900799099506311300) (lf 95660598911000) (lf 7231952430489609371686) (lf 900799099506311300)) (node (lf 16040452263) (lf 9298140877041540218896) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 102262635135034) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728584) (lf 837768497676632116) (lf 909834881834975292) (lf 10035389081661512728584)) (node (lf 93694038668630720082395158) (lf 113257751363608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16846119123) (lf 981897976518230094) (lf 16846119123) (lf 16846119123)) (node (lf 3326211) (lf 7748434226463977652232) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 1135020368882270286) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1080949679992766492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941733) (lf 666609717040283660) (lf 1941733) (lf 1941733)) (node (lf 3506491) (lf 7748515293456293724172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 118759201587236) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 981883680853753908) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194349) (lf 122610043371558) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 123156241842200) (lf 118758396526630) (lf 13624270987)) (node (lf 63225878470707) (lf 1134992876326060056) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 8043708263219759530048) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1056863) (lf 118761350226002) (lf 1056863) (lf 1056863))) (node (node (lf 12013723795) (lf 981891933365026870) (lf 909834882237677636) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 131949449314328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499271324) (lf 1135030259721961556) (lf 138553499271324) (lf 138553499271324)) (node (lf 3326229) (lf 1062924286098374664) (lf 3326229) (lf 3326229))) (node (node (lf 10477894764999764770828) (lf 1008926176385433690) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 819750795330633774) (lf 516151) (lf 516151)) (node (lf 131956832239816) (lf 118756651819020) (lf 131956832239816) (lf 131956832239816)) (node (lf 3227973) (lf 1062930883167944724) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 891820483057057828) (lf 13221601413)) (node (lf 3825524745) (lf 864770298930003984) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 9298239976024551850036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121114709) (lf 1004413779524010034) (lf 8121114709) (lf 8121114709))) (node (node (lf 9731940485) (lf 927848736091652124) (lf 1062968270724628522) (lf 9731940485)) (node (lf 8929043885775664726162) (lf 1080962874132037656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 8855446067257749012544) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023663) (lf 7231790284410349322248) (lf 2023663) (lf 2023663))) (node (node (lf 99516339626117) (lf 1080966176089964602) (lf 1062968272872112202) (lf 99516339626117)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 17248821465) (lf 1135026961187274842) (lf 17248821465) (lf 17248821465)) (node (lf 3522847) (lf 666609714691473420) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 138551552344184) (lf 778273) (lf 778273)) (node (lf 565315) (lf 1080959575597416494) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 891794096455729172) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 7305739396888977145876) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 1062964968028782628) (lf 13356032135)) (node (lf 1400973) (lf 8265069165716397735952) (lf 1400973) (lf 1400973)) (node (lf 100949364644900102929465358) (lf 100063611879478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 115455096930364) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 864786796906020910) (lf 118759604322360) (lf 9731956871)) (node (lf 33538661720085) (lf 927847081589604376) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 8265123239698251857992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050865) (lf 945830694041714696) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 864776898415689756) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 860288693024784392) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 747674507984289804) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 6420169578360718196752) (lf 1237135) (lf 1237135)) (node (lf 1026930679425286276) (lf 8264961099116549947444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980517101) (lf 107764957872164) (lf 16980517101) (lf 16980517101)) (node (lf 3391835) (lf 972885281584218132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 828755793682972708) (lf 1138821)) (node (lf 15100813457) (lf 8855220860888101011472) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 7600959377255090946100) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 107214463729688) (lf 882796790993616934) (lf 1138699)) (node (lf 1433745) (lf 1080943083460100112) (lf 1433745) (lf 1433745)) (node (lf 12396716473473078771784) (lf 1008908579166224442) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846119099) (lf 1062958370959122502) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 1008913530995081268) (lf 1062957271447273532) (lf 9731940489)) (node (lf 101717107957927) (lf 8053751832) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846119067) (lf 9298167932724164952142) (lf 16846119067) (lf 16846119067)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 123156241842260) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 13208400242012120989734) (lf 860285394758287372) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3309885) (lf 1062926485121794060) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 909828284765110308) (lf 2483101701)) (node (lf 6912663591) (lf 7379517363785671557136) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 105014769451050) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 131948912074776) (lf 801734197529428010) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 95663149137944) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 9298086860234290741312) (lf 133605361344659) (lf 133605361344659)) (node (lf 1007679) (lf 129756869156972) (lf 1007679) (lf 1007679))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 118760409792580) (lf 14161436819)) (node (lf 31339772813337) (lf 783712102706954268) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 8265123247394833252438) (lf 778327) (lf 778327)) (node (lf 3473689) (lf 7748515291257270468616) (lf 3473689) (lf 3473689))) (node (node (lf 10478020867438799912972) (lf 1135026965952036954) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 16108011720) (lf 81370236092436) (lf 16108011720) (lf 16108011720)) (node (lf 3162439) (lf 747678907372978196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 89620667195420) (lf 118760409694244) (lf 2617319431)) (node (lf 162731479302152) (lf 8855301925681393827856) (lf 162731479302152) (lf 162731479302152)) (node (lf 1941707) (lf 864791189650931766) (lf 1941707) (lf 1941707)) (node (lf 8389599285) (lf 1062972119552196658) (lf 8389599285) (lf 8389599285))) (node (node (lf 10537246853) (lf 981891931620196380) (lf 97861904072754) (lf 10537246853)) (node (lf 31339638579237) (lf 927841584031383576) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 9298239982621621616704) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445859000902036996286) (lf 7748299118475156291592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 98966046916740) (lf 1135014320964337722) (lf 1062968273408983122) (lf 98966046916740)) (node (lf 66524816023577) (lf 7084387479601361141788) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 1135039055815180400) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 747674506507878412) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 819734300642705424) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 972878684514353172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1140924423) (lf 107212048072720) (lf 765703200144965670) (lf 1140924423)) (node (lf 1433647) (lf 963849490866536464) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 1080963974181027894) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 129755190755388) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 95663149309998) (lf 972885284000137272) (lf 13892706443)) (node (lf 93089501971846011145191444) (lf 1080969471201902616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564376776) (lf 1008916275747618888) (lf 14564376776) (lf 14564376776)) (node (lf 17248952513) (lf 7231871349203642138632) (lf 17248952513) (lf 17248952513))) (node (node (lf 963870385950048390) (lf 107215269593152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 8265042150715703230492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 891787499385962504) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 7231889365801174908940) (lf 3522863) (lf 3522863))) (node (node (lf 1826959) (lf 7084252365015470014480) (lf 1826959) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 7084387492795500675124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 111063492804644) (lf 2072813) (lf 2072813)) (node (lf 3539291) (lf 7748542319452104507412) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 93463857414180) (lf 1138823)) (node (lf 303139) (lf 6862999522521609830416) (lf 303139) (lf 303139)) (node (lf 1477220814650114056) (lf 900818889574252596) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 882796792805621798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 105564055535640) (lf 1062940778772791334) (lf 2885804043)) (node (lf 1974465) (lf 837755296490422296) (lf 1974465) (lf 1974465)) (node (lf 12396716473473078722576) (lf 1135009369001230394) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389500989) (lf 118760812568650) (lf 8389500989) (lf 8389500989))) (node (node (lf 3422724115) (lf 1135014320561684532) (lf 118760812396604) (lf 3422724115)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386011) (lf 1008923970718318676) (lf 16980386011) (lf 16980386011)) (node (lf 3375377) (lf 972878683709046792) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 138551552344148) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 1080949680529866780) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892519) (lf 882810539720867852) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 828743699055018004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 1062950674377408548) (lf 4630618117)) (node (lf 127005875364007) (lf 819734305072136208) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 9298122882434240004148) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 118760074985514) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 828755795293700138) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 95665565057048) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 105561170018368) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105595) (lf 630578717038575624) (lf 2105595) (lf 2105595))) (node (node (lf 29139004497941) (lf 864793393975787578) (lf 7748542346939895201862) (lf 29139004497941)) (node (lf 66524816023607) (lf 7084360458003596869660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1008923972329013334) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 909801896888844296) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 123158389522528) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 9298059828740921819182) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1004396185324437524) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 765693304540315668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 138551552344099) (lf 118760543928356) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 900799095949033488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1613965) (lf 900819989085880374) (lf 1613965) (lf 1613965)) (node (lf 13724918085474065219636) (lf 891817741928415288) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 1140973579) (lf 1080971123422527516) (lf 972885283597484082) (lf 1140973579)) (node (lf 4094074931) (lf 100063611633688) (lf 4094074931) (lf 4094074931)) (node (lf 119311441649815) (lf 927851482454802504) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067553) (lf 765686706262540296) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 107215269298240) (lf 1677910035) (lf 1677910035)) (node (lf 105565532897460) (lf 8855274910680699322396) (lf 105565532897460) (lf 105565532897460)) (node (lf 843811) (lf 115461539487826) (lf 843811) (lf 843811)) (node (lf 3457321) (lf 882782497342259212) (lf 3457321) (lf 3457321))) (node (node (lf 1319063) (lf 927820693310210064) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 1008901982096457774) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 1062930883168428052) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227987) (lf 909808493555843092) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 1008913528579162128) (lf 7748398214159633039398) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 79172890951696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 8855301948771138011194) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056315) (lf 945863686705791044) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 981891932828155950) (lf 972886383511781432) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 1008916274136809496) (lf 101167217918100) (lf 101167217918100)) (node (lf 67626072694859) (lf 1135017065582624840) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 6789167505832317108232) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598996) (lf 1135017065582231587) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 7896134290838605381660) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 74773166686216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 972878683977482252) (lf 3309875) (lf 3309875))) (node (node (lf 4362346525) (lf 8264843985735028801552) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 8855274923874838855732) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 115461539381284) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 972892978165727252) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 91263491948580) (lf 155653)) (node (lf 4362346513) (lf 6715398548333900709904) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 864790090139303988) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 129755190755364) (lf 7449927727) (lf 7449927727))) (node (node (lf 110510650499205) (lf 1135014318145765392) (lf 801731998506172454) (lf 110510650499205)) (node (lf 11745452175) (lf 9298122862643030704144) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192783) (lf 981886979388637242) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599019) (lf 1062957271447494724) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 107214061633582) (lf 972892980581646392) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 981897974504865816) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 8265105228598277226574) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3285391) (lf 6789203534629336137736) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 963856087936303132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827461) (lf 1062954524547579912) (lf 827461) (lf 827461)) (node (lf 3473719) (lf 7305793435686459179020) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3178869) (lf 882803388063301668) (lf 1597579)) (node (lf 1400995) (lf 7896017190651223769104) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 927840487338524724) (lf 119310502125705) (lf 119310502125705)) (node (lf 13577380161132323242064) (lf 945860936248999974) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476770955) (lf 117658683621400) (lf 972886382303821862) (lf 11476770955)) (node (lf 32439284441139) (lf 1008892084880637976) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 9298059838636526469184) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1056891) (lf 14496292944) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 927848737836482614) (lf 7748524331441874059332) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1080987063388209176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843357) (lf 1135026961187029076) (lf 1843357) (lf 1843357)) (node (lf 3522833) (lf 74772159889416) (lf 3522833) (lf 3522833))) (node (node (lf 33537319477269) (lf 117660831383638) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 945832893937762316) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 81369229459476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 115454224334884) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9297996761853464100880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 1008905280631341108) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 882810542271004722) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940491) (lf 864780749122306076) (lf 882798990822244394) (lf 9731940491)) (node (lf 133603213598867) (lf 927840484519739416) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 9298122889031309770816) (lf 5704818709) (lf 5704818709)) (node (lf 2056439) (lf 666607514057605128) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 981891933633462330) (lf 945866977925791818) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 8264952078723155656732) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922144) (lf 9298167939321234718810) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3440927) (lf 1062968268442927112) (lf 3440927) (lf 3440927))) (node (node (lf 270363) (lf 1135039058432458864) (lf 270363) (lf 270363)) (node (lf 17248559289) (lf 963865983540953134) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 122605479100436) (lf 15906726059) (lf 15906726059)) (node (lf 3260747) (lf 972875385979420692) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 14496170020) (lf 13355835527)) (node (lf 12550758539) (lf 900799098364952592) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 981884780365381686) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 107764957872188) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239495) (lf 810743601377476654) (lf 909828284765143096) (lf 3154239495)) (node (lf 31339638464533) (lf 102262634922008) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 109959216529480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8657969249) (lf 891787497707962376) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838659591) (lf 1008911880586788928) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 864776895999770652) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 105012487553032) (lf 1990885) (lf 1990885)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715))) (node (node (lf 1269903) (lf 1080943082922508304) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 7084369478396991160372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 12818284580) (lf 16980484331) (lf 16980484331)) (node (lf 3424599) (lf 7453367392674450538516) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 91264834125860) (lf 155659)) (node (lf 12953329821) (lf 7895990169053459496976) (lf 12953329821) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 8855301945472603127860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960357789828) (lf 95668450738200) (lf 828753596270444582) (lf 109960357789828)) (node (lf 96218744414351) (lf 8855446040869469945872) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 1135009369000935482) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512712200) (lf 864790095440904244) (lf 107757508788284) (lf 10035389081661512712200)) (node (lf 93696104730989123407855654) (lf 119852807913496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569883) (lf 9298140911126400680014) (lf 14698569883) (lf 14698569883)) (node (lf 3326217) (lf 972875385174114312) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 117660831105108) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 85769960718364) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876165) (lf 105012755988492) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 972885281047347212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3252619) (lf 101159096746020) (lf 1089541)) (node (lf 3691372583) (lf 810727105817378832) (lf 3691372583) (lf 3691372583)) (node (lf 13490495625) (lf 1008905279020630068) (lf 13490495625) (lf 13490495625)) (node (lf 1974511) (lf 1062954526560845862) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 123158389325848) (lf 1062940778772955174) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 810743593928343576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 8265069192104676802624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1007735) (lf 118761349439570) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 7748542345840383574084) (lf 14161207443)) (node (lf 1515577) (lf 1135039055815114776) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 131949449314388) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 7305793433487435923464) (lf 3375385) (lf 3375385))) (node (node (lf 10478020867438799962132) (lf 1080983770423492698) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 16108011748) (lf 122610043158540) (lf 16108011748) (lf 16108011748)) (node (lf 3260741) (lf 6789149498030877360148) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 909834881834975268) (lf 13221666949)) (node (lf 3825508361) (lf 7896071233846752313360) (lf 3825508361) (lf 3825508361)) (node (lf 1663173) (lf 1135006070466347060) (lf 1663173) (lf 1663173)) (node (lf 8389550165) (lf 97862910869554) (lf 8389550165) (lf 8389550165))) (node (node (lf 10537279629) (lf 107212853379100) (lf 828760191998033970) (lf 10537279629)) (node (lf 8929061900174174208146) (lf 98964099989528) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672326) (lf 1008911877701107776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023615) (lf 7305577260705321746440) (lf 2023615) (lf 2023615))) (node (node (lf 810733704834072708) (lf 102265521111098) (lf 118761349333072) (lf 810733704834072708)) (node (lf 66524279119897) (lf 7084369465202851627036) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272225) (lf 1080987063925211232) (lf 15101272225) (lf 15101272225)) (node (lf 3178789) (lf 7231790286609372577804) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 581699) (lf 95665565368366) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 7453313349478921994260) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 129756868476964) (lf 7305658333200028598407)) (node (lf 1941675) (lf 8855364976076177129488) (lf 1941675) (lf 1941675)) (node (lf 100949364644900102929432590) (lf 8265123229802647207990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 122609640030268) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 1062950674377441336) (lf 11745239183)) (node (lf 4094074917) (lf 105558753935384) (lf 4094074917) (lf 4094074917)) (node (lf 123709622509769) (lf 981894677983346760) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249050849) (lf 118756382900232) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 105561169854499) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 9298023790048298139676) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 105012487749640) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 7231871351402665394188) (lf 3440943) (lf 3440943))) (node (node (lf 1564823) (lf 6641530507245635469328) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8855256909476329340980) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 107758515421220) (lf 1974509) (lf 1974509)) (node (lf 3440987) (lf 8707745989688981749780) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 93462515236900) (lf 1204357)) (node (lf 15101075617) (lf 783705508053106704) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 900818887158333492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 105014501015590) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 107214597963800) (lf 909818389160493094) (lf 1006739467)) (node (lf 1974447) (lf 9298239956233342550032) (lf 1974447) (lf 1974447)) (node (lf 12396644407632502259728) (lf 9298167921729048674362) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298289549712696230074) (lf 111057050402890) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 98966986227764) (lf 108857020432444) (lf 10805715081)) (node (lf 101717107957911) (lf 138546787287064) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1080977168320561230) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260685) (lf 7453313342881852227592) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 123158389325908) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 981870488727535644) (lf 35738221977629) (lf 35738221977629)) (node (lf 1958119) (lf 1004400582834143244) (lf 1958119) (lf 1958119)) (node (lf 3326269) (lf 1062968268711362572) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 101160438923300) (lf 4630585349)) (node (lf 30239724199943) (lf 819734302656217104) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 8043744285419708792884) (lf 58829979639883) (lf 58829979639883)) (node (lf 942163) (lf 882810541734133802) (lf 942163) (lf 942163))) (node (node (lf 1155085) (lf 13087211544) (lf 7748434245155675324458) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 963865983540641816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1089990970954113218) (lf 963875879145603136) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 974959) (lf 129756868477023) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 107214598504502) (lf 1062957271447371844) (lf 1220629)) (node (lf 66524279136309) (lf 783712105122873372) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 981902374564741206) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 972885280778911752) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 1080987066810892384) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 864786791604420654) (lf 1564847) (lf 1564847)) (node (lf 16107995336) (lf 122605478903828) (lf 16107995336) (lf 16107995336)) (node (lf 3211591) (lf 7748380189865518874644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 105564055560256) (lf 1062957271447273508) (lf 4764803079)) (node (lf 1400875) (lf 864770301345923088) (lf 1400875) (lf 1400875)) (node (lf 1663117) (lf 8265006136212335362102) (lf 1663117) (lf 1663117)) (node (lf 8121000021) (lf 105015708975160) (lf 8121000021) (lf 8121000021))) (node (node (lf 1155205) (lf 1008895937198424092) (lf 118759201669170) (lf 1155205)) (node (lf 3825639475) (lf 100061195714584) (lf 3825639475) (lf 3825639475)) (node (lf 135804250415315) (lf 1135012667536113728) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 972858892499451912) (lf 2105473) (lf 2105473))) (node (node (lf 810733704834072708) (lf 927847087293972544) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639513) (lf 7379535384781250838556) (lf 8120639513) (lf 8120639513)) (node (lf 942181) (lf 105012488036360) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 801717702841630732) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 837748699420622864) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 8265123225404600696878) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 118760074805268) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293521) (lf 8707691946493453205524) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1140924421) (lf 963877532305375248) (lf 7231889380094826070054) (lf 1140924421)) (node (lf 61026049810471) (lf 981863889644453904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 7379562422871689527354) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577650871) (lf 891820484734795844) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 107214061338670) (lf 8707746009480191049784) (lf 11745222791)) (node (lf 101716973740181) (lf 105561169854488) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 9298167929425630068808) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248821441) (lf 747672310303211528) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 900805695434719260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 909832137216704520) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 7231925394598193938444) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 7379400270195359711248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 7379535397975390371892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 111057050353700) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 945837291111841812) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 945849385739436068) (lf 1204359)) (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 1477224663142154248) (lf 9298059832039456702516) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1974385) (lf 891817740720455718) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 105557613084696) (lf 882796791798988838) (lf 5033287691)) (node (lf 1974417) (lf 864776894657298456) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 7600959383852160712768) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227553852) (lf 122610043666506) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570207763) (lf 837769597188259894) (lf 115454224498748) (lf 5570207763)) (node (lf 135802102669463) (lf 1008926169741606936) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101288605) (lf 1080981565829988436) (lf 15101288605) (lf 15101288605)) (node (lf 3408145) (lf 8707691939896383438856) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658630518499585720348) (lf 9298239962830412316700) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 81367887282196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 107756703416356) (lf 2483200005)) (node (lf 819750800901554310) (lf 9297978747454954586128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 8265123228703135580212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 1062942977796333610) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 878297595318222876) (lf 972878685990748202) (lf 1206973497100812292)) (node (lf 102816485367955) (lf 1135002771930857496) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929206034056095482002) (lf 1135012667535818816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591))) (node (node (lf 46731190542357) (lf 927843788759089210) (lf 945864778902536262) (lf 46731190542357)) (node (lf 3825655833) (lf 7379508363183486566428) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 9298167937122211463254) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 972888579313844232) (lf 3490077) (lf 3490077))) (node (node (lf 10805813397) (lf 1135030262339436640) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268288241696) (lf 927837186387722286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 860285395295158292) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 7231889370199221420052) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 89619861536784) (lf 111056043720740) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 7896107262643771342864) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906414733) (lf 927841584434233398) (lf 15906414733) (lf 15906414733)) (node (lf 13724936099872574701620) (lf 105015709139000) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 1140973575) (lf 89620667629596) (lf 945853783786258482) (lf 1140973575)) (node (lf 29140480991253) (lf 864793387331960856) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 9298086864632337252424) (lf 135804250415255) (lf 135804250415255)) (node (lf 8658067521) (lf 801715503818375176) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910023) (lf 963875884313002048) (lf 1677910023) (lf 1677910023)) (node (lf 105565532897460) (lf 837755300651417628) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 14497079391) (lf 942187) (lf 942187)) (node (lf 3506473) (lf 76971182948364) (lf 3506473) (lf 3506473))) (node (node (lf 1319055) (lf 79170474541072) (lf 1319055) (lf 1319055)) (node (lf 46734143692805) (lf 1080959576134516782) (lf 46734143692805) (lf 46734143692805)) (node (lf 1639378441600868458) (lf 105014500835364) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277139) (lf 81369229656084) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4899086345) (lf 1080953530431176720) (lf 8707628905994274553894) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 1134986279256752144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 864793391090106426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 945863680263340100) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 1008901984982138926) (lf 8707755016679445807160) (lf 1187857)) (node (lf 101167217918100) (lf 1080973869248479256) (lf 101167217918100) (lf 101167217918100)) (node (lf 50033349713947) (lf 981897974504915022) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 765686707470549000) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 1135017065582231619) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 8043708243428550230044) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 945860934235734024) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 8707691942095406694412) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 8855139796094808195088) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 837768494790950964) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 115455096930340) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 1062968269248233492) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 882796790993436708) (lf 286725)) (node (lf 6509830161) (lf 7379481334988652527632) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 7896071253637961613364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 129749620613156) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174032212100) (lf 89620666875928) (lf 8707664934791293583398) (lf 79174032212100)) (node (lf 16040452267) (lf 8265123208911926280208) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412305) (lf 1008908577555513402) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599003) (lf 909835982755938374) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389073414974177288) (lf 1135002774548742190) (lf 1062968271664152632) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1008919572671741976) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 9298122896727891165262) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293443) (lf 801715504489578504) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 981870486714220572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827429) (lf 1062924286098661384) (lf 827429) (lf 827429)) (node (lf 3359035) (lf 7453367388276404027404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3228021) (lf 97861903990820) (lf 1335443)) (node (lf 1466531) (lf 8043591143241168617488) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 9298086853637220974644) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723024) (lf 1004418176765280294) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624254603) (lf 117660831105048) (lf 7748542329347709157414) (lf 13624254603)) (node (lf 32439150206995) (lf 1080949679992307736) (lf 32439150206995) (lf 32439150206995)) (node (lf 102157552558725185994768402) (lf 927847081992372288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1056887) (lf 14967046224) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 107214598209590) (lf 972886384317087812) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 123153356161048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980385949) (lf 1080987063388209236) (lf 16980385949) (lf 16980385949)) (node (lf 3277077) (lf 945830694041911304) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 810743598491795502) (lf 532543) (lf 532543)) (node (lf 16175128777) (lf 1004418175020449804) (lf 16175128777) (lf 16175128777)) (node (lf 3178821) (lf 945837291111481364) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 14496006180) (lf 13221568645)) (node (lf 3825524773) (lf 7379562399781945344016) (lf 3825524773) (lf 3825524773)) (node (lf 14698504331) (lf 9298167918430513791028) (lf 14698504331) (lf 14698504331)) (node (lf 1126035163082014898) (lf 882803389875388466) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10537246859) (lf 878307490923020316) (lf 972885283060613162) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 98961684070424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 8265123235300205346880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056431) (lf 6789068426640514777096) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371454885892) (lf 1008908582051905594) (lf 1062960569982255178) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 8855247889082935050268) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450596896) (lf 1080983765390327898) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3473695) (lf 666609713080860684) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 981880382318870574) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 882810540257738772) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 828743699323617300) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 819734301515366416) (lf 129749620490276) (lf 11208417415)) (node (lf 15772115115) (lf 9298059812248247402512) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556295) (lf 1008906378532257846) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 107758515421244) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 101160438956088) (lf 5301985295)) (node (lf 3825639461) (lf 1135009369000722456) (lf 3825639461) (lf 3825639461)) (node (lf 9076798002144061571222) (lf 1135017065582329928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657969217) (lf 909801896485879816) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 8265006121918684200988) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 74773166325768) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 6567788564747913576460) (lf 3309867) (lf 3309867))) (node (node (lf 1564827) (lf 79172890460176) (lf 1564827) (lf 1564827)) (node (lf 15369576645) (lf 7379517383576880857140) (lf 15369576645) (lf 15369576645)) (node (lf 1941739) (lf 6375833636) (lf 1941739) (lf 1941739)) (node (lf 3539287) (lf 882786896194338836) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 118758396182564) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 8043564121643404345360) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 864790092555223092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 801731999512805414) (lf 16175194287) (lf 16175194287))) (node (node (lf 109960827576454) (lf 95662008287256) (lf 972878685722312742) (lf 109960827576454)) (node (lf 8781505959233624260750) (lf 1008885489422041104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 8265123232001670463546) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250203) (lf 118760544133190) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 107214463991860) (lf 945863679390810172) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 123151745450008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119115) (lf 8855446074954330406990) (lf 16846119115) (lf 16846119115)) (node (lf 3178765) (lf 828737102253850632) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 119857706909780) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 1134992876326518812) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 76972189581324) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 8707745985290935238668) (lf 3244349) (lf 3244349)))) (node (node (node (lf 872488965) (lf 3375481) (lf 882806686598234148) (lf 872488965)) (node (lf 3154436103) (lf 9297969740255699828752) (lf 3154436103) (lf 3154436103)) (node (lf 14564270217) (lf 1080962874132299828) (lf 14564270217) (lf 14564270217)) (node (lf 1974509) (lf 1004400584847409194) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 131948911812632) (lf 1062968270456193062) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 819750793317302296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605361377491) (lf 8855365002464456196160) (lf 133605361377491) (lf 133605361377491)) (node (lf 1007727) (lf 1062964968028889170) (lf 1007727) (lf 1007727))) (node (node (lf 12013756563) (lf 1008913531129298998) (lf 972888583340376132) (lf 12013756563)) (node (lf 35737953558581) (lf 138546787581976) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 1135039055815114836) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 7453367386077380771848) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799962124) (lf 119859854639194) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581247) (lf 8855256906177794457646) (lf 1581247) (lf 1581247)) (node (lf 131956832239816) (lf 1062926485121916940) (lf 131956832239816) (lf 131956832239816)) (node (lf 3293509) (lf 747678906030800916) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3539327) (lf 107757508788260) (lf 882786900221427845)) (node (lf 162731479318564) (lf 8043645186436697161744) (lf 162731479318564) (lf 162731479318564)) (node (lf 15906463941) (lf 7379562420672666271798) (lf 15906463941) (lf 15906463941)) (node (lf 8389599333) (lf 122607492530226) (lf 8389599333) (lf 8389599333))) (node (node (lf 10537279629) (lf 963877533110681628) (lf 972878686527619122) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 1135006070465789976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 9298167925027583557696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958111) (lf 7453151213295266594824) (lf 1958111) (lf 1958111))) (node (node (lf 85771907383428) (lf 107214866939962) (lf 1062964968028782672) (lf 85771907383428)) (node (lf 4362543129) (lf 819740899725983772) (lf 4362543129) (lf 4362543129)) (node (lf 17248821409) (lf 9298240000213807661152) (lf 17248821409) (lf 17248821409)) (node (lf 3227941) (lf 7748299120674179547148) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 783705503086870544) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1135002771931168814) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1004413777510744084) (lf 15772246187) (lf 15772246187)) (node (lf 3178833) (lf 828743700665794580) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 6567806593440074252326) (lf 1122313)) (node (lf 1941645) (lf 927820696129224720) (lf 1941645) (lf 1941645)) (node (lf 131405532717255) (lf 8855446061760190873654) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 14497079356) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 927848737299611694) (lf 882806687403638840) (lf 13892722831)) (node (lf 4094074901) (lf 963875879145439256) (lf 4094074901) (lf 4094074901)) (node (lf 123159866687688) (lf 9298140907827865796680) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249050817) (lf 1062924286098178056) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642887) (lf 105564055994432) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 7600959364060951412764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 122604673794056) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 7453232280287582666764) (lf 3457327) (lf 3457327))) (node (node (lf 1826967) (lf 6715317483540607893520) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 819754096281436212) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 108864469516324) (lf 16980484325) (lf 16980484325)) (node (lf 3473755) (lf 891794095449096212) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 882798990016725028) (lf 1335429)) (node (lf 1008911880453062800) (lf 9297942718657935556624) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 122606687060006) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 102265520603160) (lf 91264834306086) (lf 2885787659)) (node (lf 16174817455) (lf 1134986279257047056) (lf 16174817455) (lf 16174817455)) (node (lf 12396716465226540187664) (lf 1080966173204283450) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2072701) (lf 1004418179181199434) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 107214464286772) (lf 118760543928380) (lf 720655664502898824)) (node (lf 135802102669491) (lf 981902372551442456) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 9298239990318203011150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 828737103596027912) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 131954482479188) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 8855446047466539712540) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023655) (lf 860288693293219852) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 747678904554389524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 945857082320945188) (lf 1409392645)) (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 8265105214304626065460) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 942131) (lf 882798991828877354) (lf 942131) (lf 942131))) (node (node (lf 15944059559947) (lf 138549404860440) (lf 828755793951522858) (lf 15944059559947)) (node (lf 102816619602099) (lf 1008901980485435416) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 1008911876090396736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974943) (lf 129757339123820) (lf 974943) (lf 974943))) (node (node (lf 46730922074131) (lf 1135007172595253302) (lf 972892981386952772) (lf 46730922074131)) (node (lf 4362543159) (lf 6715425576528734748700) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 9298140915524447191126) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 8707745983091911983112) (lf 3522841) (lf 3522841))) (node (node (lf 10537361557) (lf 1080987068958376032) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 900815588623450158) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 860278798225293332) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 972868788909555732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 13086916643) (lf 108857020432420) (lf 2617368583)) (node (lf 32438747488267) (lf 9298023783451228373008) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906463885) (lf 864791192066850870) (lf 15906463885) (lf 15906463885)) (node (lf 8120868917) (lf 882810542673657912) (lf 8120868917) (lf 8120868917))) (node (node (lf 1286285) (lf 1008913529384468508) (lf 7453367409167124955186) (lf 1286285)) (node (lf 33538661834789) (lf 1008906378532012056) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 8265069196502723313736) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067577) (lf 8707529810309797806088) (lf 8658067577) (lf 8658067577))) (node (node (lf 98966516703364) (lf 927848738507571264) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115288719541) (lf 837755298235498524) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 105012756471820) (lf 876647) (lf 876647)) (node (lf 3375401) (lf 828739301008506892) (lf 3375401) (lf 3375401))) (node (node (lf 86441664369572614215221262) (lf 864770297587499024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 981880384332185646) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 118757188689940) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342673) (lf 882786895388966932) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1677795333) (lf 981891930814890000) (lf 7453250308979743342630) (lf 1677795333)) (node (lf 61026049810447) (lf 1008885487811330064) (lf 61026049810447) (lf 61026049810447)) (node (lf 999912930287337614) (lf 864793388674187322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1112522164304265398) (lf 909834883244310596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 891813886658396216) (lf 13892706439)) (node (lf 101167217918100) (lf 1135012667535654936) (lf 101167217918100) (lf 101167217918100)) (node (lf 15034163400) (lf 1080973869785677896) (lf 15034163400) (lf 15034163400)) (node (lf 1157563658807279808) (lf 972868788104249352) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 84626873552489231146975240) (lf 1135014321366990912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 9298059818845317169180) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 828739301277106188) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 7600761199080276983824) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 837768492375031860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 12818448420) (lf 7584211051) (lf 7584211051)) (node (lf 3375457) (lf 118757188567060) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 118758664650788) (lf 1335431)) (node (lf 352291) (lf 7379508356586416799760) (lf 352291) (lf 352291)) (node (lf 119310502125765) (lf 927840484922605620) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856946257) (lf 909832139229970470) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5033517067) (lf 107215269134360) (lf 7748515307749944885286) (lf 5033517067)) (node (lf 16174817425) (lf 900805692213133336) (lf 16174817425) (lf 16174817425)) (node (lf 50033618231379) (lf 900825484228100160) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599021) (lf 1062960569982378058) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570256915) (lf 878304194132918326) (lf 14496170044) (lf 5570256915)) (node (lf 100617327796375) (lf 1080983764853276696) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072795) (lf 1008926169741606996) (lf 2072795) (lf 2072795)) (node (lf 3440913) (lf 882780298319200264) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 1008923975214694486) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696767540) (lf 1134992876326813724) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040911015) (lf 891789698409218060) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 882786895388770324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 108856349261860) (lf 4630683653)) (node (lf 1035927981531652258) (lf 7084387473004291375120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698537163) (lf 981883682867068980) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 860288695843356722) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930122) (lf 819744752848519196) (lf 882798990016872490) (lf 1206980094371930122)) (node (lf 133603213615283) (lf 819754091852234776) (lf 133603213615283) (lf 133603213615283)) (node (lf 5704933445) (lf 8043744292016778559552) (lf 5704933445) (lf 5704933445)) (node (lf 2105583) (lf 630578718649188360) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074117) (lf 107214866645050) (lf 118760544010310) (lf 46730922074117)) (node (lf 8120639543) (lf 7600869292068403839004) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 1080981566367072342) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 945830694042075144) (lf 3522845) (lf 3522845))) (node (node (lf 10805813389) (lf 1135030264486920288) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705601568) (lf 8265069182209072152622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 860288693830090772) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 765693305882492948) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 107212047581200) (lf 945866977925742628) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 8043681215233716191248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1941645) (lf 8265069186607118663734) (lf 1941645) (lf 1941645)) (node (lf 2023543) (lf 118760075100216) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 107212853674012) (lf 1062947375842721842) (lf 3154255887)) (node (lf 3557187621) (lf 102260219002904) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 981894675970031688) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034801) (lf 828737101985251336) (lf 8658034801) (lf 8658034801))) (node (node (lf 3691192343) (lf 963877535526600768) (lf 3691192343) (lf 3691192343)) (node (lf 12416630964) (lf 9297996768450533867548) (lf 12416630964) (lf 12416630964)) (node (lf 106994141370981130044981282) (lf 860264503768612872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522857) (lf 945832893064970252) (lf 3522857) (lf 3522857))) (node (node (lf 1564833) (lf 963849490866044944) (lf 1564833) (lf 1564833)) (node (lf 11953940565910847266882) (lf 9298239972726016966702) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 105014769303588) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293523) (lf 118757188403220) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4899151881) (lf 89619862323216) (lf 801731997163995174) (lf 4899151881)) (node (lf 11142328850567594819598) (lf 8265105194513416765456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412361) (lf 9298023806540972556346) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 118760409915460) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361898509) (lf 1008913530592428078) (lf 972888582535069752) (lf 44531361898509)) (node (lf 12148162708) (lf 109959216431128) (lf 12148162708) (lf 12148162708)) (node (lf 12765696389844703002698) (lf 1008919572671791182) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3219847) (lf 7231889363602151653384) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598984) (lf 113262784577614) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 8265069172313467502620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 893029) (lf 945830694914506760) (lf 893029) (lf 893029)) (node (lf 3424565) (lf 882782497342455820) (lf 3424565) (lf 3424565))) (node (node (lf 2214797329) (lf 702640714760290320) (lf 2214797329) (lf 2214797329)) (node (lf 113812943986823) (lf 9297996781644673400884) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 14497079332) (lf 7449960527) (lf 7449960527)) (node (lf 3490145) (lf 765703198936973348) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p30399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c8d451ad876646b22f0c2230bc14a3e022924502994a360bd928b8ff61cc641987308483169412047438e86075a3acc8330eb11e0e4198782a51309841bf5287831e070a942c65b07c64a0e3d7882aa503046c910527f8e5220aa93ec06b0b4a103a078c0f501e200aa1f1c3cb07c549ee2b7802123d549e629786e90a8945660cb9158a4ef0e2c92a4ffb9ff6130c25f8fea9ff73fec262913689730f6425c4fb7a14213147db4fb5a4ee3ed4262909ea4ef130c25f8fb0a4eb07ec1c58185035949ce0cc80e903e949c6370853324d6127c3f487eb108e21043fb87e30a8a071c267526f8b1616c2936c6e124c607f440181ad0e7f1e9439f525584124952935c1890d02127c28152698d120e022a4c52f0a910fae02383eaa4cf166c2d846098c1618242bd52658ff620c64198830a4c714bc0fe854495a30d5419f835115a149862cd85aca49b01140435221879600fc0a2922107c512e632284b898af315c926525f831a031c0e1525d8dd617ac35144b9826612e292dcb1300f229ea92cc8b500f2220292bc38b15c9495629786e90a8a47741df5253830e127c280525187ae173c2bd524f964e01e4547438387620e0a3b4c7970ed1315e1a7833d18ad493656d833715e9492e09484baa49300640108086a48f01140a79245803a021a921c53b0a6e13c2920c05f048548fe2d1859f0da50ac611082b099172e34645838b197548f61ec8129097148ee3448382a3a71bac8e943c78dde0f1a91cc3d9097148de022808ca46b088c2cd823e9037037c1d585fd0dca12448f086270ed7206c3b5523381be09fa1c2c3b1070948c61d886890709185e866922e8c27185c309857aa45f087c04b825e8aa31bc42a8522d8b76087c04b920f04be43368be870e97df4334916922f17ca0d4c5f7522f86720d04607522da19a2b3455f833b158145de1e785bf22ee48a2915c03b244d48a610f809f04bd489e2c083e48f5f1fd43d75199823a00f417884c3233e46640a247298fea1ca2912c6310c5a1b4a911c3550cb548863d8872b8f2e1caa90fc56b0ada1a5290ec5630aca1a528afc5a522bd486e0a181ac88f314dc0778478a4330ebc37a8215078d485e2fe83ad01be09f290ac6dd0779151e29786e50922151a909c3cb0b020f82908c57f006646fa907c097239548362bf869b0bbd482e8be874ca40f1bd49035209813e09723bac8390ee9481e29b82150aa148160778116a407480c126824b200d480e8458249205d48062c3857f20a947fe2bf8585226947f609984bc861f0eac18751d9874e47628fdc03507c10906111806b051609028fcc31322bd47de3cc91f5908e1daa8f9c1df03e2045a8f8c7f90e77210439d51ef8c4e206c3e546838d0a1a0c2bd51ed8b8e186a8f5c2230481457e111915ea3d3092483351e7875e0f1a8f2c1870a09478e2fe8626a3c317f4116827ea30f14f407c9186a3bf14bc10491d90a8e47763d087ff90021ffa8edc3ab066e476610483c0a3af1a040c48372a3ab0ec434891d38c121b4a8e2c53907621a4c36951a98c8a04cc16548118abe47142ef470985c2131408d81468e07164402c83f6845315f42c6903921e6086c0208703235e08a2381d0eb0ea61c243d7874f0e0620442c690f3079640e4020858b220e15f434d83e50bbe46a42dc90fea35f46bc81c51d18d121b4a8e7c5dd239b46cc3a751a9898a12fc7e99105025246a28e5c02f020602f28e4c6fb0f4d46a62b38565097e46a28e3c55f238b203441c8804a387086c01c8228a38316e42ed51bf843646f61768228a37716ec2ed51b98d3617728dbc3e10bbe46d63d591b3905a20428d8c2ed234f1a6c32e4761a34e1d82382c705105219728d7c2ed21d546b633a8171064d46ae10d8228a353441428484ba8f7f1efc8d3c8390f4d46960e0814ea347161401f84c507c94686261811d028d467e2c382f10451467633a817109cd466e0fe81d70a8a1d0442387f6a3331d44393c8190e4d465e3df88390e1d46560b08665232705fc8c8c679231f1cd44008834905f10bc04741578756057c333831102a319e43c08847105d02460ab801502a1023e0488011011d463629b85508bc3166c18c8067048517762f085530bb9462e092814ca31316e42ef518587a610a41f54007800e00148c24125824a048c0fa51878c3211e28c2c6370561460e29e84788f731fd43dc51818d72189c422881b908e206a3d9c8390f7d1bee37d87b2a2ff049c0a947b5800e001416d87b4a03316ec2dc9018a2fb20e43b0517b8dfe1f02861c5bb0b72430a3eec7050fb91ed61b3863705651de638287788dff1bfc3da517987a60faa8bbc43b22eb1f1c3b351738bbe45c63df8839101945be09381548f8f1c243e3516d8eee1d8e4168762a2d704a40aa5169821a459e3fe8721903e1c828b2c16b02de00aa8b1c16d02d200aa8b0c0df0215457e0358242a2bb14e421f8478877f0e9c1df515b81520a14134515785ea049c16550cda19a455c1a6833515a1455e8668c5706662bd2866c347065e0d1456d46c18d821afc1ea83d708f9408681091572199456636186bb04ca0e12810c2e32041455e16a82e720454336866902185b60bb481050cda05a0b7c8664f478092055275cd1571d7200bc0198f469d73455c76280391d71455e0188037007a3aea8aac2090779) (ReplayFast.packedGroup 6 0xdd61c98374a65f0d3c566532d82be05fa3e6c7eb0f994cae9458180a6531c6440b5327989228b45d393258dca4c4c2a353238cda1b4a990c68d070618fe31f86d2a63f181c13e531d8f8e1d2298dc5cd04d14c660c2838b035d4b861cc92e0a5534aa408452f387264bca98bc0df02114c5636d8548a6271ff440e91e2a62306141bac67f06e94c3e36e930d877e4c2e34e88290f354c263de87fca60f01ec0855305a5721892981c20700f64c062a4928b02fd4bfe3aa87b0a5fb459c2a452fba56e05fa97cd16306514bde3498516a5eb04f40bd52f38cfe06141d486db03fa14bc3fb87f90f0e1cec414837506e606b40d7869d2336025c2dd86370236176c406917d0eea157c12e82b10cd2181440252f1877e4b2c08452ef8e6205ea3a1c73b0e854bb60c4868106e94bae0c48504a5d3166c973c05f23d54b962cd91eaa5c705840bf52e18dba0efa96fc519187e30c40c3867d0a06130c0d652dd8b3211d295dd2bb02f111ae2fd846aa5b701f408552d98b4a103296bc1e5022d4b5633e8504a5a710fc8c352d1827a06b2314c1790e6e1fca311c6290d52188a967c1fb259b1b9c1df52cb8e461e82964c6e9077d4b1e37483bf23ba1522962c72102154b0e95c8626a583207431352bf8f46208a95ec6f90f4d4aee39d872e87730d3c1dc52b9a55e152295bc7350f414ad60c3867d2567127c28152b18bf6189a957c7ff10414ab639287f2a55701f4148829b174e312406f86d9091e478c90a810aa5531f2c38d52a78532023a952c60704fd4a8e2cd9240a54316642d8529f82164854313529d8fba1eb294dc67d0a054a6641487f8a52f151c94ad16702154a26107918c8ed31da43a5528588c210fc2955273900a1fda938c70b0fed49ae02d805d03e9494e3838748a467162c2d65169892245a42a3522783ae201a90ac72510454826306847aa3f70a6451651e58b0a4a128efc58b24c1476e1fd84e8a3a719f441651bf81c2042a8dbc6db252546c609986450599467e008801d02a9466e2bf869ca33314bc8cd5177879646da8b0c66524e1455629892528a8b1b842a24c578b0e46c2568c3a723bd055e1a08156909f0ec4944484d8a7249ca425c53124d51a1634291d29093027c8bb4847875a48ca422cad118ad21061d39214907f086c8cc483b8796489a41cc3cb23f520ce2df9208905b14c48f2481f807a467a400c587237d1fd637491da8e1300fc38442ad84420ab21e0c3a7078109f61d6827c84b7087c12d425f843e097a12ec21f04b91fc6102916087ef0f341fb431187560c4213fc3ad04fd09e61d6827888770f3c21d430d87560c32185c3ab06150a061d6828084f70eb413d42b584420ad2159c22105650abe11082ae8f4b0e9c8aa43bd874e0ef21ddc3a707750ee61d383b887c30f2c1f043df87960f7a1f2c3cb07c912a61e884a887e70f341f943f5879a0fd21fcc3cd07f112961e884a4895b0f4425644a787a2129a280c5310a011416298850488d714d423544ff8a6213fa3a2c7a50e891e8e3d287a28f1b1e943c647738f4a1dca3afc7a50ebd1cde3d287368e4b1e9439241d79002075a39ec8010e791e5e40087f08e472004391473590021cd2007c797001d1e563cb87948eab1e5c3aa47198f2e1c62386c7970e191df63cb877c8e0f1fd438347d58fea1f5238bc7f50e2d1f7e3fa87de903b207c40e47bd903e1ef23b7c81f0edd1d6e40f875a8fc320cc3f0477f90661dfa3f2c8330fc920a6420883e8fd721043f5478990821e22402c84710091c2e423870a8fd3211c3f447cb908e1f2a3c3c8470f0d1e06423878090332064414479190321e423e9c82d0fa51f0e41687c28f1f20b43c74713905a1c4a3e8c83b0fa1157e41c855e8df320e437c47d990721f6235cc84b0d71202e42786b89013212435c4807909a1ae2402c8450d71164e40585928abf20142af474b9012157a3a4c8070abd075e3a481d68e8f1d1c0eb47458e96075a3a0c74503ad1c2e3a081d6801f1c2c00747078e0e003a380c701001d1bf637e800e8df31be400751bd843615fc8de437387520dca1bac3a906e9141e29885068a0714c428144cd8a661332267c533099d134629984d088d314d4234446d8a6a11b221cc3cf087110f61e7843c886f0f3c21b44ab87a212aa949c52f0a89150629785408a8714bc2a15279841249e2934c3b124d10fae1e983ea8aa314dc2a843c7875e0f1a920c223248149461129250a4770ec491d524b87b2492a8fcc5a523f1151e1038546a5231ba48ec52298b7e48a28fec64523f9468e1e591a2a387160c8e151d78752475a381c3cd0e0546162c69184851f0ed4147447d8a7a11f2225c3d70895455e113915688ef14f423b44758a7a11d223dc53d08f50c961d9832486530ecc194432b87660caa25ac3d909690e1e1d8838687030ec41c0437f87620dfa121c223048508fe111823e848b088c122515b844a456a163c227058d0b2e11382ca897b0f6425e44b787b212da11ec223047910361ea840c89d714ec27544e98a7613a2273c53b09cd0c8e1d98322864f0ecc19342cf844e0b3a164c22705910b3611382cc84d30894134440f87aa103a205c3d50815101e1ea840688130f5420444bb87b212ea271c53b09c5139629d84e4a2bb18348ae45178a72145a93ec3d524f9467629d919ca353)) (q (ReplayFast.packedGroup 6 0x38329c1c3b3075e0d829bec3b107664dde0998645059d384e1d883b30c6618d416781331c4911766db8ddd05a60b441d883b326ee383417a81271c260b3c2c3863326fa4e0c22e91ab0ea220649c4938b0cb511766ee80390082364422e8e18a7070ec41d98127059e19149c18e24a7170ecc1d7865118a60d04576538987620ecc09382cf0c8a38943198ddd05a6161c168865d270712fc7148e19230b01348c2537da6ee383416982f526f94dde70a8ddd05a60b449c18e2d271236448e1874f23664834704c5bb26ee38229c4ce15270609ac70483671c5a385436483b10d860ebc351869b18fd4e168d985d8a70709b470a8ddd05a60b4470483672706117470c8589008246ac3a6917d24524e129c3c003000a097c8b682b2a70b115c70f53839c12377416982d1076a0ebc6c88039012e18bc15080fd270648bc2a991ab27034e043a95383812e377401c876727031c5c05e537fa3861d3c8d985830bb549fe31b811b24fe0ac43bd87750e522094911d223028949fe19e833f028a49fc32d537d9c2a384c36486c307660ebc71686a30d36316419e8af6a6f70e2c5ff5379812e03029bbc3b1076a16dc2dc82690162387a9bac36726e716ec91753718e261d3a7a3c1c11e8d2ce659d8b39071a2d2a9b7c05507ed4db6269923ca6c3134c211935f8b321032978c0450252054a169c3b107660ebc9b08ddd05a638348d48c4925e238946db8be5107e0d3c9af42d39bba0ecc1d782d326c238541d983af17ca0ec45f1838d07162fc42948b36a6d710b49b3536187660ebc1ac9360a6d318dc32d53658eaa46aa9b0d361075e4d9470953678b1a0faa9b2c337067a2b029b1c3b3075e0d629b0d2f11c1a0ecc1d78ddd05a70b4c9afc3591c254bc61d883b3189236dc1788ddc99e3017c11e4c4d83ba07946264cd98dce08149784a6394c6336466b848914c13366248848514b1298e5318cd9090e33c231fc6430c7d4d7633f869ca6b7084c2a85359a67e112a074c0e901d600aa965d2cb07814d5e0c2867f06e54d56339832aa6a7084c8c65351840e12342a4466b8cd6059c188534f82c21994267534d85460bfa2dac185072616d4988534b857a0e0a9a4c34102be199c188534782e213aa9a2c20302fd04b6098812d03e94c06370820326014d0e10083970dba0d141de5341831e0e12996c07b265934562438cb094df29bc6a68a93090e3452537ca6f092212246884a6f951e1214537533f8c3203e423d533d892233ca99dc04d02a51e263c4879aa59308249644cdb99b62a3c688848319e5336e66d8a6f08fe299266dc48d090e336a99cc18f24754cce1978a3a984b1e641e045b5984a06ba2d9c5b30ac216d2995c4912649459e8b38108a5fb081c97e810aa4e314bc0b092710a914bee03d817ea3f704ec0fb81aca3b330940d64c4d81ae070a624c127058d31160b884e89783038406f8bc098630b341934c258e7a1e2a60dc7310e81303e0c3850297fb00ec1f08acd817a1c643d84a2d819a481248bc061246d245602281528fe34bec1e046af8fe214942948c45189a1abc36d8acd04064a4c40187a323b24cca357d1fb0fe214a46268525188a1abc48b8915145a124424684871892306c612853d0c1a30c4607838d17fa063c99585a70b524c842bd932f8d22099c1c2532187624c82995c6af0a4a31142488631189149ae022926b005530c63f886af0a4a31145168491186147ee3f88525188a47ec92a8c0ea3f71fc42928c4523f630c2956cfdf098a444294cd26b010d47ee357849123f530e694c92928fe31fc461c4b498e621e741e047f18fe2303c37392ad0a4631145a487f1181e07ec94988030f46476699791d89873312414e92ad145a1abc2918c45092231243758c38a55b31349958c4516921fc460781fb25c24ab43d0532b96921fc460781fb25c24bbe3d087ff24f14ad6795909b0492412261fc1fd027a4cac93147f185322d243f88a2c98731abc48b8915091a306c2f485a70b521a0c35147f18fe230c614d8c488fe307e43578491091e311460d9219240e148c28c832d09da313461f8c31159a30e409e92b502c24bbc3f646af8d5e0a6460787f10a4a1abc14c8c31181e2d24566836301220d3c09e8fcea6670a6460753278fca1fea963c13d03551abe3578529258d1fc662286e90fe14b7e3f587f8a58f313435792c725be303c36e87f0a5bf0a6c14886af264e4b1e2928c44a55707fc5d3c07902151abe5168b4903f24aac60792df189a1abc05a92c718920a545d393170e421ff499986e90a914cde1df81af266b1cf43d052c7a5564b7c3579335189a2d249998a2d03f202d451684550a8e461c3fe8c250e42038408446afa5be31349558c0f145a2d240fc85f30a463114963838b17fa1abc13082708fe34cbc56846afa5be31349558c0f169228b40fc8523188a4b1c1c586e9174e037c2a48ad10a3e1fdc3fe8c3f23ea1fa439081870fe2092c42382790d5e181c4248504a66b187415052dfa556303c5a48a2d03f24b843d087ff262a3114956c73d0f2e0e6496f52ab85360a446248ba72556313495693338a463112956d32514594aae5168291174e037c14d8c49169207e436c92ab2626306c98a8c45240e13b45668519186230e403c8c3f256a4ab40855331a5fe0f8a1bac18506e906360c5818d0055) (ReplayFast.packedGroup 6 0x151c71ad2af0c4d1c4e38987009c674b043cf4e1f825212f26d3d2431b5936566d38d951c3b0f648fe4add80c21022415c69303360e12412c39907262b72003c585104a20ac3ba87af000e0f8a704c6dd0cfa4c32702c38905c2475a31cc6390cfe0aca6fdc06b25b137ce37591d09bcb076496b4de18b36368a6b4c0990b7235a26efc59908151c5639387149bb31f7c3bd4dc78436207a04ac09503ad370614191ea9b7b040c0614db9813202f26dbc1910a2d36c604c85b90875368e18982429b371a243514d99843636dc40f4d978d8a1af43514d938cea4d1a6c4c0990b7245cc21d478fa3560e843c7874e98ef00e40198ec098d709940cb837e97ef048416b82b3095646aa2aac03d06ce046c12f876522fa1de43a682b30aaa46aa5f4c50924952f8e020858907c92e861c9865c8e97162402091aa89571dd43a6445da5c21c2c3cc42dd83f64cda156c1210c7612aa052c155013a02947208e651b823664020858905ba46ac3a987af055a39cc41d84c51b810c167048806855b01042c48e411b820b748d5874d07964ebc71982ad098a0b4c10e83b107660ed45f48bf717460aac9dd42ad87660ebc9cf40a582aa02740ef81e7014a364c0e182d705fe0ab211ac2d3043a0ec41da8234855b0b4c6ab830526c6365a11ac237046a1d2c37c85b7012609a2052c155013a02946e3803d1c8a0b5c1378e830b0646ac3a6917d0eea38d408d82d306ce16ec22e82ac814b0bfc0524827801a0aca22ec22d04b5115e168835d8b12010422e40a587620d7422b8dbd05ae2fdc1b380a488af0ec41d782eb17ee30141c580d716810d761d983af08ae4ef41ae8e3e8eef16ec2ef445785ae115c26280a58b1201046dc93af014a37642db91ab1b361d3a22bc2d705a60ec41d983b508ad1d8e3d1883688af0d9c5d0822d17c5055604e8deb1b1a05549c98de51bc20b446358db10b0a18dc63b84571bbe4ebc0528e050b6e209a22bcc770b0a01241688de508ae04648d2445786ce18dc15987770eea1d8c412845698ef012425f8dfb0252469222bc65d0d36381491484571be531ae09a82fe81370acc3be874a80af1ee43c9400f843a026c02b800e82ab36346358c7700920cb425f8dfb0252070417c81549aaf0ec41d983af17c62f941c58b3698ef13146d84c6b9bc20b4c18283b3075e31dc629835318d5355619682f898ef0b4c18283b315a90e961c98c76813b02746c68d89013a4df46fd83a51b1a355c1688deb1b464e746d88d55234e37926d1cd890ae602946ef85bb26fa37ec25f863505a23794413c69b0cba209c6cdd1b32419355e9be83b107660b1c62481191aad35f670e88150bbd355e6fd8deb1b6237946be8d571b1309bc7024d7d8d921b0c13786a29aaf131401f83b1075e0bbc34d91a717fe3044415838b1c3d355670e882a874b02742c28dea813b161c1d293b91aaa35f46c4804105e24df46d18d5705a6087404e4d7d9b3635f204ec2470139366e26293831b3538763d791a29b7f10440474d9b80820b4c1da83af048e09bc1508e6304d6187471885bb07ca46d42ed4d7da77a4e0c6df4d559c3a0e949dc82d3049235546c481131ac13556169804126fa08746aa8d571b460bc404ec09d103d355617882d3049201049be91ab0226355404e8d7c874b4ee46cd8dc705e239ea04ec635098604741e882d3043a0e943a687530ea21f643948819095212ac8d081450cb6197433281610cfa061c0fb86d70cf2465441a80530f2e075c37c809d0a094ef612382d29cf709bc7418e65007a4df473d91ab0ea220648d34e3584d638d28d3c4c30c6a469a72bc2471cad4eee11b82590abd4ee61d983b118920bd416993b7048e365a9dbc12727654ed62b2856d0b6102961d883b501494ece02491a4a763010c0898088a75f0ec41da85c5014947368e685daa75b0ed41d793ab8bda0a829d4c7450fce4d3a9d3c0d105414e9604c843aa70f0d9c9c3517ba2f610ea9d1c01122f14e863dc87488ed316fc3b492288e831e0c3a0539f86c20bda9cec3b107664e6e09382cea733463c0bd5397866e31aa9cac50909694a062629280a7274d8c6f15391802200740a9538d87620ecc1da938d04794e3e3a987af07c14e3600e82cf0ada08fa9c4c2c9058e15b400e8244814b02941345367812e02f2716c3b1076a388e2e780b104d10b4e6c882d29c3f1ca40a34e1d87660ebc4224e198b7e10ea704c53501ce075a37ec6ff0df937764e9833b13ad36de3ef87529b230ecc1da923488bb0f949b287b085a7388c6ee82d305a2117470c8459089a116c7168e1f1b22160c7048039238602646b4c74d0ea61d3c3d98717236610ec05e84890bb51176711845d1b6e377416982d10b1201048d587530f5e0f8420884130832387448b8d689c531d4c38b80c088bb11742628e1926ce1d4c38b8e289c4b01842064e15813e16fc21e4e0d8132030222ece2526ce1d4440c82d305a2377401e87530e52051c9c4845d05a60b44706865d07323852646c38b073232329b3cddd007a0b4c168936723554e2e21485b288bb37749b3845ca71337749b3c5831c5a162422c8e189c27116c0e1445d9bba0b4c168845d007a46ac3a987af0e2e468c7148e189c1b18dc7098e0c9c53116c714844d1b2210a47118e1f26ce02648e58d689c4b047408d8e2526fa))) (q (q (ReplayFast.packedGroup 6 0x78c19354b782e2523c19554b58046053aa59c353294d52aea55872c8c7314bc31c9262a963061c8cc54afa3e24f4a9ccd3990cf14bd60fb92f4a4db04f493654ad840e121c2a454ab830e1c2aa54c56d0ae6186aa1fc1f7287e0ef2a53c13d04020e64420943f8f3a1e84398873d287d5296193832502da47aaa4dc6db0276526aa51c15f2909486e0c2838f24354a2e9459292a943063ca4fc2b70705527611182270649526e0fb92930ff61fe4398873b287f50fc0bd48098fd62022a4cc5950b5947669ab8393030a4762a4bc5950b55184630a8610857f0afc1c15495827a150c9458178a92701240a7549187b20f54271548f844e0f64322857aa91b0f6c230548b85760c9aa44c33b017d521e170902aa90b080c09e928d24c5520e8b284e8a90303ec0fa547f845a3ed2a31c4e928c6138a60eccfb19ce195c60e547d8a2e078c275547b828204f459854798cb21aba61ccc3926b91c4e38980c0a8ef008c00e80faa8eb0adc8d6547382e20caa0b3c167099d51c6a399471168d51ce09d813d185d51c60a08b8aa3e347c4949546f80c211daa36c2b705fd51ae24f84cea8d30e64a0c5467890a080c982544b82be0d04a2580bea8cb13b4622546382d612eaa30c16128b1517e15b923aa8bb078c195545b82be0c3aa2cc3ef0cca1342a2bc6e50a9151563728540a8835104396466b8cd63d0aa29c667068219e2a28c3fb0c35306e60d817aa89f04bc0fa544d8cce057c8c9544ba31e05faa24c59107f1511e0cd8193097551160b88328a70b00740445141a70a1d3a335d135082a45020a8c1510cd5510e0ed84e8a1ef43bc78b841521ed51063c08310838f07ec0e2c399108106ce3f5879a836306c40e281b283031b1c35f86a282fb06040e3817ca87f07340d6543d85e213141ae543b984628ac2438c42a87328c419a8a1c86670ccca1c89d1066a274aa1cc341069a2862199ca3b0d5e0ccc4f34beda8721abc5f68341159550e6a1c834d066a2b62a1ccc7306662caaa1bc35515e550d60338242a86740bc76f8419206950c677690650832414aa17c06b23d546463339191265932be6578487199550b63b183bca0af3ba482b904e8ec71d8c33c53938ca64e4aa15c06909b61032a14c01300360232a13c66702be489aa12c05f00ba0caaa11c6e104061522a0fd02f283e3b7aa10d1b51075415e20a9056a83f10548185309a6121522a0ec0311dc5506e09382caa83349e48ee87a485e70a8c17946398d0249ca061c6390a9102fe33386788007030c00180bea82f109c0308ddea82b082c0e1541380c2102aa08c63702360acaa07c147001a03026d1c11b279d2fde2b285610626368c00e82ce8aab18ec5fb42d985b215523b4c3cf0ed149fe174927ea4e3080c93851778b0245da8d3c2ef234d36f60178dbca65b07fc9965303891a4c0a9fac59527e9459e10391669be70ec46f9540d80760f92a05c58123114c5e10293168a8b14bc2a251e1875a4782a04c6e102ad500e2c4940298ef010463b535787264d5a970c1fb25c1501e0fe9314a4570f2c9154833843e20ca3d2c6e90f4950160779208a80701041f05401a802500c4a8838b11c1500e1c683991185500649d8975072623129ffcf97098a401a12ec0970b7609729fec44301e611da9fdc061084a48da622c67518894fe62ca85970da537062cd8dc0861f199c1874d0f84c220aa531cd0f14c54fde36586c70c8e18229f9d3f30832105c89353f39e72104c79a4d0fa7e64fdc241848f1a1d4fde9f98a6b09022a329fac5c10b1615ea9f9c48d091611fc53653f18a4212ea9f7c06503e94fb6656848319414fae10580eb03e94fa631f82cca7cf14f407781f4914f08040bd48a5914a229c2bd53e583f6081410089cca7c714bc2998d3aa7bf4f7c9f08c0502762bb29f0c143027a2b029efca9d167605045b246118c2215ea8b3c0df0922459c2a34ad18dd22b42236c0e1091217ec23653dd830a0e3c37081fd25261fdc3fc87870e76475c17081ac945b082c51653db841a479a9ecc18727a54b7e42592df0a854f5e0fe81aca7ab081c2439314a7a707f40d7531983f64c629e8c33b06722c9a9e7c63705614f2602193c8a79b3404693848714f1207e10d881f241620ca9e5c02308954f2602f93b8a78f0c4c165801d1b454f1601e8144a7874e143d553c1838202429dfc2f522fd4ef617a93bb824e3d1a9dcc113010d4ebe9218e80a73f012c8bc5169840e45a29cec34502f64adc1de53938cae34ba9c7c7b10e324d9a0a6c19f02994d1e05a8270a66f119496b4ba1871e2e8298fc045248a054a741c19f1d054bbe10486e925de0f02251c6f90946157a93ec48701c24bf2715c53b0a7a38ac93e8e90a623049c166530d8bf61214982c6e526094b669c791aaa5af01642c883f4885714dc29d842b09dd4b063e18db0a4a7080c3c6c6e10cb74a4c31cd2650cf1003e31b872b0b0a0f2c17087090236197432d81f7030e18e415982b10a060e4c0af87ed0fe61e0c3c687452692003c98851fd86aa46523edc5b90fb61f743e187ad087a000c41d51d18dc24662382c7050f59469634b852b033e03028b9c5390a7a3b0605885cf08953a0e34b852a9cf714ec29c8e1c9ce7039c98f4e6583fa4b0a722c11d0c6a494a720c6e70bf608142448e339c660f0271fc6e50922) (ReplayFast.packedGroup 6 0x53bc6e541118ac2505c71284d3022237f40aa84c527f6374a0aac0410ac23894269806110761ec43aa8dc7246e374a088c0610ad2159c2be85310a5a14cc25f8635094a1f743ed87ad07ca468c915802d008236cc6c781551bea029c2388089005604440924eb58b1615f42b085310a663a4c7038d871d6a389402084d31d5e12fc31a83e52b3b4a74252559b8142029c8c155998a6a14c42dc8436ab2f011c216808aab2b026421c44a78a6214cc08e84a6ab2314d42979590ab2718742d95591a806563eabb8494856318ec158558d88421134a675327a8ae4c9c268558b8d3615fc2ec558389221224610475f845a02fc127875f106d47f60ff807923f93f0eac182f105be3f0aac4cac300f2287aac3c07f00fa2742ac2c67109d1560e7cf82e1204956062b585630b61307660e9479182a194c672557faafe266c4e58657123555fea3c89990ca6243aa3cc65128f155f6320863d0da555ee33686d30c8213aaabcc59b048555de3e987aaa5b7081424192daa54b05240a580f09cc3039c9524e5f9cc2397c0fa54ed8d6a19e295bc34f256d17962f294ecaadb0814ab65105a20a12fc87955758cca19e2ab9c3fb23b655c60f5847aaadf36e48cb8db0aadb4b2c08552b780f24d1495b9290aad7058437183c10f3a1cc43f288a709864d3a97dc1ff25f555a695b94feaacf0fec99f476b8dbe037c8f1876b23c1559635a862689c31384034840caac70e6416e5561809652462c691788b43101ca4885a10da5557e24784891825557610283beaab71b7c31355598ada16aaaabc5990b5533662448cd8aaab01f45175553881a01948c147638ec60f02aa8c1dd03ca0334a0a94dd029603a2aa7c5fb0902189aaa6c5a70b521a0aaa5c2d106bd55262cc84270b5d4d2e2c5856b0b5939963728e64973b02c4711934b00552d9e1c68b9c96b32d645b35531898a4cc28d3c57f234d54461329530a9df0704a8854cd83fe53baa45c6df2999516e337948aa88b0d04a2d542f8cea5112251c5a5285d0f461e884a28137088404d5547869e0d445895545a36a0f7a9c7d38f07c1550e00a801d011955061128270aa7f0944a9ec7590f3952dea5b919c800f1614003461b8b2a186aa9dc75b0e6554e61fd8c44aa6f017ca8d553589863e2aa99cbb1176a0e2c5995531832e0e127d3c4bf098a3e9aa97c03f00823e92003c0070cb954b61a88b26aa5717cc0c0552981ce4782a93c59f047d4afe95f94fea13342647948249208d54968448f0f049240b28f4c3612123364c2784ef99df240ec8f48eee9df342448f482471df1424678e8249212147a6126824b202142b685691e91e8553e67a290af049241b212ed20f219a097295fd2bf29f1386604f8e18aa470d9c2aa501da02e12fc80e53318e9616240209330aa3b54741b0500980a601548044fd19f9212fc7e85221823a130491052ff8e964bfca015521860253ec17c551f8602547618982feaa37167c8f555198b3e0a2c8f545ef8bde0602878c4c5098643c2a8bc51f03393c2e31a86371e153b4ea8b8ecb097e3b4aa8bc4c509863ccaa8ad3371f45544e27584f0aa230124a6a550f8c6a1972a86d05109863e7aa85c49f027a3fd2a84c58b0b5d540678d90390492423a961c38b2a0142ae37292c2a11b3d04832824921553bd684695091dea3ba2a84c24b049a4032846d08d206a092478b4ef5848e3bd2569c33b15a5513e113944ea3cb00fc26291e4a9d71914a755507807a3b2aa82d12925ae428aa81c38b1291530e25f835c954b2a94a615501830a0b72628c34118a153263408504a9875324a6153d1840222aa5cfd3d1173e0d4c56b54ff8dce0f02a7ec6e70c494abe9578622a9f7049c0a754f98dce1882966c6e70c424afc9664c9583b607ac08b44cd8cca13325ccc3d507a610c2552d4c9040207ec5524b5997320e341cc8b58973332541c58b98a9ef034423054518cfa303a64dc2cf05fd2e7e9e88c7096bb2e7c1c6839916b92e7e5cf838b193516762ce9450a61327c452b46cf8da21b3c2e48269261202a40fa54f5944211fc50f4c9d890e3272a79d1b11b2528fe36b929293e327c44f98393147d53c61fd84ea96db0e3c1c88b6c93e30e341cc89f0a9df08040fb89f2a9db17bc2bd544fa89e00aaa75c133097550e61739056a6674ccca1c8a54a6674ccc1a3833b14314cce99986aea9730adca5c8382a887510c8c654e98cce0ceca16544980b251226eed4e91bba0d4c1a08a30a9d329544f383391475539e329865714f9030e10386e1091a030aa72c40500d9538e23f8a70a7db4fb452854e187fe01b2a62cf41298a4402a6fcf1b2202105c87d54dd8292070aa3ec6c70d9651f2a6dc38f18e9536615b8c6aa89f1b44367812b289d4c2605694c6883b4c2420e4c798dc60ef25b3cb6718f20e4c66754d7a0860b7c86954d58252053aa69c38d16a953461fd84f0a99f03bc23b54cd8dc21b8c665542d8dc650b2075c0eb00d9532e01780311ea1429602a80532149532610481fd04062a72a63c5c904d144fe9f98f412266105489f54c582ea3fdaa48c59d080d31ee6698b69072631eaa41d49129052d7e1c48395072e2d7aa61caf103ee2d9aa60c01b04d1316e1a38c5aa97f1b4436386cf0d7e52fa051c0a3014207d2a5fd23f048952f65528143159152ee15b923b2973)) (q (ReplayFast.packedGroup 6 0x11ea038cdcb1b320004055808903ca02bc225807109da379c6e5807109da36640558089015e112c237c0010263100c2d840719b9602ac04484550b0a14d429885330a5e2c74098806f083220e46f28ceb0f4e2a1c6b186fb00e20fcc67641318a6214bc6e58b1d015602240f181cb03aa1aac23781311a3e12ec26281790e6a20d46a186571726514c61e832d28b631b2237cdcb1b3202ac04480af089607940f1846e8157372c29a85310a5e076c0ee854d1a1202ac237c46f08f6358c27b4b938d6e072c0ea86ab232511be365846f09d502ae6e585350a6214bc2a68d0903ba134c23d84530d8e1afc298852f0a9a347c6a186510d463512044cdcb1b3214d4298852d0a5e319426b80890896342467e80130156149426294d51ab207d2044cc6509a602240f886d108f502266e58c6529d6135c298852d0396075429781f527ce11cc07b80891a3e131458e8d430ca23514294923b1726323c663817b065a0d048d68c6c998f1adc29886ab0a5e1cbc39a873b106a49d433c8cc7065a0f1a676cd9f085e040c6b9408989a614c429684ed0a96148cabe84bb002a02246428413083235ca642ccdf19de19446764c659b16372c6cc83d7000214d4298852d0a5e115463284bf1ab636946f689a91a1236bc2218c8509d645940228c951afe040c5434ded87ae13b42928db31b86112c6d78c8509d607ac6f3c47b1a4b1834a4b4c8589b611c40fa4c65826a1adc29881d103960754355852f1a3e13b4292852319be2c340488d23170e349420c81790e5e1cd439d8835035a514c33c839318ca0cb4a3a8c849b17161422a8de7097e12943ee87ad23460f9401d8d8a9bcf372c00085310a5e374c2628d1f09da337c20992a11d15372e6f38dca9bb7370c6d79165029e13ac09385991bb5379e28485350a5e114c28c851f087e33fc68984bf1d5e1a6c7354ddb8c8e15ea6e5c5350a5e113422985190a3e10fc7428dcb1a25370e00b8027029d36ce00994b49b5f165c336857a9b33111429a85310a5e1104684852319fa343668586511a19363e14184a29b0f14c42998d188fa71f4c3db4d77aaee0f826b3c0391001358e29a85310a6614bc69983fb1a1100062c6800089c3101ca098d8109a635fa256c7d10f81044600e814e814f20348c440018b16000474280a70222203422a8e770b72483473341118f66566422a8e76814f00046ce80011d0a029c29a852f022212543eb8755095a37b2088c0010221129e00980868873362432c91c2822303f40818d71011e10bc73f406189da481a028c5350a625652000c0a70aca00042c580510f4e1ec43d9875500c2361c6b3959900821f6c6bb8d7f0a12492c6e38d6280c31ea43e887a70f6614d429780612b32125408181111b1e11546fa411180e61e9c01a87b10a661bec29a83f30eaa46f43d995990afa04442b2874b1b860b446f393c11b4a4db46cf41558c6e0b7c15740618a6a14c42539591020636bc6cc8439013e09ac71e40518afa20e46c38d670082484a000c0a709c215942be85350a660004028806102aa0f7c3d386fb0f661f641f99599094a3a2c7438be91bb50556000806100a2138429a8533098a12fc6d987a70df60fcc6f881551d1536cea0192131b6637f401d94ef1b1d000627080011c021e9c909802d010d3806000924d1bb5379e7568be91d35376e27087b32b32376c6fa8db3098a468c01f87b10e561c6422a8d8f1bce069c177940e9bb7138402094030f621d548de8dc3a8061ec43aa8dc71b85138600084a728061e9c3d887550df6162c270924d1b8e376a270c5350a66014403083f31d25044625f8e06800303f42b285350a6614bc08884c5097e1384ac884950f9e1f4437d87a9242600041f98df11b6637f49b68e0089c303f42be85350a5e1384ac783e0822303f42be81109c0f0f8c94e84a49b3336bc22a8e9e894b14c429986350949138602084a78b16381a088c5350a5e1254abb83de814f162c0888e851bda10442be80a71cea105c73f8d71094e1d343a9874f0df61c5c8d984e11b3a044c41744e1882e35c429a8533007213849b380bd1c6e002c1fc85911c36245e02f8dc089c314d4299848f0bb646ec2ab8e3707f2014402c8dc11c35129e2c58e851bda129c6ce84ad807246f473344a79bda371c6e480430382550c0a740a7822237b42708e7d014e37242618d99094d029e08884e11cfa162c7428ded0822245c6b884ad1b3a029c03582491c3512b601986350a6214cc0818e470e9a1d4c3ec8717095a003405e4e47a3860b9c16f82491cb2391c8fc8e1a814f18d402480a70e9a48447334dd780c24ec2053c5690ace14c429987b30fb256642568e770232029c01544e1822210442708e7e9b971a6c73344e18aca15846e54111882215a42b385650ac214b420c84131d6a04446c08e8f1aba3804a0b806100821f6c75684e1246e468c6eb924b008a04a4286802b01e607d40de94d4a46f01842b485670f4e1ec43d987552b323a6c6e38dd7008a04a4221802a822315942b081111ace35cc02087db1afe372e269840d1077007491c47db8a6214cc3ed41118a6214cc0888df10082055474587db897e18d4ace883a82ab01042b2857d02aa367c3ed874b06ba35a42628e8717d2372a3edc2d105e24bc46e5415582aa20ec3d387b32b3211547434155898a) (ReplayFast.packedGroup 6 0x460c67e40898096011c35e918d03b613941ea86710cda148c00085310156263c03840478a6214cc023808909de148c69b44ef8a6614c40448d350ca23462044c04b008e022406583fb0156148c02340cba40e14d429880cb03b6077410784e90d9611ec67e8cab1a162c145be813d19d9032e8c686bd0d7e1bb4274957101550226023841b00960004296808926a64d6c10986c3025a556425d4089808e012c277918d03be148c20d80010a6214b464280ab0112123c2a7860d0195153e1ec957d08f6460c25a84bb08061104013857a89df011c291841b000214b435f86c30a9e1bc4055812d08f612dc258c4030b55106e025853103ba463437886ed190a02ac0778089091e032e6908d470ca23522055c5350a62343467e408994ea2a243288a8a808f012c00085350a6214cc2978d331a1202ac6758089080a100c26f80cb09de07c407780f308e22a1c2478d41008e12c400a84bb0a6214bc20d44b18a5e14c44d485331a660f64296802b096215ec2f1868508c2035c29540478a5e14c467591790a6214bc0238d8100f62c72277c5350a6214bc68480cb230614cc6998089080602ac4d483d900960004220857b0b5e106e6a185310a5e347c29686511a8a3574375957c819714c429780ab0a6a34240008d24811314bc29880ab0a6a34241ec80011bce14bc29889a90a6a34242998d33009600040f59585011213a2055c52f0a62347c02580010a5e14c429a8d091ac64cfc5ea85331a66311463689a907b24ff405581eb22ca05bc23d83e9297e10c4022822d1f6d02aeac291db01131b2c336847500e311042bd404b8a6a14c4299852f00e202ac20d80cb1a66342402584d308ea1afc3638d430ca235142f986a2809701c405585350a6214bc0658d09135214cc69989ab08360004296847909b2358c2018ceb0112460c0f281dd03e203bc543848f1a82012c2958683198d012e27786b122f2012c0e146b18d6239f42628dd28d6312fc3de44ef8a6214bc5438ceb230a2c7403d808f1afe12fc6b840898a6214bc05580cb00e214cc69985351a1211e46b1860d0002022223cc47508ee1b2c0e5c1eb09d5032e03886b10196072c211847508ee1b1c0f2851683971ac4038847908ea147c0e544798846032a0e5c6b1083602ac00085330a5e072c0e8cd3d0ca24f8a0e5c3d9095e18444dc86511379032e35880ab00e20004299852f0396032c1ec81d10a3e34f44de847883a314cc297847509a60742065c1cb0d6202ac03880010a5e13bc63283d50196460c66f81e5137a1a1c28b40cb8156072c29780cb0a3e33d2065c0710d8e145c35880ab039613bc632860d080a00042978979091e147c54889bd019525e6358860d0156072c297851f1a9d1ef62618dc889df14cc29781d18a3e34f20e5c0ab09de01c43de81d5000202ac20d86b10a5e31941ea81cb19be005c4bc894722f222ac0e8852111a9072e03886b10f7a319426c83d503aa106c0558001039614bc3638db7136a25e45b98c810c22191c58b8afa936b0004055841b0d6201c43de81d518ca0f5426c86c71b6e26d428b860d080a14bc2478a430196005c4a388d522f2074445540cb832a06640ec83d50056032caa49204936b183436381cb0a5e26d46488b970c222c845924a438d8e072c297887913f6290c30889e31643191c58bc13d1a091ef6000807101561ac429783d909de134c2578475299e1834308897910f2123c4da472f88ea533c3068a7f091e34e2358c41b015614d4297851f0d1f344c3288d1083a304f40e843f39ad2470a0eac19b25ed07460e881cb03aa0e4c0d683f32575106e347841b015614bc28f8d2a8d1f02ac298852f1a3d106e05585310a5e347c05585350a5e33fc00080710156106c297868f08ea0f544c98cde8d1f183436386cb000201c4055841b0d1e1ac4355852f132633844ca8d270c22123c2578a7728fa36dc28b864701de10145c481d90332066c151944f190e4d5c06583930f0e481441e83eb0d3a174c230468f8a6a14c42978cff1326347c4ca83fb19be51f423cc4af0c21106e05585330a5e346a1f9c4191ccd02ae05585310a66146469a8d87162e194469b85270dda2e4409e8c8f065a0d4c65f821523cd02ae591807109da1a3c29185310a3214946428d0d08f211d41f684d307e614c40e881cb03aa352c5908b95151204f4247807b1a8e05e439787330e761ef4968841b0d360f6c2f680aa964700042768d5a87e714c432883f31645343629a85311a19356e31694969ab334948c14d058546476266fc4752306134c20181e50d16145a632d47d08e91a3e27685310d1e146466f468f8a62146469183f316191a2e345868f0af52e4e30691828d6f0d54299852f0d6e33045c9829900f229fa35bc6b703961aac6324ced86a6323a663c6eb0da5323e35b81cb03aa1aac9cc4c6586a61d8a1f9c07f07e51f4e077847a811314bc2988ceb0a6a34240448d4080e314c4299852f00e21f4c6998523106b346469b86511a691f4e29a85330a5e146421f8d0487e70d545c940ab9d0a12fc757407180e214d4299852f089a11546ce80ab0822108c2178e751ae2040c02a84950fa60fca055c0ab0b6502262478a8701de0222055c071089a372c6cc80010a6213dc2918c850b62166473a84171ae250a4047940508950226a4b85ab0b32)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2254d1f88fe310a2e0c5c10b861b4a68dc15f06824d12688c4010cea52da686cfa905be3f12685c5f10bce15ea64cd471154e050c5654c7b971632e469394691a5d2d9e284852a96b731ec5b38b5b073232625b3c38b16cd31fe1cd8c7e9a1319d41af4d058dde366a67ec4c51ff933ce01d83e099db1af41954ceb807e0f82674c63705652bb65ca8aec904f0d9c413825e99bf154c1f04cd9890e2c2266bc261051d331e821824d1e49312611485ac988319d4a394bff8a1253aa5d9c3fb0fa52ea6abe84ba96fb142425d4b5385be0bb41788fc09697038429a879d0f421cc439181d7167305dc0d081048e83057c3a09444966306141c981ae880b1834202847a846f53cc8d642359cde08dc35881df03ce08d46ea8e131662069c22d8da896632ecc59c8d5705a60ed41168b30967308d46ea82eb1bfd246659c8b5f16da2d4a11acdff046e1ac45a58eab0252161c1d88bb307663124728863705ae1b2436183b508b23d1c75986a31b521a6c5ff803910022df448c8bf117520aa43a68755046a38ea5a5c3b117660ecc6248e5105ae08dc35881ed0d921b0c36683b5075e127427384591d661a8c34d8bff182230cc61d838b093e331c5a58c411c4636da5d9c2d1046e1ac422d8da91bfe11642268eb317663a62663c2370d6232fe22c845b04e12ece1f98ea2846f37fc73782371d662ecc1368e3a97670104400874d22fa2ecc72882371d660d9c91484531d312ece1d883b317660b441788c491ba92ece9be94c31d552df69ba82d722fa1d348e142379cde37fc0208cbf097e3aac9be8e51198e18dc2c085d307960b4c10e86c907621b0c1da869b237a1a8c3a6874f0eea46cca058e991c5a38ec2dd836716fa157c11b8bb2998f0b6c7374cbf9bfe0ec41d9835d05a20bc416f8dd5189239420e4c53b2645043614491ea820f041c0e4810c99571b7c3ce879f10622074648d5650cf1323e1d5815f0e8932160f1838299031b740c382dc98db038466c4c658cde0ca419582bb06c52e561858b1295ab092c33c430b98da0c2c58a852305220a644ee8b95161d0c2e14c89dd0dae3204563830b161e486414d8291065a0d5c5888ab315aa037c33391e10eda20c433c430b98da1b5c14c89dd0922319215fc68d057d0a06116830b061a074c35a82809903194c5894c6d85362c42632c54726260a445594bd589224abc2a34b95a6562aca3c2c35125211d6e03c822d269209443ad878497230d5ca174b7d8c6e0d9c1574b498a1612d21f9c58307e52c8e8788fd086930d241aa86ae964353ac6c94b1785ea0d8a582c49f269d2b360be8a8b84022d22158c12105612a1e09084ab056129fe36595370651290ea7582f8936b05c442249a98076484a05dc03923564dc405d499f807635dc24d499386a250da4c7cb2b069e33421f9c03907e525e62b585630b5920d688b911f08ca446a3f5c56f0ace16b23f1c5710ad216b23decc45094650ba397c2b906451c562c68599084216c235bc18d03851ac66f582d32706395a353c037034e0302347c3b107660bd41634685840208144f145e38bca1a8a2d5c21f012e1be20a2c7150289129e00d84a68a9f2b3441c44ef8852499a270c54723ba53fa259c6a70d4a127c267850309631fac3f1446fa95605ea224c599080d06560cc8194883713dc27883fb0397072c23d440b827630b2201c3fb01950fae1ab921883a3066c349838282631664712407188aa09c2025c3d700e1011e35f86bd2ae500060008519008d00061f585330a5e04c400083fb16324f8c1f5813100020fec35b400187d6012c023841b0002102c09885330a5e11d423b86cb03d6476c28f81d080030fac09885330a5e112400083eb009614cc297846e80030fac023804b000214cc29783d908060fac09885330a5e1122201cd1b095e264c201446f8196346a224c3fb1a35106e0988449085a106a224c04b008e0fac21f8131084211d423b86cb03d603cc07b91db07d60f4c0988047000214cc297899f0c2212cc1f4802a8837012c22d8dab07d604c402585330a5e3604210958d0206032c53f4195832a00aa205ce7f097e142475643eb8a5e14d467f868f0a3e011a098c04b000214d4297813119ae102c23783eb1d1e105c6c0440b8b3214bc29a813119ae012c000840b0022106c297853519fe45e475684bf1cfd106e20580110096000424e917909c2106473f4131808e14bc0988ce10a3e33d43288cf28807184423a847b089207acac2857a826304c40238403095e0f640258001083611bc8bc843f002e184423a446f9cfe104c747441b88de100e023804b0a6614bc674843f0962106c2cc8e250805106e299852f19d2011c21f84b10002166420d44b18a6614bc397441ba7461032098c047087e04c2201ce7f08323602098c047000204c428b81e51ab104c602385330a5e04c44cf89a100021b1c96e868a8263012c23780ca811307942388516808f012c00085350a6214cc2978047011234cc68480cb1ac604c2065c4e509c607ac365847a81570d048c840898a6214cc29188350a46011c02580010112032c1ea8d0d07f6100c20d85ab0aa218340ed820f2306139c2208443089a1b146d786b1002e376a044c0890096011c27381db231a1bc42718523000202ac1fd84b08113012c29a85310d7a1b2c8c681dd0112) (ReplayFast.packedGroup 6 0x259c4bf44e18a8e1fdc29884e11102199c40285fb0bfa26046b188f69103227c71f44e18a8e200c3fb820707aa0f64270889f100a197c27581590e8a037c0708880913f17ec2fe8881924a358c47344e18a8e1fdc1038667100a17ec2fe88811aba0cec270488187aa0f5c1ec847911dd1fae93b874289fb0cec94844698fd6227c2348d991386241427e87fd103a18943f589bb08d2270c4828e3f1102174c49a44fd88d2270c3f589bb092213f244fc7eb137611a46cc89c30a8e150427ec881090a37ac4c444698fd626ec1e983d707b211a40ea851f129e272c36d852111be07f41c98185187252bc2e9889e88d326bc27e852908d124d61e983d729ed11a623488de916b119470944698fd626ec0fe8dd5131211a493c85430e86121c14f888088d3061c3f589bb03fa26643fc873b08d217a41e983d70356227e05a846089fb1fac4dd8999135e37544c483d9139614ac44f888109fa121c4d2849f09e2453244fc3d307ae376a326c3d307b2131489844fd87aa0f646c989350cfa1fac4dd89991baa262444093d50ff61fdc39887e909fa140c0e688b5113e1fac4dd8dd51312220424389990c9a196427b83d307b210447fa91e5226122d63f589bb1102081c09a88b524b205e227ecdd513121fac4dd93d51006121c10380e1133214bc1e983d7097e44ac45a84fd191d386e25f8fe68fd71fac29288df1baa26244cc802907a600641eb88b5029e04f47008e13097e3f9c2328fe49c270f4c1ea84bf1fc538061ea83d707b23fcc7fa84651fe11f2e2628f9103823fca234c13d1169030e19f80c2861f21ec5af853119be1e043858e01061e0624151933912910fbe3fb87cb0ff61f94a2c83ef03a611a2703c6e124c5380646b8cdf10f6061c5af870a9ba70f541ec86651ba537fe15b82f69bfb122c8f14da987aa0f6433286671b5137d61158e60933b14cc298899c9be30d4c0e34b5f81c2037c5af492587aa0f644928d93130121a61ea83d910d137b61ea83d902c2057c4374dd38cce21ba473c3d507b2239c6c988f69b030f541ec86650cce3602182c607060924ae4ce8d93125535ce1cc8c809a97540c46b41218c76048266fc3a7075a357447f4c8584aa09c25ccc5fb0bfa2d7e4c28d6311fd25de070887292e70e648fd9335268525ae29488d692cf358c47a496383f6061c0d6495f853e52023c4c78926ad256e0f486d2921f357447a412182420d9c159916d245120ce24491c08f8f104c2328cf30f7e36c20a6c18f06fd02360a6841112ae008400c808c87a30a6c3a1421b9a962d7a0a6c14d04360f4c1e8911128061ec43aa80290032371c0a98fde887b481c29543d1829a086c014801905da243c0a9889e829b086c21e901f0f8e411c1ea905b07ae41841e99053005200644198f6101320f4435380c1029a3ea21e8c70f0e321ecc3d883e10aa602641e84833887a09ac80f47c787a6414c01d826b1ec110f61eb9061043615dc014843d0ece48a41b282cd20560d9c823443d87ae41842df809f07aa416c3e383d188761194832421b84360b4497f83d520b60f5c830906508ca086c1e880fd01a23d8401d8099017a1c3c38c87b30f62337c21d43d1a492255a10dc3d320a60b444ab821b0e9a0f448d580391f1a044c92443d187a6414c2c191390c5e1faa10dc3d320a6161c1e983d7225e256c829821b07b244dc1ea912707920f4493d90a10b2218d42af43d18f6645f44ad821b04e620cc863828304d642847c680590b2200e404c83d10879256e2dc85bf227209b48634325856e0c9419186c51909255e5cc85670ade16c2491c581107124162fe85fb1312358c48248ed87a60f5c1ec912f097e4522463c5810bb646d441c489f87a60f647fd486f9272364c4d3474392d6259c297886f1ae625dc6ae88ed075a0f4c1eb8deb12ae039c6f68529118e07f46e9896308c2257c05a892312b61d0c44f496392e61fdc4b58967113e05846f68d7312ee147c4b192930966256a4b9c86f1bd637b46ae88ed12ae039c4b589670a5e0eb44b9870a9bdb35cc4bb851f12c6061c29488c69bd70f541eb94ce92e7058444f496b9ae6148c4bb486f9aba0a846b9897707a60f5c2f4846110de35cc4bb852312ce25ac29488c703f2357447680df016a042439087fd0a8a25ca6f3c207021125ae248848712d637544ab4ddb819e17b42304d739ae625ca491c3d507b2364c491815f113d37561ea83d71ab535761498d5c9ba7174c2f4930d12d5372e36f80e1091217ec94f4dc98636090a3a1c743258d36ae1ea83d902be05846d4c92f1b262682434c8691b2621d26d2c1d923cd367ea11885e9b3b1e0c9a44d9b9c6a15026cccd9913761b944e14d998dbe1b844db4d8b841a0f1a6aec2911ab936064608d93119d35fe36f91fc8f9b11ac3e6882c9aef0adc17c4d738ca2256a6aec2951ac6255c4b585fb10de12240708d7712ee1b646ae8d73253d35de4378d5d12d6358c4ab848901c235c429189669ae707fc44f4d71840e4a5a6b1c61907aa0f5c07c847c9abb21bc03c889e9ab7183423a4d5987aa0f640af8161131b249c6c9898c9aaf0bb48154d4b873224625afc91916be4dea6a4c2ed05de0b6c7cc46a18da614545d4469f8d421a7c3694d45aaee125a6a0c2b706c534e61c981fd295d34de89984c51fed34d61c6935c9a4b)) (q (ReplayFast.packedGroup 6 0xc122f4c1f71ab20f541eb8d6308ee23d406c83ad10d116f62f484690ca2238c1ec83d7004a254c0ea89b3030e16f426284bf005200643d2814f1c011e96471800107aa0f5c360898b134e358ca6784771212221406c83ad03f222e46f693a88bd316f423485250ca212fc26289bf1172374c1ea83d9040637b42a287fb0e621f940bd84cf068221ba2dec5e90a4217a42de846907a60f541ec8651136614944df87a5224a11944c58deb1baa221424889c68f4b1944261849f042a269a2f4c46900520f4c00c83d90bd21944471814f117204f47f446c187aa0f5c1ec84790ca2262a2f4c5bd004a11a4014801907aa0f5c1ec86510986254c0ea89b3093e269c23c898b029e22d22dec02508d200a41e9801907ae0f642de912d0ca2130c4a98fe503aa26cc24f89a7029e08561ea83d91b2624e429289bf117208541018ded06824a322dec5e908d20f541eb83d90ca2195447684bf227614942de8413137e33cc45c84f10f4e13246c982150df624e43fd87031b3917a6014801907ae0f6425f84c5029e3fca2dec3d707b212fc3e545418dc21502259c3d307ae0f6489584bf22890c2e344925c853f0f541ec89411b26247a0d6c69b2231009614f8525004a11a40d6865111990a7e23481ad0dae19fc1d4829f09660f444ca89270a5e16f42508d5d0e8625fc47a8607100e1ffc9498203061516f61c6833b283112ce3f581ac8943358c6f58dd511ea21cc4cb85470bfa49ca14fc3d507b2364c046c4f1011906b614f802511c606b4122c525137d06b614f802511c606b42348dd313360ea41ea83d70a5e1b8412289b3031208543fb87e9100a4bac28185f5094211d44c544a1894216f442d83c907a60f542fd860308ce271c2f68655097e20448944245853e009429088e2842b151410188b8835b0f5c1ec867b0d0236dc4d940258aee0a7c1b2846900520084012857507a615bc1ec818510be266c10a89bf0dc207f494987f70ff2200c39d87a3096617a46ae826912121b041678939048a1e940d6813528fd1e961e983d906da0da485884bf21691b0642f829f0bd23574484874308d208544df81fd0dc2266c94987f710061e8c259867b07ae0f6434089b30a2e07940ec87f90e76486c48d91f506ae1e941b691e70d8239cc4c547a590be0a7c234899b042a26fc0c2926d117117a6234829f10be08544df81fd0dc24a4c40187a307160d443d244b383fa1b842978dd30752201425989091aba0e2c1df44b38c0e17f44c58dd5138d085623483a9053e217c4cd8185033e0d94014802507aa0f6429b880b0bd21aac36f86e3138e35743a18dd5121208544c5851901ce06744d984b3134e364c49c88b9068237b40fb813d183512ce1d78021004a12cc0ac895e90171a0428c89b28bd311a41d4829f10be266c6e983d507ae0f64405898b1ac6375428c8909138e11e44ce89b30bfa17a44d3480b88d20a7c42f899b1ba6218c4e385191366202c14a8908901714d40c283a907aa0f6430380e71016201c3cb884b134e364c49c88b903ee323a431c53508d20ea414f885f1336374c1ea83d90bf6202c40387370f2e14644d9884b134e364c49c88b9068237b497a485f8fd6228c3f583d108d21b5c33f8185075207dc6ac885f11ea218c4bf88691bd6037c439486987aa0f5c1ec9199132a146423c8475133a17d491348638a6a0c1242fcd5903ee11a46b18d5d12fe37c429a87a103ae0a4c4bb480992fe37ac43947eb8ca211a214fc51f053d18e633285e99012212a270c20129fd0f4623483d507b2227a14fc52309c20a7c14e89ab08d20f4437088771baa260ca5688030f461e1214fc4e108d20a7c2f4818906ca0f4c1eb846112d614a405a83d10dc6352c16e429f8bd211a41e983d7053e14a44668e070ff21cec23080b526320f4214fc52908d245843708dd50d0214c41d483d507b20a7c6c088cb119e364c46088df1aba22f430388050fee15141018888853f0a7c93b8d5c853f11a48b08dd5011a1fac0fe84690dc206243408531075218e414f885e8c7311a4703880303fa0624298863911de239c0708c8f112118e623486e107520f541ec80df2962056443189250c0e18e432f951290c7381c40181fd0dc2062429883a90cce323c31c86071141217e438886310d2039c303942710bd138623483d507ae0f646cc84e1132e26dc4d691611346364c499888110ea3574481860708f2261a43ac33b28320e2c43a488187aa0f648b089a31b2624cc33383a90c7221d629488da89c3366427089ab10ea260c6b18deb11f64cac43b48758a5e0ea41ea83d9090a14a446981fd030a498c40192771aba23ec07388a924e2323c49544e19b320ea423483d507b214c434084e11b5226545cc88070f2e22044978d931342127c43a48818a6236645cc84691b522014396899512d622b41a0815f25e921d6607896a82cf127c0b344e19b3211a427088751bd622042fd85fd12fe23bc8b08d5d124a237e19d92ee913f1994333898c910336642708875110212146cd48819bd60ea4234897f22c2249433386390a52232a43ac6810a620ea423483d507ae0f64439916110ea21a43338881100a1fdc6cf848508f221c2440c5fb0bfa21c46b1886289c306243408531075211a410384910a8e1fdc270866525be2202270c4e108d1220640285fb0bfa) (ReplayFast.packedGroup 6 0x114c22c9095212648a4905874a8f4b10d41878227044a0dfc2e98271016a060c3d289610dba558a3d2c435044e08941bf85d304e21e9405a8183035e1f2e068829e8f4b02d46408225044e0dfc0f283810d8e071439c91f50fd239848e989550866460a3a1c227044608941c0837f0d8a5172360c22d2811196e2e993468c9f088c112907304924052326c079116d180e125900e8bff310427845e991aa0e2c4a345bd90da21ac1c588608aef0814a7f4575988213ca2b3c519128507162b381c48adf01e444d4567852a1f8a2a0c519089513fe7b48f5704923af2234c1eb051d0ef600f8017010d07160e283f109fe241c21a88eb08d222ec1cc83bd11fa02d4640851911f113fe1de852311f90ef623488bb038a10d447582250dd20ef448383ef0bd623a427dc4fb04e10ef621a88eb0dd211a445d81fb044e08941cc83bd11d20c3c1c088f90cf6320498780b50ba655021dec43511d611a445d81fb077a13ee05a92c2896701e40be4469838a117606b83f18bda55021dec1c5086a23acaa085d30bd6241c1c6867f261d07161de88bb0a5207121dec1c507de23a421a88eb12021b9c11381fb07e20e2c17f82f9026a0cb41de43f191ca0fc40e283ef11d210d447588e5072a07ec48086e709660ef61de87a10e7a49d20e2c90708ba22ec0e288e509f61e843cc873d0f0e11a447c830f11d24d5c17084fe88d310d4475818712e622320e2c907086a23ac22e88bb073207ec1138469038a1e8439e82ff026a13fc474830f12c623e227fc43524ea23aa234c2271aa911761138469065a1174259c43511d60d144464469920e12cc474867f086a23ac1c689010dce11a444682012616210227dc43511d64d0c44644b3844e08940a644a18be6035caa0446f8be609c2234c2250ba6035c13844679b16370a22ec2f911c910d62b48571053616b21f8c13b11190c3e0cd830e87df089c112926887b31b1435e8da5070502fe37080be87af057c398878302f6511409a934c87ab134c6fd43d3807e161493f43d1985a124451143c9806a45da1c3c39318210c3e11382250d260e1a14fc1fb03f221b2122c245072e0e545c7424598660e645a0421589ee3112108c6e71c6507566f281c282cf0804ab488a6823f16141f1408da63a10da014c1db23cd00960f1884e80430e9c0c3845c803300a401280190042080c23486e1011a360432d408d8a52047a012c46900421b8400c811f004a023449f92630a3e1fec4a287e502ce52141a08b05053d059e00c802502be058414f408d811a11a400c835325de0082046c3d907ae075423480210dc200646ae8029011a16f44c88d5911ea52c406f80e71011023623480210dc200640b383d507b2498c3fd8831290a30fc0ac806f12ae13c4275865f0cf100a600c835508d1008600c8167023e009423489951292337c6d5851f1356008443d81ff16be02343a186ef042200a41968341069a479c497891303b2517a108c16712d6047a046c167004221ec5af801903fe047c28f89ab004a25243448dab08d2337c4ca86e306a6195c489802911ae5284497830f184900a629882148043059c08f851f135614c400c8dab19be26542348deb0a52261446b81f7027a061c01083531836039c14988fe8043059c08f851f135614a446b81870032265409e81f71bd626142988dab19be35743a188ff0dde084407391e7065a306a00cc11f0a5215dc01485670aea15bc00c83d507b20234452814f1b26228c234865711260c041b0889500420f4c2b783d9076e3574121947f1121023626481670119085609e846e82cf148c08fc21502ce238c1e8811f094200a41e980191172053c09e8e1b1c01059e0b38245042b11a4328811e82cf11a4370853f07a214d408f84a1004a0f4c1ea83d707b2194432b86550c9655fc4a98dd303aa26cc2a087fb0ffe1f942598435079224e41d58167134e085425f84fb2246119c403421587b20f5c012895303aa047c25084690c9a085429543c987b20f5c4a981d513660f241ea8d93056e269c24f913d099e43741f8816301350f461e8811f094211a41ea83d70ca21954259898b137e358c6f58dd508ea242444289c70bea459c1038d8926090f4608f84690d82047c250802508d200a400c83d707b219444a989a71172075429289b3029e542c47143058a4a053a08fc4a1004a11a41eb83d907a224fc4cd81d50dae2644298867d0b7a047c4bf8d631baa23d44cb85fd2301047e4cd83d907ae009449f81d5132214c408f83050f49047e1eb84a107a617a489585e9094211a44cd83d907ae009449f81d5132226542a087f70fd24b5433e84ff023e14c436b83d10b7a201430185ff10ae0f2432786490abe1d243d387df07be0fbc25445e9932a11a4250899b07b20f5c012893f03aa26442a085310dae1fdc33e83d10b7a201430388f50c0617fc23385e91aba082423486d710ae0f2432786490abe1e9c1ef83e5006a10722f4c3d307aa448a2dec3a7075a243a250c02508d20f5c1ec80010b7a0f4449f899b03aa1b5c4c8867d0bd22654250897f0f9614aa250cd6309420eb447a47cb87ae0f4c243848510e6376c4cb47a58a4a23322f4c5bd133614944668001060b0f641eb8025127e07544c881870cfa11a436b83d1114635640fb85e912fe0c1447a8d5d07320d4ca164305875a))) (q (q (ReplayFast.packedGroup 6 0x21e2038c0011cd1009e2838027086a07141398225054211742f6940104e202d403888c511c2218436e80df040a0efc3d08723045d01c60e280711106037c0138951086a25d414f8273054208942f68271016a029c082871d0e764c62053c0710c9a220a038c435004e01c4436856f038a21b406f893b053e09cc11282a10bda09c405a81050e3a1cec5984071886a0a7c01381c504e60a8422e82250bda09c405a940100e24b8464087a10e4602ec43580df020a193c2df809f1c2a45d412f4071804e10d403880a7072214944624391872210d4292940087230e4421a81c504e62384283845d05410e4628386dd086a071413982a108ba218406f82052aba1e841f88723016a08be0828079110d029e01380a7045e0e444de838d128d0e46117843528021484187838d13621ba4104868125d61fa43fb9292861f225c1a792ee845f10d4a0081c5044e08944ba893b12ca19fc1c886db121a035c13885d3077a0a744b485fd0a42258497587ed0fde1cc440e8625090a255417f82f9145a04d4196806f02fa226a053c071004e10d405388c51276259421a89750db619fc11280d704e2174c9ae88430f2e4bac2908960814f01c411788e1137a035c10481c5044a029a117c6dd061e1e6c414822e8a0f0a743f143bd838a09cc9d5430f877e4b249e8422f8dba01c40138225045e1a742e9827124aa035c46a422f8cfa19fc4a18521118501c60138435033e50041878071030a24ec92a894680e310d4013819f280201c4187822f0f42210c9708965077a1b6c0fe91f0845f10d4013819f280201c4187873d045e1e1c3cc883d25c20ef6112893b12ca19fc36d93d30cb61a72117c7970e7a1ffc21a8027033e5004038830f038a09cc10c82230a0e215449d896526ae0dd4a0393d304ae4f5c8e983bd006e046c4b082a112d203f4242936712aa1c3c21f86f9045e4252283c73d044e02ec4a393d7026a0bfc4858b530a0b0b84811430f80e2009c18787e2877707141398225274e09c2187c435033e5004187893b25c21e843cb91d30acd0c3e21a80bb07760c3c1dec225016a0b621ddc435053a0a7a187c18516621ce43f492d50a32258216cc62f04e102ee970879b10521b740c282251a6a196c16e4071886a009c0cf940112a2061421a897503f607141128071137a1ba416e80b5014f09c42e985ed138a17f4966407180e20a740c2843512ea271496787a10f2e1464a6489b080e3071421a82730542220c1de864d044a3c8c3178070804f10d41138225061e0e041bf87430cf6060c0c7802712ea24dc4d888e1066e07ec05385050fe61e8c1e086e31391029e0e280270e8624dc116843512ea089c112837f031e23841b28223086602ec13882d9072a1f2c053880b22fa2034a05845b200d029e3e58365014e1cfa16cc223044a41cc802909b014f48a42c1917d014d02ee1b280270e8624dc1128433038a08b421a822304de02ec83990051ed648a486688088177009c3a18937044e08941bf818f11c209bc21981c5045a10d44ba8223072a02ec7ff8f6510121c5c22c87530e9641d205dc365245245f43a687650ef21d9c38b8027086a089c3a1893704de10cc0e2822d044602ec8008f530f6a1faa05dc227044620043da80391ecd009e113822506fe063c3a18435038a0eec3d2822d05b2231419b80bb004e089c11283810d8e0dfc0c78435118a1b7421981e5038a141c1e0879923ea39848c188c88a0f08140688860804f0e5c0e2822d04de115418783650af2089c0138223044a42a480590772106160c2dd863b0976429a05dc435044e08941bf818f07761d0c3d282d9038a0c3c1168183070219ec1b2827108a6089c111822501763d4c7b38f65100e1d948be87790e9a1ed440040bb918a0e5c0e288d1044e088c11287df101600e441990772106025c91785530c02155405d8507108e1dcc3f948338072088c11292290132116483a8e290e95202e11182251ffe48a480547df88b21d9c38b87df101300e43f547df844608947ff900700764de216cc1c5086a089c112837f031e0eec3a187a5045a0d94111839b05b21f7c138845310123ffc8058f5324521d9c22c8717200e00ec3f548098736088c404880722fa1d343a584591ed9202601c87eb0e2e1d4c4004807844608947b292291edd1fae0e28273044608942f682a101fa4d9c05e809920ed1f7e13787cb86ca088c112901120fa1154854922922fa1d3422d874b21450b6621a839907361d0c113822506fe063c3d285d304e21cfc3e582d88e7f0c3c1b28579044e009c11182251ffe41bc2c1845b20ea01042aa84bb20f50b6621a82250ba609c41b2822305b2116c803858108aa402c914884922fa53dc406900d106621b216cc5bb044a174c13880b506ca089c111858305b2116c840874b0e9a45f4914845521050b66187843512c214c4113822506fe060c1c0867b06ca071431d85030fe61cfc0d582d901c6323c44d463b8c764e1c2aa47a592420e6445f43bb886a07143d2822d07751e96113822506fe063c1c0867b0e860c3c49089290f4a22fa1ddc2230e8610d41dd82d106620d6484447a583f6320432d930e877710d41b2830f044e08941bf818f044641cc0c181c50f4a231446886dd066e0eec3d087990f2e47d4730884925a91e961119005044a41cc1b287a52136) (ReplayFast.packedGroup 6 0x642bd446f8c82142c25e446785d22064393922288bb0f2c679803b2579026e08d8637013503960728460886b079c4ad42dd83fa0b72202c5810f8d030e33380c284370edc10d43f181c24b6a1dec64116910eee07b840484130824342439182d21cba1b8c1270d1d00060008dd086df000473c436b800235ea1b4c0011bf10cde0008da0861f0004754430d80023a52184c0011d410bde0008e88838b000475240f1803209cc0e280f0801f14c400742dd8db630e2155c1f729290aa60fb92d0854b0e6ca4d429f8bf6519a13fc21f0ed109de0fb8a3e84b30e245b6425786824cb20c5c18b29b908be07b94e084331b8ca4441a98d8a0caa072c5210895009e83c82491e01002600484a1004d038e102871b0e4247d43cf88470d520f0205dc0790209022e14d83608013009c2918008802f00047264009844e08940139269038a0eb4111808b0012005c05d829901c6251c46a887906d60d9c0fc822d01be383c4dc87411155038e05d8299002e071407280e3092208b443f940910b903961c8852f01760a6407280170012022c1138225004e49a40e283ad129621f41b5836701be27043a088b081c702ec14c8225038a17f41f88271016a459c7328860817702ec0048227044a009c934896501ca25a40e285f304e202d406891670b7902ee112802708de089c112802724d200242f480e5002e0714071838b129617f406885bd092202ec27e894c81c7089c112802724d200242f480e5002e022c46188d901c60d9c0e28227044608b484240e5802e00240458227044a009c93481c5053617ac14e82710b7a02d407285e90352230c1b3822d066e1fd43ce87990f0647d418686b5108d06a610281c501be0e2c1de87f481cb089401385eb04e20a6c30e80170012022c11392690d2e071411188c512760d9c1c7822d210e40042ee88170eaa1d2c22d9080802f089c112802724d207141d68223002e03943f1829b053a2484462836910da310406f895d113625bc0b091d081cb005c0048227044a009c934894711aa24b44b2838f12220d5c17b40e3892203442de4017844e08940139269001217a400b92ef06a2237200bc225004e0024113926907160c3a004c227044a009c93482dd002e002448e88bf01c62484374829f0bd613ea071c391038a0a6414d886512621244053c6e526261522004c0170722022c1138225004e49a40e280091186029c071893b05320a6c435881b1295038e0e2822d038a4b241df87a1039e037c07280e30e7a06a2053c227044a009c93488c3002e022c0e282230d5217f43038275129624f414d85eb053a24ec13880a7016a1e8439e884927b2425421f89428013005c1c8852f0116009c34b81c5075a089c10c822304b208bc83f900506de0aac15282570bfa181413b827f25921e840eb815f116217ac84d85830bbe204440b800926c909fe3f18223200a009c34b8219053617ac42a83bb2135095e1138223045e41fc152808b06e20dbc0e28259002e0e4429783ad04ae10d413f87710612075c154815f0536226a184c7710ede075c18486b8886b009c2f98223038a022c0739005004e1a5c11282712136160c2ef880d102e1ecc3aa8e190e964254228909284af089c111822f20fe0aac045837106de071412b8259002e14bc1d686e925920efc3d0879901be039439e88050cd20fc484d8223200a160c00b83910116009c34b8219102206a442943f18be6009a1dfd2c923ee09fa1ddc58310210e46104820703fa231414c886085531b8437289c0802f0b74496808b038a089c112802724d2251c12b83910776096442c8697003e088c00b826f045a41fc802909b05560aa415283bf27723bc21dfc583038a08b410c803323561d343a786f90abe46cc07280550c0a19a42ec91e10ee6164a1ddc1c5044608b47b54391804e089405a846e85bb10d416e896511aa089c0fd8225004e49a44a381850be609c405a80d110f20e443d0955d0dc626e21c8c73d035d0b761138225004e49a416e83911186062428f88d08723089c112802724d206140c3851f12850da649d8185118906a61119005044e41fc0138697043208942f98271213602d406885bb0b0606a442885df023600f48d9870085bb10d41138225004e49a41b488c312761ba42f98271016a0b721b4c435044e088c6208027038a09cc1128507054217ac13880b506d207f40d7873b0f364b244ae851f12de25848b0895886d3495446242f7804e089c23382f6811710d41c8808b12ca0a7c4b7829d044a009c2f581c510da037c30e852f10aa1a5c1d682270432088c37083bb124208b4333907320de41f47ff827906d20aac2ee85830ede1ae440686010c0a157a1ddc6e1053a21b41138223188225748fe889a81170e441138225004e49a40e2808b07162354374829f053a16f406f88dd0f0a0d443ce8799106247d4a76827c811715a42b8808b0b590a7e14f80268117089401386970c3a0a742f590c10bba20543d78225202a007c00b864f1dfa022cacb8411280642fa1c8c227044a009c9348947044e08940139269072224ec0e282730542089c112802724d2071443580df118607f42f58271016a0eec1dec7a10e46041403c889687771e144a64391804e0a7414fc5f3077508be11681c481771e7c40e87a10e46071411294fd0cb64c5a053d2c92aba)) (q (ReplayFast.packedGroup 6 0xc1e007922485bb003c6f942b3801e18fa096c00f025908ce007852e8463003c990421f801e48fa0fac00f23a90496007812483d3003c36941e1801e07d20d1c35125dd02f602193b8800b003400280bc834315b431e92e70655003e921800f1c0502562ab843a801f10ac2c4800f007607a492192d90a7a0784a0b88550856104c748400f9b4e003c42a842b03c214f422a9417012a373c6e6841308ca0684a0187a70f6638641358dba8343003c6da4095838207840219493003a4ee2007c00f0856161442b803f098a214c1f1400f812a10ac2c28857007e13141f187a70f661bec29e81e1282e21540d0800f0f6a392422987c704664cdc3e589171c21003e215858510ae00fc26283e30f5a20643d8872b0f4e1dd40f0806f03d214dc29d85390c6e201c08d83d3279e1c2415991e50cba0eac5d081f70dae003c8ca82dd1a6506863d986fb0a7a0784a0b885710aa14ec29c82a31c3a1ed474684530f8e08cc99b87cb122e389a04ac42b0b0a215c01f84c507c61e9c3d9853d03c2505c29d8539012a06840d1821f0b7608c411984551b2908ce42a853b0a721f1c70c876908ca1fba118c42b0b0a215c01f84c507c61eb440c87a70eea0f2c0f48637100e046c9e791e50cba157c36b823302ad068e04a842b0b0a215c01f84c507c61eb440c87b10e561e9c3ba81e9034618dc403811b0e120acc32e81f70b69068e0d0842b0b0a215c01f84c507c61eac8d987ad10321e9c3d986fb0a7a0784a0b885503d21f2c8b987c70b72068c2eb865d0c3a15642d9842f1d22119421d800b07e9068e41981a18856161442b803f098a0f8c3d688190f621cac3d387d903c201bc0f4811d0c6a4684a87922108ce13048f281f70d32465204ac85b0fbe02540d08699034620ca0d0c42b0b0a215c01f84c507c61eb440c81e90cba15748bb4095843a10ac2c28857007e13141f187ad10321ec439587a70eea07a42968637100e046c9e78709060e0acc32e81f7075608c40d0837508ba02543c547df90b610ac2c28857007e13141f187ab23661eb440c87a70eea07840f487df085e564c42c86990346217431b880702364f3c0ab91e4834710ac2c28857007e13141f187b10e561e9c3ec87ad03c201bc0f4811d0c6a468491084c123ca119c0d1919490bb07a42158585098a215c01f83e30f5a20643d591b303c2216c3ef842f2b2620cc42cc5d70aba1972419c69b10651f7e215858510ae00fc26283e30f5a20643d8872b0f4e1dd429e81e1282e21540f487df1d22101442c92a30606368c3e391730f971f2c71c485b8856161442b803f098a0f8c3d887190a6e14e42dd8097234a45da42cce2122e6382a42bc42b10aa078429d853d0822104c56e92431d2121569218ea690a71ec43d6872b10321f7e21584c5007e07a429b853923423a0ca87442ba75e116421593af08b611343ef8e0288574ebc21581e090a3470c01c9380909f0a7450f484b8b22157a3f9d33708ca4b043db47df83d23adc74e8dad07e63a9a0f9caed162a0e3456f41e1a48607840f98e811d4e380c3ef8dad0fe6113474e47f383d20fcc22c8eb68fbf07840f9845b1d0107ce6c18e0307b610c41f682491c55078670181e903c21d4c0f98e8108b611646d691c31d6d07ce0f4874a83c33a9c7018d830fbe00cc0f981e10f5e161c3f9811708b6500c74047f383d214dc29e8a630c5e0f8475b8e8108b611346d683f31d391f7e20887df0fe63a42421c4310b3216b2420c28304e120f62b285ac906739b473d8e42900f1614403482586a22d7240dc7eb0b66205e2cc843090174b94404c29524c11f2e73d8e2e83d320244058e431bd20bc46e2812705a224540f4435980be37820f4c8091bd2202c72181e906b20c4c3e54359901237a41788dc51016390c09381e905a20b2c1ac856d052208fc3e5480985da14dc29d84f11c0507be34d917683d320240f981ef03c207a49218e5e90170b6c9218e7090130b9c1718de8900f0b8494047f58b32103a3f9cd83082e3a9a3f7ce1d1d191fb62cd85ae8fd718bc91947df8a7614f422447cb9c2e09246b7454f8206153a3e3c53b0a72392c70e8e968f6b14ec29c8e531c3a3ac23d2c65d0aba483239fc73f16ed1e0e1a893968ef30a5411f47738862499a39cc73919fd1da67258e4f08ca392235bc2010d6d0efe0738607077d1d9e2448cfe8ecb199436f91808e871b6c981473fa9a62d821ecc82515360e3454e402986ae0f64a5c83270d7600a239cc4870912349a397c04325311c9e2518c448983047426084a88e3b20ac16746b9a33636c48b891c08d6f05849ce469d830e47ea313c6e50c4d01a603493ee8337066c349949e8353528415b84fb03511a3e07b802a8d17074c0bf45e58bca365a342c0d3018e12f2341c187253606cc0e34669892235c2327c2951c4519369d083f48c773d1489c841922a115c62b8859b0b3201b401546258d0e1a8a062c0c5022d006600c8b9c8c27006468545e5803217922f1c0190bc5184600c868a8c1300646d74195803206522f4c0190d6d063600c818c8bbf0064aa845bd80324a922c9c01925f115ee00c954c8af30064a27456f803218422b4c01927ed159e00c93f481d3006407445538032184a297c01924d5141e00c860889fb006434144fb8032458a25ec01922c900ae00c802a8943) (q (ReplayFast.packedGroup 6 0x12443b3498394964bbc53b4981970227f42438b9692ff44cc97f906492ef15bc23d497580764e3a4b9c2b7070625be36284f492d74bfc7d34969912a164a4b3d19d29d61c9a4b2c0152489258617692fe92bf129c02280870b262c5ca12495d83b6070a2a7c4190a9d00860fd80208bd300242f4495b840255aa432c4130b7d1076246841c8c5718ac43249598dce553a4abc1fd236d08de32182368263109c098421f8456087a4aac1ff16951d7e19f875e804314c401048c78b76231a3a0c3ab0e81254e36f92b092a33444622494f86aa29524a6d1ad0476523a162c19305890f7e4a5894d0b020f7c3d591b323764704864494da15e452c8a191510b7e432a4a5d0c7225e428489385bf226515062a0846091cb407c472906492934134803904b209e16fc80b45d1801217423c1c78318a60cfc65d42ad855a3764158494786a20d3c58548d991b20d3c1aa8ccc928b32f41cd8b648b2752742c9434d869a32ea1a2c347068a2c4a19ac335065e316a4a1c45d09cd22165cf8884858b00241628384928304bc0f0493f9b724ca48e0493d801203a249dc2bd06fd0b1613382c507050e1e1c38bf284b3096463f49399c460afc92849378716320a2e8c5070ba124d6312819c926702b41344931825a14ba0e4c1c903d124be84b904304923c92496c60f2a4d24ae33882ce92531a648f548818b5212820f3c69b110106460c881e6924f07ec1e0492586860d4435748cf8d12233a490c68703d10686a7581a1097522ee0a4814b00551fc60b087f083cf079c21a818f1175033e10580cf022d247e77092ff1e3d247648e824d0496401248ecee1048e3bc248dcec91f5e09247ce490f85a6243c12582471ac9245e20b904a922b3ccc1588f0892271604aa285da922320543d7883928063b7a487c2d31ad609246f1490da4063c42485d1412355242681c835d21e519de12682471ded087e169821e83eb15ac2b9867703e91c9e3938c4091c32384574835115fd241e8f5801b10b5144e44a84f4832f15b40cb85130056064c90f490583c602cc27d490383c6065c321832a92030bfc47fc4b91ff508de1bd812f059d066611b84f0832f06640cb869491fb0bfc94382ce91f708b456b48f9824a053a47bc22d1cc123d61a488f506860d2c57a48f591ea1aba336c66d0ce123d61aa8351158123be1d881e091db0124215447f883211fa27ac3291a820caa10ac21509e923ae092949291d313ec1b048e786aa0d3c5b548e5a01e416c2df906091c741042df903e91c30d541a78ca28b7f16fc04f846522f64cda46fc009005523761d984a1112a0acca5248db9e8a093483644ada0c23d8482d849788ca36c4256849691b354b457848d79e86093483348d586f20be2469c5970ced23461ec8aaa919f1bac35148cd85660bfa465c5191d81232644a832a86830d041a68bea8ba3174425048c58dbe19e2461d47b1532050c556488391063c72460c5992b0919c61d881e903ea19c20f6c6cd03da13a245ec6c5117922fe87a8f1d082a43f245ec5d1112922ee29c8694888b1184222852a82e7006c0b948b988ba48e2221c443230522dea388c9916211036007840c916b1a6411e48b1912a07a2456c31b03d1170e2e186718d1a12820e4c1c90ce21282455cac906822faa42cc85919991f1e68687c7290d221662a8885199922a634a81e8914b080c4eb48a394d2121453b48a18a123b0244fc12d2471226e7a684bf1e9d225e5b38460912b19cc33784a09127172c0f4489199fa44e2446c1c924a105ce0118172854b2a5c54782a513fd2226159915689bb13740b948878c861a52436c86d110e3c842098f1e910f105c20c9108866b313c19a8ca2910b0d045784883a1ea106488148819e1e438420a90e290ff439c787841921c121f677d90bb083242e243dc0090dd615ec35148798b46372243bc22b05a60acc1908539094111fe2c08d45107106fe9f6847f149106e60df81b903c10f461e88c2e90eb54741b14873a08221a49d2487185e23f1a437c1270f690b1616284a090db44547928415221921ae632836090d34104232903e90cb52a42b34863891a302a430c1270055217e02d946e90bb217442f89d10286273242fc13d028227b242ec9dd144604ec4fc46178c2e4d9a42dc611100d216619a8c5490af099c2e8470f806e1ca438b940e867332c419c8c6082a3199c0a845aba6ce16ac3874855a9ea28a2429c37704e120ce1788fdc8f6b0acc16544818f6a20cc2408d1e90671ed4611848b1841201e2e5844a8fdf54fc1e047df993a291a3e5c7cb1a26120c54847cb891a538a1bec37d04d1051601b81451b711f1e1788d0c8f6b30646098485182d1da60cb872f832600aa0a8c22d067e0542395c48d15a11c2641594ea883b1b84103807d083914165a985051f391b4e20c92028d431824a414029856e00a22e2d2510b8a11821eac41f07a91a7e078828e8d33019c03181e08c7f370413845d7890a278a2a7c0350a9d17061708da282a7008c0a945b5808a10aa2d0c6e128a6463c68d4559815a07822abc20d250d01a61789530801f003c034453d801e4a6229dc00f0e5d14e600785c08a6f003c350452f801e2ea2296c00f0d3d1306007957a88cf003c9f440a3801e028a22ec00f2af910ee00785a08857003c8c543d3801e4faa1bac00f27f1) (ReplayFast.packedGroup 6 0x31142744497892e18c414d82950c3a2e5c58a86039396180c11449cb846a16c4933859906ea44fc47090f31e36441c880908f21f6160441c87a70f561bec8d9933713964b5a5cbcb970b1a125c5ccd26716b52d4ea6f8b52972f125c318829b052a18745cb860391c244fc2518602972f08d48798f1b0452441c8808fd30b0216c4933841919d6163c2cc8375211e1e9c3d590fb214a1bec8d983f5266e272e8dd846321fe42f413580b10a1d1126aa9844891b7169c2d480090af61844295449791a211345cb84971e8212b61269064892f18b4468842108ea0a6c5cb88d9053a125c243894719620d544e5449791a22e5c22d84210822187446d84ad049a3ce476184971e792e5e4688421082218745a9cf1b220e440487d845b089a3dec5a990fe95cf160c8dd45c58b8a09c245ec0d504d6032422a88bd0b25244677c890d0bba160448848d1852a10c42518b5a87b30f644688af707162b9a5c0d01320e2092477d4b5d8d6238c473188c71ad525165ae8944969700745a54b718b9a1a5256dcadb235d2db677385bf1db5255e979895696cf04f476a4b65a0724bfc8794b5f88f603dc97249139df2244c4864b5b8c06540214fcc6718d20a7c62e48778b1a498230ccc95108a0a3e44a832881f3186407c828e847708ec43b4b5782063b7a5a9c103092d2d2e00d819d0d31044600881109693529491a4817902e48ca598c12b059d2c5e2518430962b0134a484b0580f207fc6e54ad7867e2b5a274d43509d12ba612490888cef0bb4873446d88da038495446038cee180a437cedf05be0bc4782886f1d8d168e34c92e489cb46748af84e309ca168ca1a4add8f7a08f4251823f02de5612301c6031dd92b6e17382e3208d21c6438902c957f04ac166433186920d2c19847938ade11d2387c70f0f260e7254dcf53034e3e5a4fed4ff0782522c6a6494b98ce2f2467f95291a4d25164fe8c7d072633520d0c17103421092122c245128a3012403c94b19c102be05783b306c1143e230850f100d02be05789b9811e261614e85b2874b2a6c4c283a51979252e9778c9e91c7127c3414833993e339c1cc8b708ecf232c2304469a02a238c802442d8fd64984a4c846926a902be057836287bf20cc82140af815e109c1ef8361105e31121efc0af094e002421383610ece10b421785a70b52252c02193c909f6319425089b907bd2a6e6468984937326e492343df8c6218bc30e841104d60bfc18b88ff0b8e0f7a4afcd31171a474c691494b815e1d9c3178a9b25d216a4217842d06c2109c2088abf08220d84168800912be09c444a85cf12952afe31782d1129609c417f82b70c9d2aae15d82fe95370a543b349cb93962bc2472cfa72a191d9e16880af084e1044196842d085e25e441e8a9b0ece4f2413582d108aa23923b3c2a1267e1d9a4a5c94b12fd1d9e4b284a701ca491c91c85411ff61d9c4bf4a9b885e10b421384110fd6166c54ac26d05a2114c4724a6389720bfa4a5c94b25fe4184836905b080a3d824a5d053225e3e341f9913891cb252c97f88e492d725aca8649bd937a298c54884891a25298e242849114e126860af8c629203491c2f4c045037a06dc29e40af86c617a400480af010a020c08a810f14c600ac058811326d61182432c637204d17a60898271015f09b40428083001204540878113015e17a4092802b031a114c059484da5fe1b5625f9062815f09b4004808501060454087842706c20d8c531802b015e05c421289a1109a14e6a7582fe815f17cc217808501060024087811506c6298c0158361029e0bfc18a81e1015e547c1688427082214e422c85671fba443403490428acf219497f91092216424c2df90be8a730d8c1b08085021e0454531814f05fe0adca8f85d3053a0cb40378b5b0a72463436a86bf08b20a3c4809533191626140f985fd03ee4afc8ca8cb48a73043c0428083001204541b18a6306c2053c17f82bb2a3e0a7437b85670a71219681f9015207a4014432904094d33eec7d78fd90b7e3f6a531c12502560bfa282cd490a0906460c881c2947f1b9436c8d2a94434344158910e93fb2d745b54997932e46aa481c51f1d8114e618a812b062e07840158539120607a2025c3fd0095272e4eb848715d525760f1895c9393193c13849c79f523fac4b08fde938b065428b49c38bae124466c49c18d9622f24d2c9a50d5d26fe59084f0937b2a546a784871a2d250690f81e8825704ac4a04425a33a10946c949bb88f634924dcc043036a06ec29e49a586aa2692477c12f025623bc164433186622b6a4dbc6890a55263657c8c1502762dc2490c98d2805224e37789208b8f171c44949b3971627e42488b88896f142425b49b1a876560c5108485145126be5118c1f091230ba4d6c20b250d26ae16d82ed204d269e0be82032515175e4f285d713b51b3e23b8475267e07740f586ce934b0cfc55f49978082265a4d1c1ed039122c61d988b0934353546c9499d8ad6158c2b985c4933746b45ff8d92931f264c4c74999964e0cf4638440f8ce619d444a8441081d265e01c803d1e9924ce0c789329317262c71149958d36473a4c8c47b0c8f1b2c36386470add1c3e0d3870e931b472496b498b83a23b02450c8a108c120f62b6883c93130e6463a4987844a04cc9bb8265005526165ab8b8f071a2d923b3d3cd1306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25462ef85bd0541251e86b912d0aaa442a49bc1031ac9245e25f905e885b4204849909f2a4641d2074c1a1001209b41378361085a013c17f951f05720c542c584532466526434f82a11bca03a40598570885b0d8413682f5122e0a842c5842c922f0684137858b2466498464a93548c87190c9a0437b83c20dec55f48ff89f60caa3b2c7650d5d236e46d91aa91df3d64081904291bb117491e48db89562882460c937194922f657c807914b522c641594eb07020dfc32094468bff17fc1b04237a71a08da44dc0791599220e79a90a10492414a43fca6f0ca226f243ecbcd14f634b49958d2890b32164a7546d393661b4a2cec4f709e20024136859d1b2626fc42cc82b236116762f384010b3a0acc3094237847e22d411b821e8ed70b6c76e470f8e1e2e523b3d4eb1a1e46c20d0c0af0342481c217876a8ecb2e8c6148c2f1b0e26bc1d685fd0ec91c3e5c68b8513f22e3c366c6d723f919b62e1866d034e1c3a336cfe71f623ef47f285bf1fc5170e7c38f6d1f0a3dcc2df8f88832f00241c0837f032e170a2cfc03b1eb912be25782db1aad12be86a82df208d10964c089fb09122dfa0d0c1a1015d072636286cb0d9a0722165c8ef059503e699f915f01f106860d08411254d06863b5866d03420f461ab80ae834302bc14c866d263e259414883c5078609bc2f885e703424ba41d98951138e10944bf83d11ff6526445c442587be14143b38b95027626cc2ab8c4d107a2afa0d0c5e70be2002413684f10342109441584af0a1646c430988b10b3e31023b5d2a7015d19b6057866d254d1c2638493768ecf23fc28246d3971a2e2c5a78b330ed627e2336c0af085e0a44678835f084e2a521efc3df05da0bbc7d245db81620de413445c586a22aa22acc94719620d545cf451791b6176a27ec6110a2d136644d84c52a690cee5b9848716dd0cbe19786af18160cec5f5446789fa1a8a197c859065e0d1c63843dda842177219ac33507b91116054855887bb1abc5f3833b18010eee1dd89171dc50eee20984191dc9092e093846684632c4c5768347158d079e00d854083bf18bc14d81e7108a1114378862d03be50bc27985a90012169c14a88dd0ae6092c2e241e783be08c4279824b088a14941ee80911d72013c0ef854d08c2148c004861d04e21d9c71680b10c9e0eec25e802b032607842388c1d2866220c43f81e723790f7600484450de2092c316823103be13cc29193b50a3218741688b9d07ba15f4292942f0a7e09c4a9082f9139600b41bc830709b22304a1988832356079e0f391ce87bb56042d881c9243e2354138423183be092c31685a70b52108c14a84450de2118413887671c464944118847a8497077c14d824b108a50bc27985a90c5a002445e424b83be092c279942f04d618b414d84450de2187429280d52a4202441ee902123522c8c61c43dd89e650bc3368883286621f42dd8bf3121a0f74369491396a64bfc486424b888a14945c08091016a02940ef84ed082209ac31686f10c3a14645d0824b122514de26a8536989f104c7664c39908a1b4c489424b96463b4c1258fb4984b104c789486390c62872611d23916452dc666e8a67090e33d2437c37916e105be0b7886e973b1ac472e8d6b08324bfc6f14b5d840e46da488c5bb17e524262628ed4920b13147a8486f81ee5392222c4450c5e13dc0ef46d3921a243c77a86d31dbe21bc1ae47df8fbe3282437c2d110dd236e8da83e0911b07ac48244c1a85e13c2222c4c1088919b648894791225130631780d70b4e16a43168631052a077c278846104e20024711866d24a1111614d862f03be13c4a178845173a02442d485a70c5e18c431684110c3a130423088db111a2d7492e8444898318bc0ef84230b52169c318862d0822002430e80b50192035405284bd098212842db8908973b18bc0ef84f10b52169c318862d170209c423088db111b38b44464b8181aa5482489cef9122616ec5c0423183ca08c25b3c1f913c5269610381fd13990cc619889a4888b16a400488db088a07225abc03500823b7a42dc5cf0162216c0e44b53a062404c81a90030b7e40ca484c91328f2244215ed51107020af41c2802b03c607940364773852a128a301c00909fa497224bc29523d5077e24b86f125122d4c04881df009a54820efc2950536125c0ef88450de24a245a98091231a076c31680090c3a1dcc2d486028ee7516c3b988bd065211842cb925104e123064868ef91dea13fc2c092ff16ae267a0efc4970de218b48c681df0a3223045d0910512111dce251877292132d4c24b86f1251202441688908918308a424b86f1231a076c460829515ba18b40ef851916a6002430e85b10822250c2db857324964414489494391821284304894296a7125c378918d03ba4a24316829b053a2e7438a847b16a623d44228ba9089a148c17d82b7129e308c473807916cd308e5cf83d910692d4e5ce87150c3a2d4a5f9c583239a46aa5cec29b052a2e745f984a3086244fc4704bf38536125c5ce8ba9052a21143de86f1231a076c47f83229753551c576835519752e7614a8b5b0b36128c2188b9c9743117425a494f97420d3c4a74ba193ae0d444f34b9f928e2baa4a2c94506aa0f625cec2290b610b5617382d51db92e5e88884bf2241099e13384a093970be49cd830087c716049e183e289d3) (ReplayFast.packedGroup 6 0xa322edc5cf0bb517c61d788928bcf03344d645e5844e21822f1c3cd0c99006611280188803088c48343ef87de179204dc2e1013508ee00485e2843726c45ce40b38166086c90383af08b217c4148802d04760c042d68599120210c211dc41115b62d941a48b8e8437116422980b30be60a84136802d04e608ec292821b2a420c04022881a8437024447a821b103d08ee22982a1230e116401685f1016608ec32195210602004402284310b5a10043fa423b88a60a848c385f10bce17cc22c80b30822148411d4643882223d442182e31362291211dc6f7005a0a840048adb12fe2d944d8884504760be230ad3cd0c86228a2cec3ff0885154e171917f20410666171941b204103e6446828e816717cc059859d01f218545348301248e066417c82a104da17c42f382d108220024229854b0a3208ec42291df0846244a11dc3b5057608ec44a83250aa622a230aca692431167629280b289670d4c62843ff87fe27b20e4c355096506661f495208167108c0e4826d04de17c42f3819901f200242ce83e9089e13c4a9080b306ae0f1430a8a1e8b3b17c42f981c9033203e4016830105f2049c930883d09e214ac5c8871c8393108c0e440b383c607ac05941c9833203e400485f30bce17c453486f709e207242ce883d2932272c8e2852a8b3b50bc6c9894d054110964c08425092226042ce84248c87124439c419994d203e40cc830127b61af4136820d075e035c278800908a614845a78a4303d6108c275419981f213c42298a6901ae0c040de800904da0a844a883b5169d03e62148b8103222e04016841101f20a440cc8b8f06922e744d88091005a4f6c35e86bf0be216b441e8947160d06665c08091005a408407c829104da2e049ed82c70d764d0426084a3033103e61368b81005a17c42f9800905422f9c04886f7054223d42088009173e190c5ce80f913612f9e2f986f704da00b42f8902101222e7e16384c104770a2c11d42c7824e0b1a5ced03525fe43ba321d1ad09e10b1ea0d8643058d2e0601685f3082209b41718b81243223d4292821b205a4bfc8704b81805a0b8c2f8841117020a445c78349148a26c42d6949908a62c1a5c7cacb13a22b249958aac970300b420888f505422914174c2e913612dfe06a804e934b080c4d24b738ada19bca524871897e543a174d56709e10b8e43882e705c60ba47ce487190e20bb41778f9a8cef19dc17182e720852db608891ea8cef19dc81a4b5584c24c42421d28f10852d4e816933121c12d2e78888b1897e3c6210dc21b048a22c4591481fa05a3f1c85b881f21c929167e7903500d243ba4d7c9af05da0bbc7d449f1a61227c4522838b14011856a6a870905fd0ff61fe861508e92c1e1fe847494d3116401649af9fbe0bc4823442d935e10b460c4765a30e128c3b2456f8ade460a146c28d0479292600a9384943f072427549f78c82138a4f6c66d08f5271e1788fd6935f26bc515848d188526be247848b145126ae1d882c6888700ac33684428e1f1c3c529498983ba46324b7c2b712de0e024b5cb4b23d5252e1bc824a928f106c21f924a8d9f388c367470f8e1e294248cc06501f516f62de81c291fb2d144f68491168d0a9615289e6918312d47fd487f85ea0742090cedb1dce3bac0908edc90fb00d401f8ec490b30684088484d818e034c015484986264e223b6cbf518020e2c59e476588ee11d407b951a8e7f01e455b41c383ca07740e1437b862a0c5c1bd843503c1096639f88c104b226221c3c3af0762086a12cc36507261cfa10dc3871232086c12c470f890a1244524438784360e1c48c468f891232b22ebc5d7160e1224592467b845a28420c5c18b11f919b6079868e8b87424c1248f1e87130e245aa459d890a27da2c3c29906c5159e9aa8360885b287c2488c1687af12fc83441979356535a016c197005a0d7a14fc29106c506860de81b703c1065e2d98197052200b41b14197832e26ba0a9c01302a5065e8ef8411076600b40d0800904da0d8c14c83c50b16108c9a59233293222541ba852d0cf6114c23a819709da149428c83bd012209fc3b283df172a1c3c09d8a6905da0e6c14f807914f909fe7da8ed3049223920cbc3b309e2167462041918a4a02420a6cc4110b2364a016c02d0b6503a6784908104924092016c1a1102e1044074835705220f1414c83c3076e0ebc0d0800904da09bc2e9832d0b16108c9a59235107a48cca4c858f0b2e0dd429684530f2605340168b95032213b428c83bd243e0d9416881970ace09fc63b93310b8619b42c38d6705ea1d3421689470df6092499b8f2c84ff0a7c03c827f14f10a7e7728b6d16a509fe92d80790dbe28d43af8a0a832f2dbc1ae906320ba406c31a858504fd0646369887d053e07dc33383d724a61db44a5402d88220b4443f84ed0a320ef490f836505a221342b38191005a3ed4769824912d500b61b282d105ea04440cb802d138e161c8d5842d128e1d34124917d24523bfa0c8d2ff122e40744248465097e41620a6c3af0a5a14840c8814d243d21fe295887f0a1621364268b6fa09e42741248f3096a73bcc4b08ed8829b0bd40a64b4f836e052c05981e09627292c4fc838b14812be65258a7d073227e254ac0090416177c08b40b3816612f252dc2491dfd271e826901d20a2048481245758aea0d824d7c1a1102d)) (q (ReplayFast.packedGroup 6 0x163411a82d307660ed49b591791b1a02946b280111bbe37bc20b8a07045a28ca1d8c09d0b1a08d49cf43398672223458543af9ac20bac6b64235813a10a411a4387989a533444942a78c2e0a9c2d5409d813a0ec41da8387075e18bc1388e2308c10ebe1da83af01060a8228bc5bb0a2d029649b8df6813b02d404e80a48b4736442d14b498b362d225b9c2230a0e183c5b9892c924f1b9c4934c4f80be248e041924c8ec33e7c7d8882f04923b2a23bc66d08ed14f605783c30a7903e6491876101f130862268f228d4f16e404c920d26521a9a07cc367013e03e257dc07915f530662a8852a930326047c149a182c2268260bc3bd1ff527ee0ff820313f5304e5208c8719124cac5d849818d363e523d2c69b0afe1e92382c0810aba2602043c083010d047e382811e9347304c20c89a29827313c768470d87ee19762649394810315fc32e92832455002e081802f0e1a1c64040800b23951dde34d857f0b761ddc4068827a2fa1dd441349fd883220e2413c637104d212e1e6884a916b11942dc85e286330c6445a403198423e940188ee892770cf411682508af700242bd925c9203206462b48898b0646aa1b8c37111111da600487688b93172460c43ff8b02470200fc01f07fd1ed636587b4821b018c0864193832624ea451c9010a7e228a4adc1fd12b5033e04180ce857b002415e485b844a216a427d29113f914de29b88b88a2f160428b43ff80220ffa224c5990891119e00484668963140c258934e8903305c6098481090e213a629c203236d111e223930098a301348b54c4d83ee07e40fd89d698932474a924627821648543134c21806600f47684afd95f627642488afc96b327c45ac848d04b12e7670c91971739251e14d80ae921f251c4bc485585a20d8a364c8550906123461040958f661bec02a8465012a0fd2361c1291e8d027604e936b070f4e0c487409d8d861b2413786a3075e02d404e938305f207041c3453b8a7630e6417823486fb105c1be4c1d81ae039260cc2870c352fd616f8f0497cf18d42f14a5b94b641d25cfc5850cb924f649e8fec95372a6c80242cb85660b2a5cec03926cd2e062dd91c723751da63b4923082e705cc2224b178d8a1af410f8b168f6b1af418b87b48ec712345c046398dc60d443b143a9875218e2062c1db03d603125c7c293016518e634085310c7118a603f82010dce54fc18245b582c207dc2da813d0c512e06370807d252a4d425b3c0b519092d861e89240969f020c213808e93db02cca8449c78c5a27b2417c083105d26262f6802c8d33160420c851687431a64abc434d8f220e821a2c15324bd08c61188989068a0d324c4c6af06a63012342c4e700121a144ae420984120f024a0c0b30b6524c614a92e49183081408247eba8c623023f1c3f900aa0164779474385da271a36dc29b06c51ac604781de8c57227c0f045f3a00a0b7c83f437b8296013a165c37b0595043e2b28561278d011e08780468b6b061c95944e3838223aa0f6c4e303da07a42c9c50b126115e614e808e8aa71b6c1928742888f1ff40e992c4864b074c97e4305869e0f02023c4ed07f6011c4c4847a8467131476841158dca121495c8952821f0fec35f86cb09da510a042c50f08c247b40f440838106109c4c24083853a021404140f98b76097a041c29901064dac05780f911ea2d3a07cc0af0602020e0418235053a0212041c299053a020c042c42f0b65020e1198085053a020c2a984110b65020e004811502260a4c97480af021e0494022936b053a0c942d9897901060c1401580f91c46111c138858b0be618ac3f588950dee250207cd4f70b1609b407c4553815e08cc168936b108a2d92119c04526d60454087800902a608cc1d783b326c61ac45f785531bc6397472d833188264bfa119c1250b6a06dc1194085a7fa26145b0933f25d2043c23d86cb010a164c08a80830af210bc2ca86d1053a1f8c015812505fa0cc46244b61853202ba3c4c78925c1154e1688552969f43cc81c943d1fa52c861709410962f0c6c11f476d8292052c3b64b0793820caa575c5ab04f9271e4e3903c83ab082c0ea40e781ce14d43a04ad39ee23b0c1248f60913f135c44f486f856621bc0f449a59d820dfa49ec1a71f1d1db649e81a087af0f5c82944c38d121bb435143898eda26941ca8388848b2d2c1224435a4ca23121becfcb098643e2056c0ad086a17341be4a69964246b2522c5852401290e2149560943f43a425f90e093ef088c035802a935b20ac682852a935749a4a8b49359a0a24d2456c28b11592696a6d8b60934710547f749818afe35f23b5c2ed0ed525fe9af913e8e0b161438248a38412228a480c209120207fc528495b83ee2d9a4a8c671049525369748b16928f18c42e3467b8cf628da483ca3b045a2852480c20911462bc23c6c9a50f191c3e0ff807904a654ec0bf468f8e1e32bc248868e91532a142438d06914b080410289dc9147081c45247b593561ed2050c0a101f5224e9f28a9c911b2b4c5754861937a194430a48438c1227dc4d142c580460b14134481f840a4b2c082472f86fe31ac397481b86c2077a1c3c3b3070e2fbc72a47f58fea10c239cc3d900f227c2059c62f01651c762448c5e89670b8c9889020867312cc19c43bb8776415a2dec0090b7919363728dfc8c870d4c4ad428d80c6) (ReplayFast.packedGroup 6 0x10e2270c5350a665122254c50d0951120e22e868d2496135428581e886d710544dc836a883b0cdc186836f0b0a1314028c0510f7e5032038c26f066e0da40388d670e9a1ecc028845306190ec61418e2284af020c066c29911ea033454a4235a4320a8210cc5f114d1041603d81ff0ff61ff4398872102fe074c1d840c3884610a4016842f03bd008610c823504ae086430e80c3179a045c50582050dc610745e486f115660f0403c879d0f421cc439192e3178a011c2768bbd2512038459981050a4614645e78bc70732008220ed2ef04af086411a8351179908665e58bcd15660d5455982191792045c50585470ffa20743fd883109222f34aad86b5118908665e680c3022e282c10c8bbd008e35fc5e24219822e282c5828bcc81872f345db8ab3022e282c03d80c3177a0384241821907621c7c39887e50eb2095ca308bab178a0d540e4825304a20bc41158b91174508660618bcd176a1b8c08b8a0b177a03845db848306a201f4ab640c384322edc5e68bc9022e282c20e83ed01862eac03e82070dc22acc27b8355232a31145e24219ab262f2c10c829b09c2146c1858bce8a3717ac5da44e1976a2ec4a99838d0a4e2f3a10cd593179608d410c832d2b262f2c30683b70a3613845e7451b979a045c505820518f21e643c3879d0eb22edc293807d0c720944a74865f0d5a19941158bab05ba2f14620851b17620a8c4464219ab262f2c14d8bb50c1a08645e784e10bd70e642928b3289c32ed4292851916662f1c0108d7284332f2c2938219176a045c5058205179a1b8c5e588f111e6146c2f58bc72aba0d4431c8d970f3243b4330866305ba1e1c2bf8b8125da2ec210cc30b2a65045e44f829d05262acc1a78bcb09c21e7c40e879d10621b9c4568bc9179a55d433c8219178a1ad45d58621022e2edc041889309da519437684a3179e1a6c84c41178526227c1db829d15660d3c5e584e10f3a20c45e686e72aea2f144568bc904322eac0b886790cbe084c3cf881d0c5225641158bbd065203bc06880af022d22b6149889f053a2acc1a78bcb09c21e843ff82010a8a2f32205cb0f08162e22453cc2f272634b244fc29905262ed2449c4ed26a522368eb8373030a2e1a437c13b00090c665be8460813b027418c453d813a14f242dc09d1661216604e88f882e702740b94849813a243a271c09d09c5111604e84448b2702742c94085813a02121d0c09d07411db604e876c859702741654805813a23aa3efc09d113d1f6604e88ec8f1f0274437472f813a22b238bc09d12511c1604e89508da302744b5468d813a2372319c09d10b1068604e81a08a6f027429b424b813a092a315c09d1285185e04e8ba0837302740dc4607813a216a2f4c09d1171171e04e8abe8b5f02742f4412b813a04aa2d5c09d0b8d161e04e88cc881b0274206400f813a003a297c09d0a5d14b604e852c81470274051445d813a117221dc09d087510ae04e842a87a702741e94375813a0dd2183c09d060d0ace04e82b2825b02740964125813a04920f4c09d03d1078604e81e08adf02cc13844cb81064a3a254c09d0c5506fe25481bf0fbd12a63ef848d27d911f66908d2f197235cc5c544738a5611544e243b5813a52a422e43b3813a111413443b183fe4c1a1bbc36303bd0dc634d8ace850f027417a81270f6a0ebc1b8831504da09ac1d88287076620f44bc931106f20ddc0f481e12932186c2c6847308c10ece04e862d12960c1a1d8c2f50b0e18c41e2883d16aa0a821b8c2f506e20f141ad43af87860d8a143c09d04c20a1c12543959e8e09c21b8d15706e218b441e438594f634b42488d2885a710fc23e42b5809615ba153c2ef0d361c1212ec09d0d7a1b14365838504950596175803d0f1d00b6306933f16bd00160b28fd70b1a00149cf81651fae10a47ef400582ca3f5c7a5800526d63b22002cfdd02ca3f5c00287151fb100167ce802d1fc200141268fc700de246c8e1825d056a3eea12ec055079a040c0168fe11f3a00141268fc723860b44037891b007216ec916825d054e0d9413988491f810ad614182d324690016037802d1fc23e7401c81651fae16342c1874d0ea61dd438b8fdd020635a490780051fb63eec48d83950b360a0c92892351c4618cc181831306ca0ad47e041659fbe05944178ec8858b002425082690d1a0b120b2cf9d02ca3f7a1cac24d1f8d05961ca816508461dcc2d9439580de3f6420a824d12363f1c97f82d106be0b4e189850483f716342cc84210b5d05961248fae805b3f74016826f1e9500b60b28fd70c5e162c016826d1f8e3eec7ce80970b12153c764808301661fb41238fae82cb18bc9b591df123504762328b9c806f00dc08e8be507322fc208ec39b072a316201bcb4d166e0e5c5a84021a5c21e6c41487a10f2e1cf43cc86dd03f60e9c2988e090cfa258c8e99451233600dc1e78099238218d408e893f101a1ecc3ec8db10952038401084cb02ca201437c860711e106be30684491ab5051633e818703f61e8439e879712c606bc96a85030ca604740a2423585362ed20f8c00904d6035439740a59516229a04ec3b1187247cc61c83b1013a029411a81f1275a0b4c6af8d85089a35d41d783f285a70b4c12480a4846b02941698c39049235e20f8c235162a0272052cdf703e21b440529183089a0272052c3b1013a))) (q (q (ReplayFast.packedGroup 6 0x16ae2b988d30b55212e0288802908734944d246918d22215a34ec39b0d390dbe306836e8feb1b7c8f1409d83c602723f6c21d1095164e35d85928a771b9c29d433780820cda2e4c62d0b911f160f587c4803f007400f47df8a5226aa382c6ef1269089e11387048fbb00a44b747db805225ca2a9c48d0aa51b1e1db884e8b271b1c2c94699806a1a623b6c76d28291f26208897e83330b440cc47c583b61f7a19ccddd067222123dfc8f5108a0adc19147b3887e1d923b7d43d023919ce90c84f08cdf216c17f43efa97619cc33783ee82f71fec3fc87310e7605ec0e681aa8e8f561cac442a9a5c20e6499a82a88e8b013442c474184e215bc937470ba63609c22cfd19d0fe9145e2d38880894b129402080391f1112962cf904e88ef0a4c10b4413801211da137c4a518ee3b8c0178f5a848b33d49778ca4807700ec75e826f1e3a09ac77d803b1d7a3c442c0861d237620543d7824517c63b7a122cf110c3a2d2c262811d0d863b7c1688041122100ee0ef8f110c3a02d43178631052a0a6c3b98f1d1e2e48d4789802d080a104c78a803b1d82388c45086251aee0914787403b9df600ec28b8f1c876b0ed425d412da8ee04b2082c48d020a4d42376c0150a5d1b3e2b6856523d62322364c4a32a4e11ea358c2ff06c5191e23a8477024e191a355c05f010d0d6e14d835a884b109409e82fc8cf311043c944818902021a032d36d0ada19e49b080650c651a86269842326c200749da9238821f043c930468d8a4613da0e2c1c50ede09f2066c24d123a1a842cd82e70d561a34317950901662e3c0668b6c8d1b3cac346861d1e3e010448f891110da363c77e468d8d1a16ca355cf1f000a13141ae8f1e8d430b9c3558ebf08b211343508f2a8d57290c79446a19e460fcc792468d8822247a2a7c91d15d23c3a228d479145d110e14882690add1056434904285af4cf467b414382862632114c4f7001504ee25f811e813f02449ef811c8017002c78d809f26d643ca04fd10121d640e44b082290822104c95090fa8017002c03782291731002e208809f21d640e40058b6505a20b5c17590cf2776047204fc06f0129002e005809f0d4202ca04fc00b0c5e01bc11486aa801701bc04a910720723dec017806f21e62d6c20a921316ca1ec416887192202153c0058dbd217a067c09d8dc1233e047204ac09504521a3204ac41508863dec358862f220e40e42c1842121f6440430e8f1b04d642f404a845121fd02568e0809f012a2032358c4430d923dea221d1010c5e441c22690ff1e3600bc30e8103127e160c81c44159e36105488084170e2a43ea20ac4111e3643cc20a86b1088643ea364c229273d1ac611484152aae43ea355c7ed16b51a860418229053a1a369308b5a8baf174c64242fd9386175a111c067044655e2121c9dd16222bb47208b0284470c7c0b481710d1a088c12180670bc24b9443b883d04e6308c08b82fd185e2b1c5118c291afe1aba346c067126113be2c684ee8447166c03392e51b82048c0f581db04460a4c14a89ed04e221344024679884650aa331cbf51dbd090e033859b04860c7c2f090208cc3010443e403f807e00f4a0e4639a8e202440024629a43e0dd229dc6e30dba354a089c1130a75005e168801705c504ae18082ff02560c54167462792f21a82310cb291a7a35fc6a845eb87fa356c2d6444fa67e1b3a0fdc2070c4d04767e785eb1f9204747a48a431fa5047608e8ec70bd64dac7e4411d823a3f342f5844d1f91047608e8fd51f36040c01785eb1f92160c49f956f0c3a11940fd8fca823b17ac7e4858d0c5e3e6c310826d1f7217ac7e48f9b020610847e5811d089d18863f682491f59113e2278fcc8a9f025c2c4854e8bd717ac76384191f3625847e345eb937210bc7e94535860e20f2188c22d108e1ad418844a5807600d40208eba828712940a18a9e8673121c19c4533853a16a42c686b08a63121c2ac451b82c251aa286c07903ee1e743d087310e462ce40ab4507a5f6074c95544e186aa199c68d815f045a51020a1c13d02862b0a252c13d02822cf2240c05b00ba18ca222c0090a0e24aa221c77303bd10762628fa887cb113482943cb833a07821b7c00908850dae1e583cd224d0da64ff8a970d062a2219dc57310850cde0199506866b034c027432fa2ba14aa192c33526661234197430f888a0672186c6c909010c2624886e100f20d5419293008583008c160826885ef0cec4fa421f843e47aa170c0090a0d00060008c1a83af00043a041c580021d1a0abc00103ad01c6000870a80a300043a2401785961412000c017066e0144038830902ae0dbc26294ef0001055e00b845b066d01c625f807080a3005c19b805100e3116c1b7405180e20c3c2bf8017066e0da402083e50f4e1eccacc84550619005e038830f094a0c240e2836905c20dbc0ab8001025201441868bff096e005c26982df05ee4bfc208836a80a315fc29a843900a10b8622684e10619055e2528309038a15fc05a85310a660f6c8d184c5083a1e9c3d6850917fe1bec3ba88191a32005c26982e10b824da417b81571619138629a8db10f921d5438c84a5061200e46e391c31c1a143400044a589c20dbc252844d0619129629a8db10f8a1f74252843906d1138601d87da82af1aac27081568a1b0b440cf8c50887336c43e487550afe) (ReplayFast.packedGroup 6 0x48c41c0812f0b6645642c680d50ed227dc02f8430827316cc2c688930a5a0a4c4a6412d8d1208ea051c4110146166c14a84a325ce499c2c6868d227d03fe00d850e81572bb456f838b1545028e208868d0c5a03fc055862f0822116c89f8d970dd6116c0ef93b5053a0b740f486870a520a6c1b083630146148c45640a38b32116c0ef80a303ca07ac206832b09ce092c29c40a3900a0bfc09582b901460f2a08bc3570cdd0416ab0913e81ff10442bc40ab8c5e1bac20886a3119e02ac4e484608157524400982950e1502962a688ac811f13144d1407b811e30bc08b80a500f62e2c58885370c720e3c6828c88814b01ec5c5808f185e34bc1cd86391621023e58880a514f201e469680ab067e023c69786d700f62e2c0fc944c8157023c6978d2d00f62e2c0528a7918d22c4407f8cb906ae00a46448393030a19fc3668d1d235a0a8c1b9878b0ffe09dc90c8d26811f34b40528a79162203fc03c8cb9011e31a42918d2709c20a44010408f86ae023a03dcb1102720414697807b0dae34b203dc07b1a4e2c440968ce3014a29e40ac8c2f07d634b40558c6882b30b4408288a680f734b40828d2f025a338c0528a79162201ec1aa8552820b04b46718159014a29e42938d271a5a1b840e68cb91b160cb40828b10839b34b41db8ad1065a1e0c1a3808f185d04b658880a505e6073469380a514f207fc0ac9219052201e4196802101be042c38f873102fe04b40af83eb18d104b60528a7903fe073469386f500f20564148802101be042c38f873124320cb4107817d25c604d468e851d09da011c684812d0d090bce07f8cb8822f045c65c41cd814a29e40ff8159022e32e42948d2f262a1ff439082910042071e06f8ba682b302940ac81c7197105660528a7902b2338c24685251a4d05661488529014a29e401081591a4e01845888d1d1a5a07fc0b08355243201e4971872d114e47d43c08357062231a20acc5291a5e029429f86150a42348458880a514f201e41038b5d0ff61fdc39887e91a5a0d5468d817f25c631a40ac81cd1a3a19d4a78849d253504e665c80a501fd045e05281c6819f024445b811c814b0a645888cb90402029469785231a4e1ba42948b8b24c6200c3d18304814b0f1c690867d19721b7434b8b11040203f446183c10f3620a405280cf171611f41cc81b31c1204e4a1f40cf8012177c06740a599721b744618b1104020f043cc87870f421cf41e38d21185e0e5c34e8b8b014a04d42f38e0519110296588820107821e648fa879d0efe045c56680a50d6e01bc0af8d1d145a31a46808e61045609241798c40878f32e445e85210a3e146463d43b98a6e09c20e3cb1101ff29e407f8d27256e0d3c53c80ff0e56081403c8d2725221e8439183ef076e0fc207fc34f076e14945c583b9078e03fc390879f038d0f1e1a78a79040a0edc07f86dd0732071c3cd8829078e146469081b30cfa1ae470443c7869e071c03c83a712aa05640af816118d2347433a83c6877329e4286819f076e148c1dc450d80f20d3c69386e9103e074c95b40ff94f201e465c834f1a5e08141d385231a4e1cac94887a10e460fbc56880ff0a1a0fc60b08d1d2ace0a821f7ca791a0218548df43c787e2338c27684e7093a1a0c28c8d208773146423e40bb81be02ea047c08f07720f1c65c43b9876e2c4429483ef171632241c583b90f3a1e6441891f519720084150952b1a5a0d3c37185b30ce655d468e4673976650bc6fa8d00878f023c0108b110a522e2c0fb829924320f1c53c8d2703b6037c03c8d2d06aa1b843b1800b24fa338c3398d010cea46b4a78851f29d5023e04782911971023e1f78c8916220d3c139811714f214a45c58b1105a20e2c03c8f0f011e4dac2088b5287732c4410083b8918732e445ec34f16211cae693872b19c5092e17a824a880f134c20345138a260d8245cc8950f1e2322456c3c3042d14de31782c71281145629b8515279521be1cd886e9157256c4fd46c98122217408e423d917a01fc03e89dc80c708f403186c885af0b5c53248a18012145a44fd431107120ee28583068b8b171454e481792761d5c8fa878106210b2e1e182ca8c3303842fd81fa8003057c00041398272466c49f42a9830e0aa21a9cb6704f909161a98a67053209121a9c619048b32941a982448c3333d414d830919f1117e269883b26c11166251802c858715cc1618268816703b4059445388a612342478b2488a7279424589e28813131476242c995422d8c5c1864316f50b1e076898484bb272c16440ed81da11644c440ed858e0a6400480d108b2102421180ed05c60972204c083053a205a163c2c7053a020c22c8816858f1164004829905a2108c12ec29d0b16114c041841104da25e48ef845f0c32244a076c0910106379464a820b03c203b42148423082209b414c85a308a623d4489902104ba0ca41634407880e10242b6883a8a5b18c443b85b30d7a14b42cd810d084611ec138890308c1224e2cd82a105061d02446c12726750b6e31b82db0d362e7a15ac2b512ed22162dd83e29103419c97f9134876b22ac357412d825a0ed243ec8c3004106ce97081b323a50aae24882ab03a619a23dac84506c2002a062c969018a0a3a113c2f5024e1ed4113486988b610c242cc9c111fd215e4c4827087471a6c1d1484f8d7a479a3bbc2db0eed)) (q (ReplayFast.packedGroup 6 0x1a841b34381898a3eaa1b3c367098a54547d04367898a3e84284859126de132425a83bd0c7a14d208cc2eb08220b3441782c300a614dc52288e5043a41543508009209600342c8836712f220f41c084c926de1eec3db877d0e321f0c1c5845516fa14245ff8f5b0232008c7e19025241e112c674901706ca113a1c5d04d0b72119445a84370c6e13e4a75902486cf412c2c8800d0a6e4154208821d045618b4318845d0a2e0d9c26a838189724e54812904d06e318dc45a4367860e21242e6894885d70b3441782c300a614dc52288e5043a0bac82a86a10b66412c9da800d07760f342c884f3099213549b783070f761ee4285877d29d612ec7e19025023233a431b83650e9222d42dd904d0c9e405a175c2cd105e198416180530a6e2914472821d098a3eac35085b31f420bac9da83bb1f4a164409992131f321e9c31b86fb116a4dbc32e8fa285d718b431882e58bd214bc26a883a859b107482942c388123b8a018c29d0b66034401841ef801a419c821901903dd08468218fa520ce406c34d85bb098a0f8a018c2cd01060b0c01880ed082203f40068a4507c21ec438c82e51eba3e94108800285cb0034161841107be4bfa161c2c305a203b404182cd148a129400682931bca104407e83e111024bfc3d887ad0f563d7438c8819236625d46dc901b20ba388c82182bf0f4a2fa436a42c381060a4c14c8c951bca0b9497282c285cb0f4c8cf42cd87b600aa161c3631de9050e0a1800484ef214c0f0427581220474133c2770815097e4d488391d79091e3c782fe846f12a425d414faa420242091c14f29aa048ca89421b8b1a16c2015c02b001a091c2cd8009230a08dc2c6853704be0bd422d8b15084221dc10d83610636311413385690c620c1c338880b052a09c400d931a84cf04a491c8641060d097e29b93910122035c31f4247805600348c2936b211908de9b591851e824614256936b012900ae006936b005508460d39042805700ac0068211052a4e2c84642118b1a20220b2d0df15ce42ca0aaced11f4a09247d9402b801a00ac0aa821102ca10a4846416582ca08dc1e283c3162e16342d192610c5a02b211bc87502c908461088013292108460b2858d0b6256042d9826905361ac42cb8379060d06962c6926682cb002477a8dc10b1a14dc00d801d07be0c040b29267246a16342cd8429298a06945a4911f1b2e0dc20d2c2c304ce0b320baccc721cd059646b910282ab32fc006408786260f0c1e2823680574dac006c02b226a413c00690c504d644347c48d670e9e46cc04381478c3a46e2043c0870b6610bc89940879e6200ac89a800d218a413c88692110e9a1dd41268b6f21de0a0c6e09235162e006c181831321b205541b2826926360c1c4bc402b801a09b4862400d801a44d405985b3001a18bc89a400d80563cc42eb800d01ae021a015d04f028e413c019800d0b76160c886802b05a20bd48d590d9104e1d32015c00d00563e2488680d70092413c01985bb10020bb43a6882722de4362015d04f00660d9c9b9917d0e9a2004886400da09e0034798802b028f0934877402b9fce0cb41b385bb209e160c1788dc70e9a1d443a7917d0f2246cc12d910d0d36562c0b2839f0bfa0694108400da09e3f9c01e83670b76160c015832d221a0bac8d5874d0ea61d443a7917d0e521e448d9825f04b6003413992e9105e34dc84e869b2b164f140a38275073e07dc108402ba09e3f9c01e83670b76160c87782e523561d348be937304be3e2404980090086413c7f3803d21de0b948d5874d0eea05d4590913121b204cc015805f048e42721b3c36506ce0e041c5817522620c048d84175a09e3f9c0ba90ee87170e2c7c48049070243bc827824d048e3cc4355909c87030d9c1c58f89277a0d9c1b2904f1fce371c1c7874d0eea0e045b7882f22650e3e8278dc70ea220649bb9131234e44321b3d0d906ce44321c5c2550cb505d641f9133105e05d21c0c3030626170486c42a7898a0a9a1b9c98f11b2122c4704347883e101a043c0450222021a193c33723550c4629b830f850e09c2177c30f05de0bb4762430f800a0bc477042e985d210b2182c2630d3d0bce00d8013010d06e621885b282270a744b284a7001218b423080bd00ba016c0dc826b05361a442e882170c22067408941fb8bfa037c24881fa852f2ca403c8a9084ef52f409e81411689092e3169498847724f488942238b06242a10dc357052e48d2107c0e10bf647bc235403f807e3e7a0f1c2fd06aa29ba0c0c009097905d679881751fcd05660ff80ba82730194789412d8b3616c4033c12d00ce078c09c412d80ce162c2c6812d02b20354294952082b309c41d884608273019c2cd810d0b1604b429485e117ee0bfc09c851f0a46085c0f08125061e09c406487de80cf083c2b2812d0b1606046cb80670b3604342948159059a171c00e92e50a4611da0acc12d0aca12cc2c581811b2e019c2c68b49052a0a4c2d9841102b2457c5f7933f0a46086a107c58b0aca04b40c08d9706c6019e2cd8529052217c497292350da2007403383c31861078e14881cd86ae48d209cc5e10271056619388f5044504e62cd810d052618cc972412d8b1615942cd830b1a0a04b40c085b3027209ac0ac84232462078c6cb84c3288e544a0acc30b0b1634142cd8565025a0604344813904d6) (q (ReplayFast.packedGroup 6 0x21c45f4903682eb05d4041829304e2158c1348013192a37943b6952082eb0a742d6411b8106379415f85730ada0a4c14c8c95023614dc1388269003647ac435411b8ada0a7408d827101da542208dc0830526379415f8573192a1db413480132a410156018829d06e5014e823805314863d62029c0b502ea1134824857f230a00142c6842926d63b8401780b52082014c1e780990b7241142d881a50e2a163c8029009043a3912029d049208216e47ac80531b62118c1a388732085014e0298f592082026401787c10f861bfc0cb811b204612e426484d3207e10a4a4880110c7e401438184172085014e0298055200a0f5481f4197a0820f3c380821d0442156c802902307aa12e481f84c9082a0fe20bac26d077105965ff846082ab32cc52b8487199d051e29280c105360a74923830111e90306417800a80b33fec5d44027804e05942f6802b105e251c33b80590e961d3c8d9819722a101660138041905e4192013c02b07b617b48ff861d0c5a18c401384a502aa0a9c833904323721a6c40a83dd0f5e1b542418174804f010401380c101210106135829500560f6c2f6804100b23fe4178806880b300ac1ef826b00820f6c02c8005125e01a43b9886c80b3051c015404187be00aca9780270bda0a7430e906720863ba4108869b01465552013c29b00560f6c2f691ff01820a7430e82d1069a42b477a892f035a09ac0138ee920361a6c01a85bb0bb22034413902705ea084411180a300fa2be2013c1ad04d60d3449785ed215a0b44015861d0082009c2dd8058835b0d344978ef50bda42b416886310c5a00ac056827102aa0a9c14388650d3606b4040434d852a4b94060859b047e0444a8f42e7852a253493341478e961d3c8d98146854f00ac2f680ad02aa419c82182a71f4903060cf802b07b617b430e80d7094a055483390430d3646e499480c0844713147d241ad8daa120c83241978c3a0ffc2ee8455035905d6006889f1dd103060cb85ed04e20a540568e0d0182024c111836502ea410c1a682e6844717b430e864f04d241748a385b704450b9e05685ed0c3a1d444098d672372419a0cbc5ed04e2065c33b4175805605560ba82e702ca0a54a1e89a309460552178c66b094642b2173c17508224ed42c483db015a00e40b285ed0c3a0b9c1ae91ab097e1d3c8d982f1237219ac31d845f229d0bc688f886d26da4472173c3db02ea0b9c1768165125d0b9e208958102ca0a542f6845909464b9489f801b0a8213da0bac1750b1202b401c8165052a17b430e83e125fe25843d582df23660b9c91a831321a50b9e85691bb032e009a0bac16505ce25840ba42e7852a0f6c0b281df0946104487b93b5287209341b84165853a36fc0b2838126d64bfc0064165a6d600342f691ff094a0f843d591b305ce0e0430e82f105be065c0b2838b008a4efa1c5c5ed0c3a3fe48dd8fbe832f0f7c143819685cf0e049b5800d05ce258487342e787024dac00682e725fd0e069b5800d0bda1874056906713521eac8d991b920850dc6252800d0bda18747a18ee917e60d74a1e85b9097e3b4479d8be91e7d0dae47385c4815b02b42f68f930c3a00ac1ed84a51eba3e044ca91bc86cf46f402c87510aba2402056c5b3082202b21acc045090102b67ae802b12c23e0204ec09d015a07820e2c3ad03890c6e01685b2860b298452c83bf140d0bae769810309b10b261648b788587114c57e424189e2002a0dcc7cb16e103964ce80e4826327d45238a670366297a031d33f00c5046601180130609026e2dd8698811f131425f8ff480d71af426a85e880bf017c01e8fb700d6023c91a82950371023e18d8c45182e0c1c0dc406ba2be01aca8f83c506c501ae2d2810d048201ac43c915f1ff607a42c9951f075d02364848f3480bf00f44178083169e3edc2cd92e906b22d8404787c700be21e4046408f80be166c43c92a325d213a460b86310e5d023641e933f1a6e1fac28c89b0807b04640478249011a3cd429b8a45007a3faa02cc69b044500f629b88911ff6087401e82c3097204c486d836b224e046c31b805901361d343ba86f90fda2c8404985b70b7616e41b290c7225e388c28493588587020c29b88911ff60b0c89384271bae505c5248f8d08c610e4175912e8587164402c84c90106026c3a686fb1b7e0fda04dc537112246f4956408d8a6e2914124821d045620bc3b0827f066e3cdc3508f2d001a164402c808d0b6620f4208809b09920b0a04dc4b9272a3c241b88f2e811b09243508f2d0b220f340068f37043a18b4318845d013612e425a93951e1213e479786370b721194046409b849218b4318845d0d423cb402c8591043a08ac26484d5060e142ca758f090c6e026c1b28367243a18a434a85b10b96104445a8f2e86cf028c161c7031e3e1eec3aa91bc81370f3404d8b210b7616e43bd8a5b1e5e1ee476084630fc5023e08c824904560b0c208808f13722422175d3b516f9023e417827f0d42023a161c2c3023214dc020824904560d9c1c0882f0b6609fc41e842305d50d9e316863106ce0e064d792fe86cf14dc0208249045620bc13f845d0d420bae2628ed71d9a484c2c8805912421e9c23286fb0e1a3b3a161c119049234dc119c82f0465046611588e5059a20bc16182eb082204641b384c502a90d9e41786610a6e0e0490987a70df6) (ReplayFast.packedGroup 6 0xa5a0f1c03103c5171601889188b8300c43a345b1806222aa004c0091171029601880a48b5f00c445645a580621b222cec00910b10ce6018833888a700c4229459980621d022c9c03119b5164600486468b1f002433c458b80121b3a221c031088516260189476846b00c411a45838012189a228c03108a1090e018824286d300c41b4433b80120cea050c03101411606004884c8adf00c42b7430d80620c32192c031064908f6018823c870b00c41c2457980122642239c00908e50e1e01883868adb002445d41bf806206fa2b4c031182514f6018853c8acb00c45ac4563801223fa2b0c009138d082601882088ab700245834553806221822a6c031114914d601888a28a5b00c44ad451d80621e3228bc0310e71144e018867a8a1b00c4483450b80621a3a27ec0090b3913ee01888fc885b00c421642a580620a9227cc0090cd90bf601882fc89cf00c436944e18012182226cc03116251326004862a898b00c4431404b8012012a261c00909f912f60048792897700c42d744b38062253a256c03113e112a601889bc881f002420744a7806226ca252c031136112860188964892700c430a44818062260a23ec00912d111de00488e888d7002444a4465806221720d4c0090351117e0048610832b00240ca418d8012063222ec03129cd0cce0188332889f00c498f444b806229ba223c03124b510e6018924e886f002427d40fb806203ea150c0310541085e0188216883f00c44ee441d8062279220bc031144510560188a1a881b00c4517440b80622872204c0311431101e0188a2487ff00c451443f9806227421fbc03113a90fc600484a087df00c450743e3806227aa1f0c03114090f7e0188a0287bb00c450b43d5806228421e9c03114e10f3e0188a6a879b00c450443cb806229b21e3c03113b50efe01889e8877b00c454743bb8062291a1d8c03114cd0eae01889d8874f00c452f439b80622a0a1c8c03114b90e3e01889f8871700c453e4381806228d21b9c03114f50dc60188a74869b00c45254347806229021a2c03114e50c3e0188a8085e300c454642df8062294a163c03114550ad60188a36854f00c453b429d8062283214cc031139d0a4e0188a14851f00c44f1428d8062277a141c03113a509d601889e684db00c451e425f80622a5a12bc0311461091601889f2844b00c44e64223806227ba10ec03113e908660188a3a842700c45494211806228e2105c0311425075601889d6832f00c452640ef80622942076c03114a903960188a0081a300c454240cf8062295a062c031144d027e01889e0812700c454440838062293a02ac86700630344018829901260d8a01bc049029d00c60188299006e10441148299006e10440188054806f034401b8223032d00de0418293042208640cb80ed00620a74112825511ea0394077821d154a4a14048809f019e0fa41f3811d29fe0ad443e87990ae617f48fa827b045608b406280372a4903960cb821111ea03b401881d501ca084c04f41d585260a744c594f72716002a072c083041607541a2888d01c9088e07682708443002415a421d810628b210cc219042223d210cc5290422027c294803104274bbc13a421181a2024a0cbc8e1006208a20bac58104bd055e2518a688063034414980310426020c6f285a280634864018825711ea211418080930722524a018c08318920a742d980ed1df2055c9c58a450846104448680310d36020c4b08edf200640c44fe83c90f4e16ec2dc86fb202640cc96b84631195055e0418b5a819b3b840ba8f1f02ae50f400280cd1e0e0b7c1ae92ff097e21b40cb8f28819b05d478f8537019a3c3ca1e830f000906b63228be882af05d478f943d000a01240e081ad06ba0b4416f8156835b12fca6a8f26832f0194793417582ea14dc795417588b63afc7928583007205d40028dc71ad230820bad1851e5102761418b1705420d5c1e183c5051a549c04e4157a2de3c1a0a1c6750431046e03c811a825b0a6c29185ed10f6116c09681431372077a0a1c5ed10f614a4096845b1b2e002406a80c9028613dc1b0805f29f623fa0a1c0a311c2201a08dc447284502de05b8a6681730a544b340b7816e146408d40b7840a0edc47083c10f421ffc67d8cef016e151467a40b78a4a2ddc0c380270a7e08141db88e107821e648fa87a10e460e9c14a8bbb01be055c4be897b0bda1874580815902b6057405a80b9016e1be43e78493190a39ca08dccfb048a2c02075c091028502662268f1480030eac00040938126026414e92608133024c04c808305260a6464a8de50eda15848f5811110e9024e04c809301d503f613480231b66326a075c53701060a6464a8de506c21f6c14982711c460a742d6858d29ed024e2b580990a6e09c414980eb1c4609a404985990a6e020c018829d05a211849c585b3082253e407e905b20c2403c3f98f6081fb020c07e885115a503ae0418c950ad6158414c80090a250266163811b013215842b58009010632542cd828f139616542cc87d301d60be41808299053a09c446a826506ea1794026854129ee112c28f86f68133046c00486130236020c1498c951bca1db40048175265e128404c823f23d604446ff40998afa046c14c8083192a0a7407e82d10f7e3be427f95250b1a16cc486830108224bfc6798bfd0f5a026434d88192066))))) (q (q (q (ReplayFast.packedGroup 6 0x404c816869b11090c8e30e832306ce4382191d3310832009a16dd0f5207622fc998418d896614c446c417591b21234259401f8452007c1204165959e01e42064139999a3454076411d823a002c27784fe823b02647ab8f7d1ef205d43d8875524223dda04ccf1700cb0194788845b023a0194788804d01320b448bf818c81333b7c75e80651e2214dc78e83f30131047608e80651e2204e404c8ebd0a6e3c7435380cc8273019422d8f1080cb019429b8f1c80cb019476f8b5717c61ec43aa91bd0199019645883db0ba604e475e8065245605943d68f0510320b6c066413986661b0c76f82d106ba01961ed83231e2e002c1998ebd00ca3c54202813880cb3c5c1ed83331dbe2d2c0058065035a3c4c0c6833086670f6c19943239dbe3c441998f1706462d2c361800b05a2019461292fe86473b7c191835c86673b7c3b78f1086470bb4066431f87f62e441ab811393361d92080c731039101465608051063e30342058b050d5d014618f8c0d08160ccc2488c0b00a2149c1914051980a2cec601831f0666044c6008c0d081612446058047180e1464604849f0d5e061c0fc866515824f840b0851b09621f9c359873700a204040bc433391ea1abc1998ac11816102c18f830918190cce60186af06662b0418f8c0d0816011c6bf8c06867338fca2b86b508690cce357831f181a102c6008ac1065f1b7c1978823106e3242197c7250e6e141a18fc31f0a460c8e608947918090c7e605831f1802009c20584870922300c0038c0c863f131401342d5972e08f406642c58e7e0f52069c0d306f50afe0e88842835f001c0d742b3804e0a82035c6cb00d505161cc8144844f14dc942412b83b604aa0fbc537112d05ee0fb817a844315cc2c5418d85aa198a09dc34f113504be5f6833309220ed2089c40b091e3032075c449227d030e25c923d05fd02561a68491196d018e8af8062811f014c81e408987d22dfa02cc2bf265e0fc2025d51f246900b6047800c803f169c00f8429085e077c3bc84230b52169c53486750711007e14a87bd003e481c3da401f852a1ef40038027003e0a6c19c401f803e0a5456e809503bd007e31884270b5218b419d88a1000e4dac0a385a70bda044c30384550b31001e003860d003e016414d836306c203ac01682ff05721602016c059005a030c14d83612a7215ec075812f015e10c42d485a70bda14ac197845f25a61ecc0f58089009612e4676412f8aa2077422a8b9281d7016414d836306c2001c0758aab114103ae2f6857301d500b62f6805905360d8438a845b241200b40f58c6501d5016602c8715089a356a02cc60d003e030c2d4812f084e356c31884a1000e04ec14d80588277032c19d8b7c80b317a402c800a825f202c0ef40c38bda07d406140078c62001a079c5ed0275001e00385ed0c1a007c2d4880b053604ec49188d10e2a01340974007852a16a42d38007031a1c5422d92091ab615842b780f30b9e0b120c6c0070bda0a6c30685a90b4e089c14a813b06c2007c491880b086206340f584710ab609ac110418d86c617b45c982b301ae063449c827085672e4c1b08db3081e158a003c5ed05360d8c168860d0b52169c113829502760d84393801f124621ec2088015009201340a585e9000d08862f6847108c104be904856103d6049c19187b4800f0c0c013861d000e4a12075c5a91142163c220871508c1012e306801f25ca18340fa959b025a16a400f829b04d6035406b836f08ee012c075886b114103ae22080ea809716a42d3860d056604bc09988a10b1e088402581dd098630620fac5a90b4e04ec0fa86db063e13c426a82ff29d60e2622f8306863f1b6c0fa813b09da298a0fac6db052a108c2148389027618b42c3831f105e033417f887b1da6111427681f506c20adc29283a483eb0d5c1e181f4888b4244045431f8c5a0c7a1c4c6f10de647a218fc31f011507d645082ff0b52169c46985ab03ea11142f58589022d0c7e09d831f0c62161c45085b705fe04b421482d108461044417802706ae4244a8f8317056e07a442485cd007e18742928517256a2fcc234431f8c5a022c09d842321221bc417f8587062e22840f485cd0add04ee013861d230a20bc11f84110b52108c14d831f06c60d8416882f50606125c318862d09064244003c53f04de291409d80070206267c24d87cf0fae1f443ba8755101e28848d591b920a9001e522800725fe46ac7ba8a871f15001e7ad8f591ec63d547af869b0c6e12fc003413b84de29140668f0b071212ac771813b1dd512ae97f91ab0956245224bc36305ea0d8406b8049022236cc14a92e504d611542ce431f8c6208fc2d385a9105e46140ef831f092e174421184830bad0c7e18f82e08baf364c3bc45d18a4a13c224bc23f105e46140ef85a70222125a1c4c69b1dde258479b423f853608fc1b182f506c213cc2ba81710b3604340d0823f06c60bd42ba811112610cde580807907610c7e496860f16e60c7ca2d939123d508fe417918503be13cc27b8191047e01240e0814e847f166cac082950b3208fc8f59475298103ae2ad8360807f198419b803e813b0e2407540318062027205bc031016d05560188154826300c409842f780620bda161c03105850c1601883048b9700c445441b9806206e2212c03108490ba601882e885af00c416b42978062) (ReplayFast.packedGroup 6 0xbc7b0401b8012007c2f681f5000e169c2d483630aa2076402c80110c9e15ba003c0090b4e16a400f83630c0617b40fa83610022009c00381e5021a016443589c90012169c2d48603000600442f684610a5610842618c450185001e00f80090b4e16a41b18603004e000c10b8007002217b40f0801b05ea1d1404684608037007c00485a70b520d8c30180af06c2000c044946d0072006c00e819d08be0c1c18b82fe8073000c0ca852a804f000c00483610b4e16a418e830708be14aa00fc0390116007c2f68009002211842d48003004e001c2088147007603cc2d281030239022e2f68009002200e423085a9004e001c47a818d028e03ca01cc009007210a42108523089a002c47a80030b4e16a42a881d900b2251400388350ab100e60048429004e001c07540038012009c003852500060a6c0c6801e80070024292808b0852108414d8361188a0d8c294936b065a067c01380070822187401c808f0206000c38887d10936027424092ef0ca204e204ec5250012009c00385cb02aa097c1c58643077d023e29285ed00120044013800713020a5c9778154811700242f6801108c2001c2908ec104e101960818d728013022c00480650451022e14d88e100ca05d401340098012022a009c08f0d364152004c2950bda0044009846100120194138899d0c9e02c415b819b06160afca36852b029611640d44013a922004c0048357009a1ac2009c009002217b415b8271052a5244009958104d100e618182d1002217b430e812d1d863bb47a2809d0072244415b864f1e05027600885ed0c3a04b47618eed1e8a3c348e1803917e624443a6855d1e061dd415783650c9d023600885ed052a262c138400980121dcc0048715053626e41bb4009816e086c2cb860b00120a6c05182dd0a520272004c0270c6202dc10d860b0b1a06949da9581011a01940048593061a194c0dc4009802217b425e847b087e07ac0048270816f023403280b71372085489f40b780ca0a6c470836304510236013835b00ca4ed40cc829b064a26e42e0809880cb0a6c05b81db016e02344dc86f100ca14643068ba9047a185c04c80b906c102de04689b900ca02dc0658ba9047a06bc04c844d06c63cd422b8eec816f08fc04689b90a462ea411e80e3013102364dc80652b02009c00880ff011a02dc11f84f3037e0baa05bc08d13721bc40328525231a032c0ee81af2412113405b935e811b03fc4dc86f100ca4ed428c860d004e148c00885ed0c3a185c92594eb0a5e076c00a918d29220774448808d24123ae43e382cd0206137c2e08911120a091c7b940ff93721bc403293b52b0214643068463004e1494291853f002217b430e84990fae1d5407f81cb249653ac297801502d6524423084330262076c264863b011a15f423f94cb07ca3f0c8d541db8de2019428c860d0a5e0054a4894eb13721a8418d857503bd072e07f8065096626e4ac08523019608fc0df80e3164506fe30684ef0e2a09640e540cb81961c540df40ff896626e403293b50a32149429181af09e612d410e844d0f9202de0888ffa81270e6c0768093093e0da2032c29b00ca02dc4dc80270de21ed407f86c50b2e19d421d821b27e503fe378918d03b614643da80b713724ed4ac080270a460c1c07f869527e6069427a406589e6079c03289b50411079eac080110bda165c33a82590436079cabc4065847e13cc05b89b9004e0c1c10480ff02e2135c1b0806506fa08f212cc67509c20d8429942098c5a560437880110bda0c1c07f84eb0a2a118428c86ed292103fe00885ed0e2a03fc6ef40b78a4a148c14d80b711c2082457f8ca316ea529c67242099372194411e8208816f33ec65286e3016d08761dd821d07620e9c4718390841320cc06641bfa33a139440d412d802217b430e8f451d863cf477685b926fd045e3b580cc81e70a540ef859b246a100418382e7064203cc17d410581ba042a04dc2d9002300444dc80070022026c0a3842f004e0a6c075c18d0015026e4a380108097161c08b403f862e1e3a008c29b01ae00fc008845b000e17b40fa836100960124a6a81110b3d012e00885a9007e0d8c1b082ff05760b8445082b9056e0c5c43a85ed03ea035c22d85a70822009c096861d0c620c1c22f85cd0a5e3fec1d280cd01364ad2008c03f002203cc096804b0536038eac093b506c60d8417f82b7062e0c1c28c8694809713dc008c04b00220a54251810480230a5414d803f065a012c115845901c6009c05a8011037e14d406b86dd041216bc17b87ef0f42168c1cc873d03060c149e98afa8023012c01f8b17060e09ac318859b094613a491a831325ca0074008812d231a4a24a48846f03b20dfc12c40e3804e04b405a81b919ba0ec45dd920701c20cdc65280e31181012e14d804a8137026c124808f118e405204dd0730136424a025c03f06c60d8402594d9056e0bfc024826b08ee1f72025c04b004e04b406b85652131012e01f812d0de24634944845b03b2076cac0836106c61f6c316804b18820bfca77845501d6096612c82d480970c5c1838519110d00fe01f829b052a116c0ef877305b62384025913e85b72534025c0f3009623d201fc03f1486002a01fc29504d6077c3b982db0c5a18c4972803f003a2c8c172800a85b703cc005403f807e02642f6861d05c60b6c191941f205e)) (q (ReplayFast.packedGroup 6 0x2bd433e8079039316d42928b6a8213069c32880ec81c314dc29281a70822042428c8cc901da32c45b5867d03f21224070802b0f9a0f6c2198461197602d432c846d25fe0fb40208430821304240d38651194d04260d386d9021219441a641098a6e149424480e10056254c10783db104210cc2308723016a0e1c08441a78a4633542918af7034e011c0e44137807604dc09c405f80be030a0e4c03b019e2c1465941ab9afe32d20d3caf7019e35fc66241a387f60aca0b5c841004d059e1e282ca82cb2e34551838f00f635fc5c24147893a11e20a2c2fb1331034609e94a702ce0584068410585f24084000410185b6023424680ea81eb485c0ce404b81860f141e1801700960002062c2ff0001030e17180c18602000204fc0c1013e0efc291828f04ea03040d181d4813f09d40ea80c50186027c1128105028a4b82060c41f028e030c04f80c5044a0764291828f0a5a09d432b8e0700021fec3fe8831103a04041418357005203d41fb8115075645841e380c10519051e1df81058ca209d2061c51f018503d60ec82910c9a0a62062c52901870efc13a8651083d03061fd8a6880a303d42c085bc802314a40484001802203042918001063601ea008c0c5002251e401580c10a46030c0289207012205941194011958e04143578011182a01ec1aa832e820b004406080c300a21abc0308c291afe01ea061c6af0182148c08280c3026f194403d4105802224942bb80011955031629280c080230044060c0c1020a0144062800111ea2b42098c1370e250416148810507be2ab406080c506121aba082c0c500021abc06094550ffa20743fa407380e60412080c667067e2312062c6af02d603040a380c503ae0afc70381010ff50316357807b0a52194406140c195920d241ff8131000203040288ac90dce01e410040c182620ffc0008ac905222e9406f92ab0e4620843fa86ae80cb0c1404c400381820262000c6af0002000c008c52303921032001c0010dbe105c00880c50356114412f83e707b6105c1ff82170a6e14a41348e07030e07f43fb87f90fd21cec001806508660ff470387fb0fc208140d38467098e1afc24f847507f6101a102c18724da0fe20e4d479082d06ae0d58001082e14a422841ab8002105c1ff8011018a14dc36f82691c0e061c0fe87f70ff21fa439d80030866118405a806588ca06aa001c18707fe085c12f91550a02101c24e83fb1b260b9400194a30811004600084170a3e1142000c49100ca0004616851f002100060328491185a00042948011a8f2311a000c06509220044564821704be559c5d280df07f630f413481f9030e099c00095390cea05c453489bf065a0cac1158079039254ec1284001868200045f540118922019461b8011185a190c172401180a212440328c37187a14dc36f8c2d093e51e462386ef1a0a00441d485f50bfa187c30b8ba505ae454a032c3230a4a1464190852300ca08143288ace840b190c5a18c3b055230d2032c525040a0edc28c83210a461b7c6198231158e30a45a08c2b00ca1fc2191c32106462bb46bf8c2886470c8c29194791afe30ea191c52328f22b3a190c52309120c74aaf8c2700c201442928b3f183e52cc562431d808e076a18dd47901850c3e0f5810d06510c360b5865701d50c2e1f5921904e203f607e829106c10c1e07581d9032a190c0ba4305885e002a17ec10f050607ec55742fb86aa2b5a17bc08b067a0692178c275067a0862159d33f05650ba62849395096e15cc9e542e78e3a067216cc52905b2084a0c6c07903190a5e14b81f485cb2b241fc8491028d0b8607a802685bf0e2c03d8cbd1c82340a16ec273004d080610083c10f3a1cc4345956c85b7123c24583bc825f4cfc0134003800604ba018c00300610b0e00182c285b3000c21242d780060ba216ac00305ad078e00181e280f7000c03d42cd8006114a163c0030a7508d60018234857f000c45b42bb8006160a121c00304850abe00183848543000c2b4429b8006186a042c00301090a5e0018552852b000c2854269800613ea12fc0030859096600182fc847f000c273423d80061b1a10ec0030951086e00184a6842f000c2524215800620f2109c0030925084600189928417000c4bc42098006522a0fac0030895079e001926083bf000c2d641db800616ca0ecc0030839075e0018b468397000c57141bf8006325a0dcc003157106be0018b088353000c1e541a580062caa0cec00318dd066e0018b24832b000c187418d80060bc20bac00305bd05ae00182c682ab000c5b4414780062b2a09cc00319a104c60018c42825b000c665411d80062c6a087c00315b103fe0018aa681e7000c5ee40eb8006084a071c0030421032e001820a8187000c62540b9800634fa05bc00317b102c60018b1e8147000c457409d80062eba04dc0031a8d023e00188b2811b000c6a6408b800631ca02cc00315e5014e0018b9a807f000c596403b8006334a01cc00317bd00be0018d52804f000c150401f81be07fc0eb401b8006043a008c00317f610542488bf88013000c4c74007882604a42c84003853600242d385a9003e0d8c2f681f5000e15440ec805906c20a5428c86f10c060b44057800300221874316801b08c2026c01f82ff1b66044413492e50b6e04b4013802f00a62fcc95a402f8006145a013c0110066) (ReplayFast.packedGroup 6 0x77c10a83610232042417f812b057202242b84093804e021429b80ce812302140ed84290a6e024413884210b1a02841e183c506ae092c0ef8597012602a40f681728127028404281db085214dc04884210b1a0854049820b05ea013415d844303a2341470f80a50a56076c29b80850122082c2218d05012615b407b8296814b15e414b40a1810a14dc0488271041600c417a804d0b1a009c131836108d6158a049c091010a076c214853704e200c417a804d0b1a481c013826303be11dc2b34091810a14dc13882870002076c21484ae810b076c210842926d621a2040c07b1a564cac1c5403585ee0d5419f810e802b0084694875f18cd004e0ed835900224614059809105ea004c0a581c10a4a118427880db0bfe0a441388e2318d6262c2b68181045d004e0ed8015005a009c1db8091042a13b491e8359230a0444972853f1b66082c00882f5084602cc20882d1006a09bc185854106ca118c0428013001a02b444092ff0daa410c432869b0101004e52282d100264bfc41c87b10f521e543e88495020623bc7b180578d360e7a009ca4505a2024c8258013200e40f496b8057073d024e8d587530faa12540818f751f1615547bf408584de29140668f0b010a3b8c78485551e65021697f8ebb1dde3bac34d84bf010100d6008801503b600b401383eb01220854276923d06b2461408892e50a4614fc05282f5065a108c059841105a209ac22a81f109c602842318035010a033404992ff0241024e7968ef31dfe16fc7974085948a02144a4803323561d3437d9505218609248499075104e4202042ca4525fe20e423487a90fa2125404281f313421c3a042c4bf122e407481480f920d5005604881111b660294105821500220bd40ed84230166461427880930bfe03440428015024a048c3628d9708e60382042d18503b602cc048821500220bd421184f1012617fc1e280d1188204446d980a5276602142cb859506ea106c287408581661184278820b0846077c07080e509ba03b4148808481db11ec2f7822681cb13ac0f086cb0a2226ea070c1e503d613ac36283830885034609494ef0631024e08880a5042a178443c859b09d604340948236806b003497f8ee9006a07ba048c1db0126024406880db084646142788037022255e4a8c8d93028607da06dc59b021a06f40db81a109e205c41d040d183b6024c0488027016604149db884081230244082821509820972048c1db0166461400880910092052c1388261004e341411380d081230044082812703b6108c05983590122099413088df004e3414068816f09e103461ac82971de902462b7882b057a07044db40118322004404880d10342136c27840d189ee02440e081530a6e0044a6885c5019f0a1413840118122004414f801106be149406b802702a60f140ed80b304e24e4427881711b26033c6208221043e492c349931a819f004406b83108023076c0088093805a08d2008c09100020044013820d204208549888199031e168c2604011800200440498291007619dc000933f0686087481083970ece287c10940938852076a03fc2d314d101f603e807f013d016620881da805b108c99f8429016601642768523052200ec163802d00f62ea42a694ff05be1e743d088310f2e118428c8525086605944af81b32aea3462016c29108464cfc10584290166016401d84ed085e148c23085410a3214941748db3005a0bac04f84b3060e024c068865101c9016606b8291070e13b4217852301aa0324135803b058e033c09a80912926053c0c9832d07821e74418805901c2033406d8447048655d409d834481c300ec256813b07b1036e14880d5019209ac0678059041608540a783610122524c0c994fb026a00ec28c8291070e148c163832d07821e8439e80b509da1a542a581b10e5e0b242b1865f285a024c6368052819f10bc061887506c60d8423b82ff057203c446f842300d9031e06b816a812b00ec1a18001108a02540a4814b019e06d406381bb0b0210dc17081e0819f00ec1a18001012a2114013814b029203c40d0843704c615ba04ac32d0185020ea46802a80b3108c097404782d205b42c0895c8077011c04a8af1008e025466680ef00b200ec0ed8d7f0106068c660409580b200ec37280950406515c3fd87fd1062207406783551921033e01d8059012a080ca2b87fd0e421fec398896d12e203b465d807300f24aac08381d301b60aac0708178812b016401d8af5013e226444e8aed0a8e1ff471f881d0bee17e432586510caa2044311408381de2bc45828cac80cf019c0f34059808e04e4096803b02ea081c108811b00b100ee041803b02aa011c09c8209025a05d404a805900f230fc03d40958106002201dc083027201ec29486510075020e09b8131092203b4023829503b614d404f80950ca2033c28f808324a6151435686650cce1fdc294819704ae1fa412283fb1b2612746074137826212442594131808e03bc666829503b62bc46bf8cc12ace009a084ccd7004d038609f8130808f076c0238523026d011e08481a70ca203b40d381090ca22bd402381a70a3204243288079199204240d386510cfa0722023c1a701c2011c0848651198504261a68cbb15da038402381aa81c303841a68ca719762c1457640e181c213b40d3810903aa32a46618b0515dd075632885191992))) (q (q (ReplayFast.packedGroup 6 0xd5c000804b095e0c444d7404b811a0a92017c3b90096006400185fd0dca095413d80930ee10086001809f09224c9400c4003807e069401f80eb0032037c0138003007e0eb402580b902c2076c026832d069200d401481bf0042014c294802f0a42026c62981891095008606f83ad009614fc0c280710e36071c0ac80b500410136001803f0172058400c80df00f214dc025817f0e5a1ccc39891f50e421fec0ac80b504e24a4c12a86a904f9000e001804d007e006402580eb038e1c843fe85428007013401f80190a7e07d408080eb05aa01e40019539006a022c0af88168007013401f853f02020b540fa8019000601540134003885e03ac03c80350116018c001822d02be0d7c00382d10e1e4bfc77940558a7e040416a807b01d601e40fa83fb063e364c0008349093a050432c89a702fa00bc352872d0a3e14a43f4809b181e014a026c1a5007f006402586e100aa00242a487fb0fee200c41891f50f46076c03b8785007600fc03d8657000201340d7831f006a02fc087404d9cc223dc1158b91021d00fe04f804b0dc215243fe872101be042c03a8de700e6028c04784110fee47d43fd88310fca04743328ad51cc2211c13c86010c0a025c0268635007e1614015404d8cca133426783f502c61bf201fc7490bc61c1c0b184d08013001c01f80770a7e0b3412c805500320024026807f0cae01ea03fc00106ae009a026c10f06be018c11682d1201e4bfc8504009807e01dc04f853f04b20b0c02a807b0016002401a804d2a7200a408e81cb22c201fc058852101fd00fe03b853f059a096416180550dc20064003803f00f613c432b8083006a043c91a875f045a4bfc845403f80ee0154013832d00f6195c000865106ae00fc08785290cce147203bc355004e021403b86b524a502161aa80550032012c2a292530fee199c33291f501c606540428357172208ac73081db010606a2042c30d00f501de00c85370096037c2a287f70ffa47d4390835302b1015600c85fd009642ac2488077004e0154000808508b9024e3ff9292810b14dc6824077804e024c04e80558922027c1aa84850a7e01541ab822904820214041851f042619441e9405580321b041aa84910bfa1b8402a83810ca209b429482231c0e04f4a428c3f0fee05ec0e9815b02ba01dc8fa8aea813b000404986530002124432b8001003214fc15080810a52147c10d93dd06e1024e02580a7003102161ab8084811b035c0098556811309541309217003102160ab8b9080fb0a4400c403986ae0002010c0390822008404c81031eee001c7bc89611ead008601c829100320134010802901be078c0fc807d010a17f40448b270872324c04180cd030a34ec1c981610c42071428f836d1a8616d41574089810a00a41aa8ae101062c64044851f165219445ca40898dbe17f458e83a9161d02160468355033501f6010802903c6124403e8355039601fc041d42f07f6044a03fc4910146023c168811d12ae00fc28f80b122c22e5203ec0210052078c0d281bf00f203341c9802f0a3e0c7c04d82af01721a042da40398a6e0c1417981e3004200e4026c00106920d2c0d28491164d00e614882710052110c71194c70ad6460c0ee884f061d008601a8491028900660268039157601e400c8bdb0072148c5f0802700b22ee42928519166a01f4010401980722aec026807f17c214a459a807900720064079407f8a6e013401c80f309222aec03c854722d219a43fb80b5039e2f043f48083086610fc96a8bd680fb2f5c030867d0b6a2f42026c293007300e402682c50a460294042404d807201fc03c888b111e0224248804d010a01f471f8bd50bee17e42ea802b10721e9c324855e80ff00e40268089013e024c010404d8072076c02580890dbe14a4026807f013e0d5408a83cd0a3e0fbc931818724a61fdc35686650fd220b414e850308660fec0a3407f8d2e00e4044849100fa012c8558bd50bee0f24015403983b6027436f8039004e01fc55b835500ca02a40508ab680ff02740658309111612440258411016e118c01c85471c7e19a419c87fb0ffa1ad42fa85f70bf203640e980dd065a02b43f2881d0c4615fc03f8ab5264e2f9c267407f87f601fa065c027013e0d542d0806501520f8205bc09d007202dc02580cb061204541e640cb8196027c30c8ab08197121424883cc816f2adc1ea8b05177d02b617d8355067e0bf204ec1b903b600e405b835500ca009c2d0809d01530d5c0008657004100e629180a500720f7455e8d7f160a2f4c18e8bc2814b194401040a187aa2eb40ff944a81270c2432883dc8123000456d8011018502260658079037102161ee8079157901361f180791531012e1038203013d00661558020801f0134135804b009a14dc1058007010a003c14880950015003e0a5802712664f6c10686bb001e00642304085800e12ec218404d8a6e0704138404b95b6000200bcaf515522cbc3c48ae4800f012c026858d0416092c0f3801703b610a40058007240e009c08c847d1089001e0ed8429002e002c1ed800703c600aa003c58d0096076c210804d089a001a025c0c3002f0f6c01581db085214dc2c68085012202241e183c504e2092c0ef820b0b2e005c8ad8d05238a26bc04940178096005c68291c50127091c000408986c6024c0ed8027012216349b581e70496) (ReplayFast.packedGroup 6 0x2b4050822d0701003e36c81508013000401c821507860024006c0d701190026003800100fa006c196801d018a00e4004826b240e2e54384800d0426003a006c403001e26841578075014200fc04e4009800e000403e801b003a00e490380031712319c11680ac800302bc16e8001000e002406b885700d6082c059816b10aa0d8403480b9086e08bc60e400190aa085416e8009065a001c03b800d06c20c0c6208001003e00b42ff401f807604d491e80a302ca01ec493879d0f421d6439e8063003e00bc01889630559003601d832d0456019c1c3800d2a7a0152004c00700460cd405982dd0012108c063885506c20314041804700a201b42c0802511bd002642a8023000e017c01d82dd016614a419680c706c2000403d854d29fe1e743ac8063001207cc03c838b071a0d1a012c06b04e1008e42a803b065a001c16e8023005a108c0428aa5047a1e743ac805500c600f410980288047001c01d832d00be0e1c1b0809100f653fc3ce875900c6002400fc4d900f202aa00cc2d10049005e16880228003006400b8000803709cc00d8000802b09cc00f400584e6001400a402d805a0062008c2d10021000e1398002804309cc010403f84e600fa015c2d100550106002804081a303f400040518002014400c40cf90820062065c2d1278102fe13982c0817b09cc1d940b98ada000205bcd77000102c613982a0815b001454d40a985a20532053c2730535029643f8000814700141eb40a1800a1c3a04fc27312990276139851281370b44265409984e6176a04bc273047d024e15e8000812351b4000408faa420002046c18b0001022e1398a7e810f0b449884085a67e0062041c2b9000101fe0a4800080ef0bd40004075800a403a039c005205d01c60028eda80d7098c00c406982960002032c0052059018e002825280b7001481b4059800a40ea02bc00520250156002824e80a7001476e404d800a4042025c0052009010e0028eee806f098400c4033800a40ca018c005208900be002902280532b4421c8cab031a066a013c34300750076002801c804b09dc2e34023810e0a241458166803b00f49ff4017856e098401287dc801f00148324009a08e001629b8005020a0cb400780d501ae032413581db08220014003801705a24bfc17f8a45001208ac033801b052200ec1638361070e0c0c11c87ef03e2237c01985170252236a00dc1cd004d0026002800914b6008c07487770085005e00780d7000a002400082ed022e141412483af0be6166c08687d8801f001408281db0822003c16892ff000a00241388031000e31dc01180e9111208543a6875105fe1dd43c8801706c20c0c62082b1247a007200bc0310046010c34d821504160b441db8357009a0e7c0cf836501f9003e0008005001209c410582ed022e141412483af0be6166c4208dc10e2e24cc8cf4005800e0012006c2c70781002e1a78351002d0016005800500360242002c00b000a000414f800905da153a005c00b001a00240ed800f23f210c2007c2d100160bd4006805f00b24cc400780090a6e2914193875110321d348be800504e6010c0118c570aba18d400e937706ca098412d8a5a803b00247998249213d003e004800b0a6e291416882f5064e1d3c8d987511032003402f831300b24cc402187a50045003600582d105ea076c0028423267e00b402c800d052221d2006c53725fe010c3b0800d00461a6c16c821c8017001401483010016076c007821504ba0984017400b800a0024014829106020adc0ed800f0016019c5ad400b8076002400e824d001500a60098300803b03344128098800b00740148537000a049c1438394800b007400082ed0e8601640348004803b00a429b8a4505ea0b44004802700b20edc1ab8087064e1d443c8804b003a067c069804d266200dc13f404d80860e8c011404b80520b4417a8059004e021c004805f2662220a011c00900450076014853705ea009c1ab808703b60f14004801d04fe04cc29c870909724ddc0358625238a09ac03082270b910076014853705a20bd402c8027076e021c0ed8423042a002452283270e9e46cc3a8879110321d3437d9331008600741b2839f0d36008a00ec027010e0d5c1e1805905a214dc00e40239e6e0924851401d859e216c011801d01f6118c3d29504808700242e140378e12191425c87c509a609ac4c381c300d900a601480c30026003c0ed40298122030c01b8029004e14dc52282d1076e002463b91ab0ea21e4491a821513960d940048ef900ae153a014c027018600a4021804929f5010e01381db041636cc221402f806e15ba004c00706b2010c4179111001220bc29b802f05a2010c18080af076e0f4402f8a4505fe12844cb87510e9e20643c891b3042a0b3c1b2839d0f4a08ea021c02f05a226e420892fe805f113c015c82f135e0002004c0bd00b600bc03789b900ca02bc1e1842f0086035c0048001085626ba004c02f00de26e403280af01ae0a4405e805b0786104416892ff100a002200fc219007e0ad2004c06f00ca0f44057842f240e0064021853d030602f417f82a308aa00ac42f81f504b200242d8804b003e0b9a025c2b501ce0f3a01ac03505220064056899903f60bc2017c32d137210bc061800f006d000e01f80270032000c995802f0a7e14dc23083b91c460cb429b8d050a1a)) (q (ReplayFast.packedGroup 4 0x9c4001844301120672004c0050056001410a8001085e481c037832d016600e4062806309420a8c3ab82cf23ea1e04004826b01ae26b2004c001000a01f42179207065a001c05982710006095414080f5002900160028009019600240028011016609c414384ae80130014009800100fa006c00280770072001c059800904d6012406b9207002e53540518b9500f2003a00bc043019a01c43bb8052801f00541168074801b008447d8b29009a1a6c02540098002001401c821500fa0cb4003800900fe481c00193f101462e541538c670eb634a2004c0b3000209c401c8005042a082c0688d05014a10f2002c001042a082c1e183c500fa0014282954b062a0c5c00480d7001a108c00280010a0a005caa5807d078a0f0c1058215062a0c5c004826b01520bbc003801d172a13c40b280790a4621bc1c5400d935e0012004c007016609c40278019017e02f427c8379014e07a2002c001042a0f0c01c800d000e2dfc0048423000201f400d832d003a031401c80b3003e02d413580c9172a1c2403d800f09e2025c0c084eb0d8a365c0498081147e02c400281851a71003e03d852309da2684050838b06e60e040078344803f001c000807d00360cb400e80c500720f14059827108c2000c04c86a3172a01ec00f8061147e001200fc1651342) (q (ReplayFast.packedGroup 3 0x1c04f8b5a800700040018305004e02540028045011d0016217800700be2ea2001c003000a0022001c00b0002001c059800300760254422836b069e31241a880b724ad002e00080070166019c01d82dd020a033c15180d70006211405b800a800710440398b570005002600080c2800b000408280070166104401d8027042a0b7402c806500e6021c1cb8b57006e45dc2dd80568007019402c810501821a6c8bb855d0b72047c01984bf035a016a000c00504160004217920700de0cb400380b3001204d40228c4f0a7a01f425d82f309421c1404d806300721d743ab800d0e6a1c8c8fa85b102ee057c00a80bb016a) (ReplayFast.packedGroup 1 0x3b60004001800500de0c14217920700fa00d425080c3008a248c02e808b09fa078c02040058012004c001807d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30399 : (runProg 6 (evenMask 217) (s30399,get4 s30399 0) p30399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  intro h20 h38 h44 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7175 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4767,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1799,Z5532,Z1799,Z1799⟩,⟨(R u63 Z2821 63),(R (R Z6215 u44 44) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z163,(R Z4044 u124 124),Z7322,Z163⟩,⟨Z1155,Z4891,Z1155,Z1155⟩,⟨Z2036,Z5668,Z2036,Z2036⟩,⟨(R u63 Z3140 63),(R Z6552 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z360,Z4358,(R (R Z7668 u44 44) u104 104),Z360⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5020 u76 76),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R Z2317 u46 46),(R Z5820 u106 106),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3321,(R Z6786 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z591 u44 44),Z4628,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),Z5169,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6011 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R (R Z6985 u94 94) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R Z7215 u82 82),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4818,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1847 116),Z5562,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6264,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4092 u76 76),(R Z7357 u44 44),(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4913 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2089,Z5713,Z2089,Z2089⟩,⟨(R u110 Z3217 110),(R Z6631 u104 104),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u1 Z426 1),Z4426,(R (R Z7718 u44 44) u94 94),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5049 u76 76) u124 124),Z1382,Z1382⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5844 u106 106),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3395,(R Z6830 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z676,Z4680,Z676,Z676⟩,⟨(R Z1525 u22 22),Z5419,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),(R Z6075 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R Z7044 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z7240 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4842 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1900 102),Z5580,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R Z6406 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4140,(R Z7442 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R Z4968 u76 76),Z1273,Z1273⟩,⟨Z2145,Z5739,Z2145,Z2145⟩,⟨(R u127 Z3251 127),Z6721,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z475,Z4492,(R Z7780 u104 104),Z475⟩,⟨Z1404,(R Z5108 u106 106),Z1404,Z1404⟩,⟨(R (R Z2475 u44 44) u46 46),Z5863,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3460,(R (R Z6864 u44 44) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u110 Z715 110),(R Z4722 u124 124),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1631 u24 24),(R Z5486 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6126 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3663,(R Z7096 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R (R Z7267 u44 44) u82 82),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z4864,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5630 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z3019 63),(R Z6476 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4186,(R Z7633 u94 94),(R u15 Z309 15)⟩,⟨(R u58 Z1298 58),(R Z4998 u76 76),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2230,(R Z5770 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3270 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4534,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5138,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2525 113),Z5958,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R (R Z6912 u44 44) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z746 79),(R Z4746 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u38 38),(R Z5508 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6182 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3710,(R Z7126 u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7179 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z4805,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z6234,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4052 u76 76),(R Z7332 u94 94),(R Z189 u76 76)⟩,⟨(R u88 Z1161 88),(R Z4896 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2040,(R Z5690 u106 106),Z2040,Z2040⟩,⟨(R u127 Z3154 127),(R Z6575 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4368,(R Z7688 u94 94),(R Z377 u24 24)⟩,⟨Z1357,(R Z5033 u76 76),Z1357,Z1357⟩,⟨(R u110 Z2326 110),Z5828,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3326,Z6808,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),(R Z4644 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,(R Z5174 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2551 49),Z6030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z6994 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7221 u82 82),(R u65 Z32 65)⟩,⟨(R Z889 u22 22),Z4822,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u116 Z1858 116),(R Z5566 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6274 u44 44),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4104 u76 76),Z7375,(R u65 Z232 65)⟩,⟨Z1247,(R (R Z4919 u76 76) u124 124),Z1247,Z1247⟩,⟨Z2107,Z5726,Z2107,Z2107⟩,⟨(R u63 Z3234 63),(R Z6647 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,Z7739,(R u65 Z441 65)⟩,⟨Z1392,(R Z5053 u76 76),Z1392,Z1392⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z5848 u106 106) u124 124),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3418,(R (R Z6834 u44 44) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z692,Z4694,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5430,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2685 116),(R Z6082 u44 44),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3633,(R (R Z7048 u44 44) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R (R Z7246 u82 82) u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),Z4851,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1911,(R Z5584 u124 124),Z1911,Z1911⟩,⟨(R u58 Z2966 58),Z6416,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4158,(R Z7463 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1283,(R Z4975 u76 76),Z1283,Z1283⟩,⟨Z2189,(R Z5745 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R Z6737 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z491,Z4500,(R Z7803 u44 44),Z491⟩,⟨(R u20 Z1408 20),(R Z5113 u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2479 u44 44),Z5867,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3465,Z6889,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R Z4730 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,(R Z5490 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z6131,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7108,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R (R Z7278 u44 44) u82 82),(R u65 Z129 65)⟩,⟨Z1075,(R Z4876 u106 106),Z1075,Z1075⟩,⟨Z1999,(R Z5635 u106 106),Z1999,Z1999⟩,⟨(R u63 Z3036 63),(R (R Z6507 u94 94) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R Z7637 u94 94),(R u79 Z328 79)⟩,⟨(R u58 Z1304 58),(R Z5002 u76 76),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2240,Z5775,Z2240,Z2240⟩,⟨(R u63 Z3274 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,Z5145,Z1454,Z1454⟩,⟨(R u113 Z2529 113),Z5966,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z750 79),(R Z4750 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1751 102),(R Z5514 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2793 102),(R (R Z6192 u82 82) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3733,Z7131,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7186 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4809,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1818,Z5541,Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4064 u76 76),Z7341,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4900,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2050,Z5702,Z2050,Z2050⟩,⟨(R u127 Z3165 127),(R Z6584 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,Z4406,(R (R Z7692 u44 44) u94 94),Z390⟩,⟨Z1366,(R (R Z5039 u76 76) u106 106),Z1366,Z1366⟩,⟨(R u110 Z2330 110),(R Z5833 u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3373,Z6819,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z648 79),(R Z4656 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨(R u49 Z2610 49),Z6038,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,Z7010,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7229 u82 82),(R u1 Z37 1)⟩,⟨(R u20 Z925 20),Z4827,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1866 u104 104),(R (R Z5570 u106 106) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6302,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4110 u76 76),Z7413,(R u65 Z239 65)⟩,⟨Z1259,(R Z4958 u76 76),Z1259,Z1259⟩,⟨Z2125,(R Z5730 u124 124),Z2125,Z2125⟩,⟨(R u63 Z3239 63),Z6668,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R Z7748 u104 104),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),Z5088,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5852 u106 106) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,(R Z6841 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z696 u46 46),Z4706,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6102 u82 82),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3641,Z7058,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3895,(R Z7251 u82 82),Z88⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z4855,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u102 Z1957 102),Z5600,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u58 Z2977 58),(R Z6430 u44 44),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4170,(R Z7578 u94 94),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1288,(R Z4980 u76 76),Z1288,Z1288⟩,⟨(R Z2214 u44 44),(R Z5750 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3261 127),(R Z6741 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4510,(R (R Z7825 u44 44) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),Z5126,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2505 u104 104),(R Z5871 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,(R Z6896 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),(R Z4737 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5497 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z6143 u104 104),Z2750,Z2750⟩,⟨Z3690,Z7112,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z146,Z4020,Z7295,Z146⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4882,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2016,(R Z5648 u124 124),Z2016,Z2016⟩,⟨(R u127 Z3061 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4341 u106 106),Z7646,(R u79 Z340 79)⟩,⟨(R u58 Z1308 58),(R Z5008 u76 76),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5783,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3298 127),(R Z6768 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4547 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5150 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z5991,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R Z6927 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),Z4756,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z5520,Z1782,Z1782⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6199 u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3739,Z7139,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7194 u82 82),(R u65 Z23 65)⟩,⟨Z811,Z4813,Z811,Z811⟩,⟨Z1831,Z5548,Z1831,Z1831⟩,⟨(R u127 Z2852 127),Z6254,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4077 u76 76),(R (R Z7348 u44 44) u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4906 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2054 u38 38),Z5706,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u58 Z3188 58),(R Z6610 u44 44),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z406,Z4419,(R (R Z7705 u94 94) u104 104),Z406⟩,⟨Z1375,(R Z5043 u76 76),Z1375,Z1375⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z5838 u106 106),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4668 u106 106) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5189,Z1516,Z1516⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6058 u94 94),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3614,(R Z7040 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7233 u44 44) u82 82),(R u1 Z41 1)⟩,⟨Z960,Z4835,Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z5575 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2930 49),Z6328,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,(R Z4120 u76 76),Z7424,Z258⟩,⟨Z1264,(R Z4963 u76 76),Z1264,Z1264⟩,⟨(R Z2133 u106 106),(R Z5735 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3247 63),Z6713,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z470,Z4468,(R Z7761 u44 44),Z470⟩,⟨Z1400,Z5103,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5857,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z6851 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u110 Z706 110),(R Z4714 u124 124),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1627 u24 24),(R Z5471 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),Z6110,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z7070,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R Z7259 u82 82),(R u1 Z104 1)⟩,⟨Z1038,Z4860,Z1038,Z1038⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5607,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u58 Z2984 58),Z6455,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨Z300,Z4178,(R Z7590 u104 104),Z300⟩,⟨Z1294,(R Z4988 u76 76),Z1294,Z1294⟩,⟨Z2223,Z5765,Z2223,Z2223⟩,⟨(R u63 Z3266 63),(R Z6748 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,(R Z4526 u106 106),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u84 84),Z5134,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z5883,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3510,(R (R Z6906 u82 82) u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z742 79),(R Z4741 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),Z6162,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3697,(R Z7119 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4034,(R Z7300 u104 104),(R u20 Z158 20)⟩,⟨(R Z1150 u24 24),(R Z4886 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),Z5659,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6543 u104 104),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4350,Z7654,(R u79 Z346 79)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5014 u76 76) u106 106),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2295,Z5787,Z2295,Z2295⟩,⟨Z3317,Z6777,Z3317,Z3317⟩⟩,⟨⟨(R Z587 u44 44),Z4574,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R Z5165 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R Z6002 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3559,Z6972,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),(R Z4761 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5528,Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R (R Z6207 u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3759,(R Z7156 u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7176 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4799,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,Z5534,Z1808,Z1808⟩,⟨(R u63 Z2823 63),(R (R Z6216 u44 44) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z174,Z4046,Z7324,Z174⟩,⟨(R u88 Z1156 88),(R Z4892 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2037,Z5671,Z2037,Z2037⟩,⟨(R u127 Z3151 127),Z6562,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,Z4360,(R Z7671 u104 104),Z366⟩,⟨Z1341,(R (R Z5029 u76 76) u106 106),Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z5822 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3322,(R Z6788 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z5170 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6012 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,(R (R Z6987 u44 44) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R (R Z7216 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1852 116),Z5563,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6266 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4096 u76 76) u106 106),Z7360,(R u65 Z225 65)⟩,⟨Z1235,(R (R Z4914 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2102,(R Z5715 u124 124),Z2102,Z2102⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6634 u44 44) u104 104),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4428,(R Z7734 u104 104),(R u65 Z434 65)⟩,⟨Z1388,(R Z5050 u76 76),Z1388,Z1388⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z5845 u106 106) u124 124),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3397,(R Z6831 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z682,Z4684,Z682,Z682⟩,⟨(R Z1526 u22 22),(R Z5424 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2635 113),Z6078,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R Z7045 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4845,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1901 102),Z5581,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),(R Z6408 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4142,Z7445,(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R Z4969 u76 76),Z1274,Z1274⟩,⟨(R u58 Z2146 58),(R Z5741 u124 124),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u127 Z3252 127),(R Z6726 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z478,Z4494,(R Z7789 u44 44),Z478⟩,⟨(R u20 Z1405 20),Z5109,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5864 u124 124),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3462,(R Z6867 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z718 u94 94),(R Z4724 u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1649 88),Z5487,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6127 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,Z7097,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R (R Z7272 u82 82) u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),Z4865,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1977,(R Z5632 u106 106),Z1977,Z1977⟩,⟨(R u63 Z3023 63),Z6486,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4188,(R Z7634 u94 94),(R u15 Z314 15)⟩,⟨(R u58 Z1301 58),(R Z4999 u76 76),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2236,(R Z5771 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3271 63),(R Z6754 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4536,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5140,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2526 113),Z5959,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R Z6915 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),(R Z4747 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1736,Z5509,Z1736,Z1736⟩,⟨(R u102 Z2782 102),(R Z6186 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3718,Z7128,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3792,(R Z7180 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4806 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨(R u127 Z2837 127),Z6236,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4061 u76 76),Z7333,(R Z190 u84 84)⟩,⟨(R u88 Z1162 88),Z4897,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2047,(R (R Z5691 u106 106) u124 124),Z2047,Z2047⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4374,(R Z7689 u94 94),(R Z378 u24 24)⟩,⟨Z1362,(R (R Z5034 u76 76) u124 124),Z1362,Z1362⟩,⟨(R u110 Z2327 110),(R Z5830 u124 124),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3327,Z6812,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z645 79),Z4648,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R Z5175 u106 106),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6031,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3595,Z6995,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R (R Z7222 u44 44) u82 82),(R u65 Z34 65)⟩,⟨Z917,Z4823,Z917,Z917⟩,⟨Z1859,(R Z5567 u106 106),Z1859,Z1859⟩,⟨(R u116 Z2886 116),(R Z6276 u44 44),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4106 u76 76),(R (R Z7378 u44 44) u104 104),(R u65 Z233 65)⟩,⟨Z1248,(R Z4920 u76 76),Z1248,Z1248⟩,⟨Z2108,Z5727,Z2108,Z2108⟩,⟨(R u63 Z3235 63),(R Z6654 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R Z7741 u104 104),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5054 u76 76) u124 124),Z1393,Z1393⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z5849 u106 106),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3420,(R Z6837 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z693 u46 46),Z4696,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6083 u44 44),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3635,(R Z7051 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7248 u82 82),(R u65 Z68 65)⟩,⟨(R u20 Z978 20),(R Z4852 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,Z5585,Z1923,Z1923⟩,⟨(R u58 Z2968 58),Z6420,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u102 Z286 102),Z4160,(R Z7481 u44 44),(R u102 Z286 102)⟩,⟨Z1285,(R Z4976 u76 76),Z1285,Z1285⟩,⟨Z2205,Z5747,Z2205,Z2205⟩,⟨(R u127 Z3257 127),Z6738,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z502,Z4502,(R Z7810 u44 44),Z502⟩,⟨(R u20 Z1409 20),Z5114,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u110 Z2492 110),(R Z5868 u124 124),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3467,(R Z6890 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R Z4732 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6135,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7109,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R Z7281 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4879,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2001,(R (R Z5636 u106 106) u124 124),Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R Z6511 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4326,(R (R Z7638 u44 44) u94 94),(R u79 Z331 79)⟩,⟨Z1305,(R Z5004 u76 76),Z1305,Z1305⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨(R u127 Z3292 127),(R Z6758 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4544,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R Z5146 u124 124),Z1455,Z1455⟩,⟨(R u113 Z2530 113),Z5982,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z6921 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),Z4753,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u106 106),Z5517,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2794 86),(R Z6194 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3735,(R Z7132 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7190 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1819,Z5543,Z1819,Z1819⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,(R Z4068 u76 76),(R Z7343 u94 94),Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4901 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2051 u38 38),(R Z5703 u124 124),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3166 127),Z6595,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4408,(R Z7695 u94 94),(R u88 Z391 88)⟩,⟨Z1369,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1369,Z1369⟩,⟨(R u110 Z2331 110),Z5834,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4658 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨(R Z2619 u52 52),Z6050,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3603,(R Z7020 u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7230 u82 82),(R u1 Z38 1)⟩,⟨(R u20 Z926 20),Z4828,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z5571 u106 106),Z1871,Z1871⟩,⟨Z2912,(R Z6306 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z244,(R Z4111 u76 76),(R Z7416 u104 104),Z244⟩,⟨Z1260,(R (R Z4959 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2128,Z5731,Z2128,Z2128⟩,⟨(R u63 Z3240 63),(R Z6682 u44 44),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R (R Z7749 u44 44) u104 104),(R u65 Z452 65)⟩,⟨Z1397,(R Z5095 u106 106),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5853,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3436,Z6842,Z3436,Z3436⟩⟩,⟨⟨(R Z697 u46 46),Z4708,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6103 u82 82),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3642,(R Z7061 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3903,(R (R Z7252 u44 44) u82 82),(R u1 Z91 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4856,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5601 u106 106),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u58 Z2978 58),Z6444,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u86 Z290 86),Z4172,(R (R Z7581 u94 94) u104 104),(R u86 Z290 86)⟩,⟨Z1290,(R Z4983 u76 76),Z1290,Z1290⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨(R u127 Z3263 127),Z6742,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4512,(R Z7835 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨(R u49 Z2510 49),(R Z5872 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3495,(R Z6901 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6147,Z2753,Z2753⟩,⟨Z3691,(R Z7113 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4024 u106 106),(R Z7296 u94 94),(R u20 Z147 20)⟩,⟨Z1129,(R Z4883 u106 106),Z1129,Z1129⟩,⟨Z2019,(R Z5650 u124 124),Z2019,Z2019⟩,⟨(R u127 Z3062 127),(R Z6526 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4343 u106 106),(R Z7647 u44 44),(R u79 Z341 79)⟩,⟨Z1309,(R Z5009 u76 76),Z1309,Z1309⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5784 u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3299 127),Z6769,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4548 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,Z5153,Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z5995,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,Z6936,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z755 79),Z4757,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6202 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3741,Z7146,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R (R Z7195 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4814,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5549 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2855,Z6255,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),(R Z4078 u76 76),(R Z7351 u94 94),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4909 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2056 u38 38),(R Z5707 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u58 Z3195 58),(R Z6611 u44 44),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4420,(R (R Z7707 u44 44) u94 94),(R u1 Z414 1)⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨(R u110 Z2377 110),(R Z5839 u106 106),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3392,(R Z6824 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R Z4672 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R Z5190 u124 124),Z1519,Z1519⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6062,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,(R Z7041 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7236 u82 82),(R u1 Z42 1)⟩,⟨Z961,(R Z4836 u124 124),Z961,Z961⟩,⟨(R Z1894 u38 38),Z5576,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6330 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4130,(R Z7427 u104 104),(R Z268 u22 22)⟩,⟨Z1265,(R (R Z4964 u76 76) u124 124),Z1265,Z1265⟩,⟨(R Z2134 u106 106),(R (R Z5736 u106 106) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6714 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z471,Z4470,Z7770,Z471⟩,⟨Z1401,Z5104,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5858 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R Z6856 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z708,(R Z4716 u124 124),Z708,Z708⟩,⟨(R Z1628 u24 24),Z5472,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6112,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7071 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3970,(R (R Z7260 u44 44) u82 82),(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),(R Z4861 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5615 u124 124),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u58 Z2989 58),Z6458,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u15 Z302 15),Z4180,(R Z7592 u44 44),(R u15 Z302 15)⟩,⟨(R u58 Z1295 58),(R (R Z4989 u76 76) u124 124),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2224,(R Z5766 u124 124),Z2224,Z2224⟩,⟨(R u63 Z3267 63),(R Z6749 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4528 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5135,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2517 49),Z5931,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3512,(R Z6907 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z743 79),(R Z4743 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5504 u124 124),Z1712,Z1712⟩,⟨(R (R Z2776 u22 22) u38 38),Z6163,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3701,(R Z7120 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,Z4036,Z7301,Z159⟩,⟨(R Z1151 u24 24),(R (R Z4887 u106 106) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),Z5660,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3124,Z6546,Z3124,Z3124⟩⟩,⟨⟨Z349,Z4352,(R Z7655 u44 44),Z349⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5017 u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2312,(R Z5788 u124 124),Z2312,Z2312⟩,⟨Z3318,Z6781,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u44 44),Z4585,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1492,Z5166,Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z6003 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z6977 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z761 15),Z4764,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,Z5529,Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z6210 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,(R Z7158 u44 44),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R (R Z7177 u82 82) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4800,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R Z5535 u106 106),Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R Z6226 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z180,Z4048,(R Z7325 u104 104),Z180⟩,⟨(R u88 Z1158 88),Z4893,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2038,(R Z5688 u106 106),Z2038,Z2038⟩,⟨(R u127 Z3152 127),Z6563,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4364 u124 124),(R Z7673 u44 44),(R Z374 u24 24)⟩,⟨Z1343,(R Z5031 u76 76),Z1343,Z1343⟩,⟨(R Z2319 u46 46),Z5824,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3324,Z6806,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R Z5172 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6022,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3577,Z6992,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7217 u82 82),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4820,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1853,(R Z5564 u124 124),Z1853,Z1853⟩,⟨(R Z2883 u24 24),Z6270,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4098 u76 76),(R Z7365 u44 44),(R u65 Z226 65)⟩,⟨Z1236,(R Z4917 u76 76),Z1236,Z1236⟩,⟨Z2104,Z5716,Z2104,Z2104⟩,⟨(R u63 Z3232 63),(R (R Z6635 u44 44) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4440,Z7735,(R u65 Z437 65)⟩,⟨Z1389,(R Z5051 u76 76),Z1389,Z1389⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5846 u106 106),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3399,(R (R Z6832 u94 94) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z683,(R Z4688 u124 124),Z683,Z683⟩,⟨Z1553,Z5427,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6079,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R (R Z7046 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R (R Z7242 u82 82) u94 94),(R u65 Z63 65)⟩,⟨Z969,Z4848,Z969,Z969⟩,⟨(R u102 Z1905 102),(R Z5582 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),Z6410,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4146,(R Z7446 u104 104),(R u102 Z277 102)⟩,⟨Z1280,(R Z4971 u76 76),Z1280,Z1280⟩,⟨(R u58 Z2156 58),Z5742,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3253 127),(R Z6731 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z483,Z4496,(R Z7797 u104 104),Z483⟩,⟨Z1406,Z5111,Z1406,Z1406⟩,⟨(R (R Z2477 u44 44) u46 46),Z5865,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3463,(R Z6876 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z726 15),Z4726,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1650 88),(R Z5488 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),(R Z6128 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3666,(R Z7102 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R Z4866 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1978,(R Z5633 u106 106),Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z6494 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4314,(R Z7635 u94 94),(R u15 Z317 15)⟩,⟨Z1302,(R (R Z5000 u76 76) u124 124),Z1302,Z1302⟩,⟨Z2237,(R (R Z5772 u106 106) u124 124),Z2237,Z2237⟩,⟨(R u63 Z3272 63),(R Z6755 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4538,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R Z5141 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z5962 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3522,Z6917,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z748 79),(R Z4748 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5510,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u86 Z2788 86),(R (R Z6190 u82 82) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3719,Z7129,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R (R Z7181 u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),Z4807,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1815,Z5539,Z1815,Z1815⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4062 u76 76),(R Z7336 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1167,Z4898,Z1167,Z1167⟩,⟨Z2048,(R Z5692 u106 106),Z2048,Z2048⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4378,(R (R Z7690 u94 94) u104 104),(R Z379 u24 24)⟩,⟨Z1363,(R (R Z5037 u76 76) u106 106),Z1363,Z1363⟩,⟨(R u110 Z2328 110),Z5831,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3359,(R Z6813 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R Z4652 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5176 u106 106) u124 124),Z1504,Z1504⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6034 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3596,(R Z6996 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R (R Z7227 u82 82) u94 94),Z35⟩,⟨(R u20 Z922 20),(R Z4824 u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u116 Z1860 116),(R Z5568 u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6286,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4108 u76 76),(R Z7381 u104 104),(R u65 Z237 65)⟩,⟨Z1256,(R Z4952 u76 76),Z1256,Z1256⟩,⟨Z2109,Z5728,Z2109,Z2109⟩,⟨(R u63 Z3237 63),(R Z6655 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4454,Z7742,(R u65 Z447 65)⟩,⟨Z1394,(R Z5055 u76 76),Z1394,Z1394⟩,⟨Z2401,(R (R Z5850 u106 106) u124 124),Z2401,Z2401⟩,⟨Z3432,Z6839,Z3432,Z3432⟩⟩,⟨⟨(R Z694 u46 46),Z4700,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5439,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6084 u44 44),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3637,Z7056,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R Z7249 u82 82),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),Z4853,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5586 u124 124),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u58 Z2971 58),(R Z6423 u104 104),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4164 u106 106),(R Z7567 u94 94),(R u86 Z287 86)⟩,⟨Z1286,(R (R Z4977 u76 76) u124 124),Z1286,Z1286⟩,⟨(R Z2210 u44 44),(R Z5748 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3259 127),Z6739,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4506 u124 124),(R (R Z7818 u44 44) u104 104),(R Z506 u76 76)⟩,⟨Z1410,Z5116,Z1410,Z1410⟩,⟨(R u110 Z2493 110),(R Z5869 u124 124),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3488,Z6891,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5492 u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,Z7110,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z4006,(R (R Z7285 u44 44) u82 82),Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4880,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2002,Z5643,Z2002,Z2002⟩,⟨(R u127 Z3056 127),(R Z6512 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4328,(R Z7641 u94 94),(R u79 Z334 79)⟩,⟨(R u58 Z1306 58),(R (R Z5005 u76 76) u106 106),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2273,(R Z5781 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3293 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4545 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,Z5147,Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R Z5986 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,Z6922,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z752 79),Z4754,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6195 u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3737,Z7135,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R (R Z7191 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z4811 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,(R Z5544 u106 106),Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z6250 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4072 u76 76),(R Z7345 u94 94),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4902,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2052 u38 38),Z5704,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3175,(R Z6603 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z396 88),(R Z4414 u124 124),(R (R Z7698 u94 94) u104 104),(R u88 Z396 88)⟩,⟨Z1370,(R (R Z5041 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2338,(R Z5835 u124 124),Z2338,Z2338⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z657 79),(R Z4660 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z5185 u124 124),Z1512,Z1512⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6052,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3604,(R Z7029 u44 44),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R (R Z7231 u82 82) u104 104),(R u1 Z39 1)⟩,⟨Z934,(R Z4831 u106 106),Z934,Z934⟩,⟨Z1885,Z5572,Z1885,Z1885⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6310,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z247,(R (R Z4116 u76 76) u124 124),Z7417,Z247⟩,⟨Z1261,(R Z4960 u76 76),Z1261,Z1261⟩,⟨(R Z2130 u106 106),(R Z5732 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6683 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,(R Z4464 u124 124),(R Z7752 u104 104),Z459⟩,⟨Z1398,(R Z5100 u124 124),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5855 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,(R Z6843 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z702,Z4710,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z6104 u82 82),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3644,Z7062,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R Z7255 u82 82),(R u1 Z92 1)⟩,⟨Z1023,(R Z4857 u124 124),Z1023,Z1023⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5604,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u58 Z2979 58),(R Z6450 u94 94),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4174,(R (R Z7583 u44 44) u94 94),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u58 Z1292 58),(R (R Z4984 u76 76) u106 106),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2218,(R Z5752 u124 124),Z2218,Z2218⟩,⟨Z3264,(R Z6743 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R Z510 u106 106),Z4522,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u20 Z1414 20),Z5128,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2511 49),Z5875,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3496,(R Z6904 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),(R Z4739 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,(R Z6150 u44 44),Z2764,Z2764⟩,⟨Z3694,Z7116,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4028,Z7297,(R u20 Z153 20)⟩,⟨Z1142,(R Z4884 u106 106),Z1142,Z1142⟩,⟨(R Z2024 u104 104),Z5653,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3063 127),Z6535,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4344 u106 106),Z7650,(R u79 Z343 79)⟩,⟨Z1317,(R (R Z5010 u76 76) u124 124),Z1317,Z1317⟩,⟨(R (R Z2293 u76 76) u124 124),Z5785,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3300 127),(R Z6772 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z579,Z4550,Z579,Z579⟩,⟨Z1471,(R Z5155 u124 124),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z5998,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,Z6961,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),Z4758,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨Z2806,(R Z6203 u82 82),Z2806,Z2806⟩,⟨Z3756,(R Z7152 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7196 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4815,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5550,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2859,Z6258,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),(R Z4079 u76 76),(R Z7355 u104 104),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4910 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R Z3201 u46 46),(R Z6612 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4422,(R (R Z7712 u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1377,(R Z5047 u76 76),Z1377,Z1377⟩,⟨(R u110 Z2378 110),(R Z5840 u106 106),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3393,Z6827,Z3393,Z3393⟩⟩,⟨⟨Z669,Z4676,Z669,Z669⟩,⟨(R Z1521 u22 22),Z5191,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R (R Z7042 u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R (R Z7238 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4837,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),Z5577,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6343,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4132,(R Z7429 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1267,(R Z4965 u76 76),Z1267,Z1267⟩,⟨Z2135,(R Z5737 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z472,Z4482,(R Z7776 u104 104),Z472⟩,⟨(R u20 Z1402 20),Z5105,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5859,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z6858 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u110 Z710 110),Z4718,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1629,(R Z5481 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2712 49),Z6118,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3656,Z7072,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3974 u76 76),(R (R Z7265 u82 82) u104 104),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),Z4862,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z1969 102),(R Z5625 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u58 Z2990 58),(R Z6466 u104 104),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4182 u124 124),(R Z7612 u104 104),(R u15 Z305 15)⟩,⟨Z1296,(R Z4991 u76 76),Z1296,Z1296⟩,⟨Z2225,Z5767,Z2225,Z2225⟩,⟨(R u63 Z3268 63),(R Z6751 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4530,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5136 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2518 49),(R Z5935 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3514,(R (R Z6910 u82 82) u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4744 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1727,(R Z5506 u124 124),Z1727,Z1727⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6170 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3703,(R (R Z7121 u94 94) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4038,Z7305,(R u20 Z160 20)⟩,⟨(R Z1153 u24 24),(R Z4888 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R Z5661 u124 124),Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z6547,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4354,Z7658,Z353⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5018 u76 76),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2313,(R Z5818 u106 106),Z2313,Z2313⟩,⟨Z3319,(R Z6782 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z589 u44 44),Z4587,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1493,Z5167,Z1493,Z1493⟩,⟨Z2541,Z6006,Z2541,Z2541⟩,⟨Z3561,Z6980,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),Z4765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1797,(R Z5530 u124 124),Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z6211 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3761,(R Z7165 u44 44),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z7178 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4803,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,Z5536,Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R Z6227 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4050 u76 76),Z7330,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z4894,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2039,(R Z5689 u106 106),Z2039,Z2039⟩,⟨(R u127 Z3153 127),Z6571,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4366,(R Z7680 u44 44),(R Z376 u24 24)⟩,⟨Z1355,(R Z5032 u76 76),Z1355,Z1355⟩,⟨Z2321,Z5827,Z2321,Z2321⟩,⟨Z3325,(R Z6807 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5173 u106 106),Z1499,Z1499⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6023,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3589,Z6993,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3845,(R (R Z7220 u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4821,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1854 116),Z5565,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6272,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4100 u76 76),Z7371,(R u65 Z227 65)⟩,⟨Z1241,(R Z4918 u76 76),Z1241,Z1241⟩,⟨Z2105,(R Z5725 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3233 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4444 u106 106),(R Z7736 u44 44),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5052 u76 76) u124 124),Z1390,Z1390⟩,⟨(R u110 Z2390 110),(R Z5847 u106 106),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3417,(R Z6833 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5429 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2679 116),Z6080,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3632,(R Z7047 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u65 Z65 65)⟩,⟨(R u20 Z972 20),Z4849,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1906 102),Z5583,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2961 u122 122),Z6411,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u86 Z281 86),Z4148,(R Z7448 u44 44),(R u86 Z281 86)⟩,⟨Z1282,(R (R Z4972 u76 76) u106 106),Z1282,Z1282⟩,⟨(R (R Z2158 u44 44) u46 46),Z5743,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z6736,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z484,Z4498,(R Z7801 u104 104),Z484⟩,⟨Z1407,Z5112,Z1407,Z1407⟩,⟨(R Z2478 u46 46),(R Z5866 u124 124),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3464,(R Z6884 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1655 u94 94),(R Z5489 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),Z6130,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7107 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R (R Z7276 u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),Z4867,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1989,(R Z5634 u106 106),Z1989,Z1989⟩,⟨(R u63 Z3025 63),(R Z6495 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R (R Z7636 u94 94) u104 104),(R u15 Z320 15)⟩,⟨(R u58 Z1303 58),(R Z5001 u76 76),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3273 63),(R Z6756 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4540,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5144,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z5963 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,Z6919,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4749 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1750 102),Z5511,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6191 u82 82) u94 94),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3724,(R Z7130 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R (R Z7183 u44 44) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4808,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5540 u124 124),Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6243,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4063 u76 76),(R Z7338 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨Z1181,(R Z4899 u124 124),Z1181,Z1181⟩,⟨Z2049,Z5698,Z2049,Z2049⟩,⟨(R u127 Z3164 127),(R Z6583 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4396 u106 106),(R Z7691 u94 94),(R u88 Z385 88)⟩,⟨Z1364,(R (R Z5038 u76 76) u106 106),Z1364,Z1364⟩,⟨(R u110 Z2329 110),Z5832,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3372,(R Z6818 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),(R Z4654 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z5177 u106 106),Z1506,Z1506⟩,⟨Z2594,(R Z6035 u82 82),Z2594,Z2594⟩,⟨Z3601,Z6999,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7228 u82 82),(R u1 Z36 1)⟩,⟨(R u20 Z923 20),Z4825,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u116 Z1864 116),(R Z5569 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6300,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4109 u76 76),(R Z7390 u44 44),(R u65 Z238 65)⟩,⟨Z1257,(R Z4953 u76 76),Z1257,Z1257⟩,⟨Z2121,Z5729,Z2121,Z2121⟩,⟨(R u63 Z3238 63),Z6667,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4456,(R Z7743 u44 44),(R u65 Z449 65)⟩,⟨Z1395,(R (R Z5056 u76 76) u124 124),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,Z6840,Z3433,Z3433⟩⟩,⟨⟨(R Z695 u46 46),(R Z4704 u124 124),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6095,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3639,(R Z7057 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3886,(R (R Z7250 u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z4854,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u102 Z1956 102),Z5598,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u58 Z2976 58),(R Z6424 u104 104),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u102 Z288 102),Z4168,(R Z7573 u44 44),(R u102 Z288 102)⟩,⟨Z1287,(R Z4978 u76 76),Z1287,Z1287⟩,⟨(R Z2212 u44 44),Z5749,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3260 127),Z6740,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4508 u124 124),(R Z7821 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5120 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u110 Z2496 110),Z5870,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R Z4736 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6140,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3689,(R Z7111 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4008,Z7294,Z141⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4881 u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2015,Z5647,Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4340,(R Z7645 u104 104),(R u79 Z335 79)⟩,⟨(R u58 Z1307 58),(R Z5006 u76 76),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5782,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3294 127),(R Z6762 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4546 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,Z5149,Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R Z5988 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,Z6924,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z753 79),Z4755,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,(R Z5519 u124 124),Z1770,Z1770⟩,⟨(R u86 Z2797 86),(R Z6198 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3738,(R Z7138 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7192 u82 82),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z4812,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1825,Z5547,Z1825,Z1825⟩,⟨(R u127 Z2850 127),(R Z6252 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4074 u76 76),(R (R Z7346 u94 94) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R Z4903 u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2053 u38 38),(R Z5705 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3177,Z6608,Z3177,Z3177⟩⟩,⟨⟨(R Z401 u104 104),(R Z4416 u124 124),(R (R Z7700 u44 44) u94 94),(R Z401 u104 104)⟩,⟨Z1371,(R Z5042 u76 76),Z1371,Z1371⟩,⟨Z2347,Z5836,Z2347,Z2347⟩,⟨Z3378,(R Z6822 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R Z4664 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,Z5187,Z1513,Z1513⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6054,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3613,(R Z7037 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7232 u82 82),(R u1 Z40 1)⟩,⟨Z935,Z4834,Z935,Z935⟩,⟨(R Z1892 u38 38),Z5573,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6311,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z249,(R Z4118 u76 76),(R Z7423 u94 94),Z249⟩,⟨Z1262,(R Z4962 u76 76),Z1262,Z1262⟩,⟨(R Z2131 u106 106),(R Z5734 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6684 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z463,Z4466,(R Z7754 u44 44),Z463⟩,⟨(R u20 Z1399 20),Z5102,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5856,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3439,Z6846,Z3439,Z3439⟩⟩,⟨⟨(R u110 Z704 110),Z4712,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1606,(R Z5466 u106 106),Z1606,Z1606⟩,⟨Z2700,Z6106,Z2700,Z2700⟩,⟨Z3645,(R Z7063 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3946 u106 106),(R (R Z7258 u82 82) u104 104),(R u1 Z100 1)⟩,⟨Z1037,Z4858,Z1037,Z1037⟩,⟨(R u102 Z1960 102),(R Z5606 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u58 Z2981 58),Z6454,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4176,Z7589,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1293,(R Z4987 u76 76),Z1293,Z1293⟩,⟨Z2219,Z5764,Z2219,Z2219⟩,⟨(R u63 Z3265 63),Z6746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4524,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1421,(R Z5131 u106 106),Z1421,Z1421⟩,⟨(R u49 Z2514 49),Z5879,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3508,(R Z6905 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5501 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6151 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3696,(R Z7118 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4032,Z7299,(R u20 Z155 20)⟩,⟨Z1145,(R Z4885 u106 106),Z1145,Z1145⟩,⟨(R Z2025 u104 104),(R Z5656 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3068 u124 124),Z6539,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R Z7653 u104 104),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5011 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5786 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3316 u124 124),(R Z6774 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z586,Z4552,Z586,Z586⟩,⟨Z1490,Z5156,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,(R Z6971 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),Z4760,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R Z5525 u106 106),Z1789,Z1789⟩,⟨(R u63 Z2808 63),(R (R Z6206 u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3758,(R (R Z7153 u44 44) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7197 u44 44) u82 82),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4816,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1846,(R Z5559 u106 106),Z1846,Z1846⟩,⟨Z2862,Z6262,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z213 1),(R Z4080 u76 76),Z7356,(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R Z4911 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2084,(R Z5710 u106 106),Z2084,Z2084⟩,⟨(R u110 Z3211 110),Z6623,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u1 Z424 1),Z4424,(R (R (R Z7713 u44 44) u94 94) u104 104),(R u1 Z424 1)⟩,⟨Z1381,(R Z5048 u76 76),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5843 u106 106),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3394,(R Z6829 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z671,Z4678,Z671,Z671⟩,⟨(R Z1522 u22 22),(R Z5192 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2633 113),Z6067,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7043 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R (R Z7239 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),Z4838,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1899 102),(R Z5579 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z6402,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4138,(R Z7434 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1268,(R Z4966 u76 76),Z1268,Z1268⟩,⟨(R u58 Z2144 58),Z5738,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3250 127),(R Z6720 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z474,(R Z4488 u106 106),(R (R Z7777 u44 44) u104 104),Z474⟩,⟨(R u20 Z1403 20),Z5107,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2454,(R Z5860 u124 124),Z2454,Z2454⟩,⟨Z3458,(R Z6863 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u110 Z712 110),Z4720,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1630 u24 24),Z5484,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z6122,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7075 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u76 76),(R Z7266 u82 82),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),Z4863,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5628,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z3018,(R Z6474 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4184 u124 124),(R Z7616 u104 104),(R u15 Z308 15)⟩,⟨(R u58 Z1297 58),(R (R Z4995 u76 76) u106 106),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2229,(R Z5769 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3269 63),(R Z6752 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4532,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5137,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2524 49),Z5954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3515,(R Z6911 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z745 79),(R Z4745 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1733 u38 38),Z5507,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6174 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3704,(R (R Z7123 u44 44) u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4042 u124 124),(R Z7321 u94 94),(R u20 Z161 20)⟩,⟨(R Z1154 u24 24),Z4890,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2035,Z5662,Z2035,Z2035⟩,⟨(R u63 Z3128 63),(R Z6551 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z357,Z4356,(R Z7662 u44 44),Z357⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5019 u76 76) u124 124),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R Z2316 u46 46),(R Z5819 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3320,Z6783,Z3320,Z3320⟩⟩,⟨⟨(R Z590 u44 44),(R Z4624 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),Z5168,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6007,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3566,(R Z6982 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z763 15),(R Z4766 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1798,Z5531,Z1798,Z1798⟩,⟨(R u63 Z2820 63),(R (R Z6214 u44 44) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3762,(R Z7173 u82 82),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30399 ok30399)
