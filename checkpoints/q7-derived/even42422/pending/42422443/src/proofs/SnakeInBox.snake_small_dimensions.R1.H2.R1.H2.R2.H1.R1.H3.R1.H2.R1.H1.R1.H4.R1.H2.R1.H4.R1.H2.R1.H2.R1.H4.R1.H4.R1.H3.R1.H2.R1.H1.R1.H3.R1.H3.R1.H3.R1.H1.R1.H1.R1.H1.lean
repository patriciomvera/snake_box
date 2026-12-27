import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856431841296) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 747672308155727880) (lf 15369281669) (lf 15369281669)) (node (lf 663631) (lf 111063291478076) (lf 663631) (lf 663631)) (lf 139104933028053)) (node (node (lf 13624254603) (lf 1523770) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 111060070252556) (lf 62126769446929) (lf 62126769446929)) (lf 1794139) (lf 114852675792889672121417788)) (node (node (lf 10182728842672787832836) (lf 136353669906516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362543129) (lf 103365099356196) (lf 4362543129) (lf 4362543129)) (lf 15906676901) (lf 3260675)) (node (node (lf 14698111115) (lf 134155384815664) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241712) (lf 990889780730806320) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7584211047) (lf 3342667))) (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 3825606695) (lf 1044909887320358920) (lf 3825606695) (lf 3825606695)) (node (lf 12470512453668972421138) (lf 134153707094086) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16712130743)) (node (node (lf 85771370446980) (lf 1966192) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443187379) (lf 891794094777827348) (lf 16443187379) (lf 16443187379)) (lf 1810525) (lf 139104127525053)) (node (node (lf 14295408773) (lf 1564767) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 8560235096289913225252) (lf 33539064487979) (lf 33539064487979)) (lf 16577781927) (lf 3391773)) (node (node (lf 121506840682645) (lf 13289119814) (lf 121506840682645) (lf 121506840682645)) (node (lf 117661570228358) (lf 13288128560) (lf 117661570228358) (lf 117661570228358)) (lf 62129722695729) (lf 3228003))) (node (node (node (lf 9597689991) (lf 7084333436405832597532) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786177097736) (lf 108860778528776) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 64327672045589) (lf 134155183489116) (lf 64327672045589) (lf 64327672045589)) (lf 16712130805)) (node (node (lf 1187857) (lf 8855301948771138011194) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 129752305074196) (lf 16443023509) (lf 16443023509)) (lf 138553297944732) (lf 2105595)) (node (node (lf 13745439023113) (lf 105013292957716) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 103365233573926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136355549880550) (lf 3522863)) (node (node (lf 221207) (lf 16375513183) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 1044949469739221040) (lf 119860593516682) (lf 119860593516682)) (lf 1153054011731837160) (lf 3309941))) (node (node (node (lf 84122371432581) (lf 105564793733166) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 81373255860236) (lf 131403384971407) (lf 131403384971407)) (lf 16577650887) (lf 16980599019)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 828752495148138532) (lf 100617327796375) (lf 100617327796375)) (lf 1990885) (lf 8658067577)) (node (node (lf 101715094446217) (lf 1044926379995160614) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 945849385739485226) (lf 12953559197) (lf 12953559197)) (lf 1941613) (lf 3375425)) (node (node (lf 1826959) (lf 666607514862911496) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 127555295051826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16309182643) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 85772107743256) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 7674593206973476683784) (lf 100617059360903) (lf 100617059360903)) (node (lf 132505178595473) (lf 127555966140476) (lf 132505178595473) (lf 132505178595473)) (lf 139104664461525)) (node (node (lf 13624369291) (lf 116561118134336) (lf 13624369291) (lf 13624369291)) (node (lf 1378164162030886930) (lf 127552744914956) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 121510733439131) (lf 139105067245789)) (node (node (lf 10268876947) (lf 131955757547606) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 108862657576996) (lf 12953526455) (lf 12953526455)) (lf 7986815079) (lf 3178765)) (node (node (lf 33537050976269) (lf 12819300408) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 12348489776) (lf 141300197728441) (lf 141300197728441)) (lf 16175194343) (lf 3195219))) (node (node (node (lf 9463472261) (lf 9150539907251877609496) (lf 9463472261) (lf 9463472261)) (node (lf 7046897703) (lf 7748434226463977652232) (lf 7046897703) (lf 7046897703)) (node (lf 133605361361107) (lf 129755928952906) (lf 133605361361107) (lf 133605361361107)) (lf 16577781943)) (node (node (lf 5301739535) (lf 138554572243056) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 1062930883168043028) (lf 12013838485) (lf 12013838485)) (lf 8389369941) (lf 9445872513899808129212)) (node (node (lf 5838921751) (lf 105012487651336) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 828753594659766310) (lf 103916399648923) (lf 103916399648923)) (lf 66528037642343) (lf 3490079)) (node (node (lf 103914386137229) (lf 14966931530) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047094343) (lf 14764703792) (lf 7047094343) (lf 7047094343)) (lf 111225344864161882050265136) (lf 3178861))) (node (node (node (lf 11208351879) (lf 9150422815860589019164) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 120955406614536) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206611) (lf 8560280153176907939914) (lf 134705007206611) (lf 134705007206611)) (lf 141303956283625)) (node (node (lf 114908697059469) (lf 117660227125306) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098979476094877844) (lf 8560280123490093989908) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 778327) (lf 2105535)) (node (node (lf 10330428900450345598996) (lf 1004423673115541524) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 114360350015526) (lf 68723839311931) (lf 68723839311931)) (lf 7315742795) (lf 3309875)) (node (node (lf 1319067) (lf 1099000919389798492) (lf 1319067) (lf 1319067)) (node (lf 6241787979) (lf 1062964968028782640) (lf 6241787979) (lf 6241787979)) (lf 1153054011597586640) (lf 3408249))) (node (node (node (lf 83572078723204) (lf 1425454) (lf 83572078723204) (lf 83572078723204)) (node (lf 1071961176664260750) (lf 93467883945996) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 118211661586583) (lf 16846315707)) (node (node (lf 10134659219) (lf 9298276011418640646208) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 936838887815643172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 133056612319460) (lf 8658034753)) (node (node (lf 10805780617) (lf 105015306240048) (lf 10805780617) (lf 10805780617)) (node (lf 1135012671898730652) (lf 97867943788586) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 8389501029) (lf 3506497)) (node (node (lf 4362346525) (lf 8117233999950018412552) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 111063023042616) (lf 131405666967751) (lf 131405666967751)) (lf 13724936103172250681444) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (node (lf 126456052433063) (lf 765686706665242632) (lf 126456052433063) (lf 126456052433063)) (node (lf 131955422773392) (lf 9002947960054632546364) (lf 131955422773392) (lf 131955422773392)) (lf 9298276040563618513108)) (node (node (lf 1946296333) (lf 136352327729216) (lf 1946296333) (lf 1946296333)) (node (lf 12550824083) (lf 738671705970737172) (lf 12550824083) (lf 12550824083)) (lf 138003407855819) (lf 141304224719085)) (node (node (lf 86321931657349) (lf 136354072559706) (lf 86321931657349) (lf 86321931657349)) (node (lf 136902151184567) (lf 120957285662756) (lf 136902151184567) (lf 136902151184567)) (lf 6912794663) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 1044936275599810616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 1062950674377408560) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16040943791) (lf 3342675))) (node (node (node (lf 11074117765) (lf 9150666008041444212760) (lf 11074117765) (lf 11074117765)) (node (lf 7046832165) (lf 7674674271766769500168) (lf 7046832165) (lf 7046832165)) (node (lf 981902380739747986) (lf 129756331606096) (lf 981902380739747986) (lf 981902380739747986)) (lf 66528306077753)) (node (node (lf 11745239183) (lf 8855392014166615818286) (lf 11745239183) (lf 11745239183)) (node (lf 12685090965) (lf 7674692292762348781588) (lf 12685090965) (lf 12685090965)) (lf 12839492372788973043740) (lf 1056887)) (node (node (lf 14429659287) (lf 9127583752) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 936839987327270950) (lf 138001394393243) (lf 138001394393243)) (lf 925801) (lf 3326245)) (node (node (lf 6936696433977169445004) (lf 14966997074) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 180326886850568) (lf 990900775847247920) (lf 180326886850568) (lf 180326886850568)) (lf 132507192107241) (lf 3375473))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 128654538793098) (lf 8117477194329896861704) (lf 128654538793098) (lf 128654538793098)) (lf 16443416725) (lf 16712114361)) (node (node (lf 114909770817677) (lf 9298239979323086733370) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 6936723459416915230756) (lf 31339772796967) (lf 31339772796967)) (lf 1827023) (lf 2056383)) (node (node (lf 84122774184073) (lf 12819136548) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423205656064114716) (lf 134151559610406) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16846266603) (lf 3522871)) (node (node (lf 1826977) (lf 6124949611188743929864) (lf 1826977) (lf 1826977)) (node (lf 6241738765) (lf 1062977062656868400) (lf 6241738765) (lf 6241738765)) (lf 16577896691) (lf 3506553))) (node (node (node (lf 2885787659) (lf 102266795671606) (lf 2885787659) (lf 2885787659)) (node (lf 3288719377) (lf 936825693676109836) (lf 3288719377) (lf 3288719377)) (lf 16711868569) (lf 9298289549712696230074)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1062939679261065252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047258149) (lf 17249050817)) (node (node (lf 3959660571) (lf 1564720) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 108863060230186) (lf 516143) (lf 516143)) (lf 1135039063399416036) (lf 3211591)) (node (node (lf 10805813393) (lf 6789140484234552836104) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 127555697705016) (lf 131405532717199) (lf 131405532717199)) (lf 13724936103172250566740) (lf 1179664)))) (node (node (node (node (lf 80273610948740) (lf 136349643374616) (lf 80273610948740) (lf 80273610948740)) (node (lf 3288653861) (lf 846751500763267080) (lf 3288653861) (lf 3288653861)) (node (lf 12470512453668972429395) (lf 115462009143366) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 7986667575)) (node (node (lf 702640716170477700) (lf 1736788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376620322962) (lf 93468420816916) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8191345281055680184474) (lf 141304224522429)) (node (node (lf 117108257235077) (lf 105014769737770) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 7674755351953225105444) (lf 16711622809) (lf 16711622809)) (lf 15638257831) (lf 3375385)) (node (node (lf 103914386186381) (lf 14966816828) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504854511622) (lf 945859281344233520) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8855513644349823500462) (lf 3342685))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 3825606665) (lf 103363220307976) (lf 3825606665) (lf 3825606665)) (node (lf 1744981) (lf 129756465823826) (lf 1744981) (lf 1744981)) (lf 13872496543863466164280)) (node (node (lf 11745222791) (lf 117659958689846) (lf 11745222791) (lf 11745222791)) (node (lf 16443187349) (lf 114359142055956) (lf 16443187349) (lf 16443187349)) (lf 139103053717661) (lf 1007711)) (node (node (lf 14429642887) (lf 12818939916) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 101166210285606) (lf 138001260044443) (lf 138001260044443)) (lf 1117024664621465828) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 15570108511) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063694858) (lf 1044946171204288560) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 132507057856721) (lf 3539313))) (node (node (node (lf 1677860873) (lf 138548935098396) (lf 1677860873) (lf 1677860873)) (node (lf 26941189349415) (lf 8560280116893024223240) (lf 26941189349415) (lf 26941189349415)) (lf 12618104422856248573974) (lf 16712016057)) (node (node (lf 936828446616682632) (lf 8855392024062220468288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957911) (lf 8560036937906308562980) (lf 101717107957911) (lf 101717107957911)) (lf 942187) (lf 1958111)) (node (node (lf 10268893321) (lf 12819152934) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472891) (lf 8707800042780114944038) (lf 139101174472891) (lf 139101174472891)) (lf 16040943787) (lf 3244349)) (node (node (lf 1826971) (lf 76974940848136) (lf 1826971) (lf 1826971)) (node (lf 7315529741) (lf 111062620389426) (lf 7315529741) (lf 7315529741)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 101164465455116) (lf 62125695688721) (lf 62125695688721)) (lf 136353804877976) (lf 68727329235005)) (node (node (lf 14161436819) (lf 119860995244116) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 7674674287159932289060) (lf 66524816023607) (lf 66524816023607)) (lf 15906709733) (lf 1157563659344281792)) (node (node (lf 14698127515) (lf 114355585286192) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 127554758180906) (lf 1564847) (lf 1564847)) (lf 138554371817700) (lf 3539273)) (node (node (lf 12953329809) (lf 8117306057544056471560) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 8707800052675719594040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664576213) (lf 105562780467216))))) (node (node (node (node (node (lf 90117) (lf 131951059927056) (lf 90117) (lf 90117)) (node (lf 15302172804) (lf 6789149491433807593480) (lf 15302172804) (lf 15302172804)) (node (lf 925777) (lf 114361826410556) (lf 925777) (lf 925777)) (lf 16980582645)) (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678096) (lf 114358605185036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 51133398278219) (lf 114852565098911132447113276)) (node (node (lf 10182981044251920580612) (lf 138552693194836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120705081) (lf 7674692301558441803812) (lf 8120705081) (lf 8120705081)) (lf 16443547813) (lf 3285391)) (node (node (lf 14698373275) (lf 11946156082) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1044932977064558640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7584210991) (lf 3359055))) (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 1062924286098276360) (lf 3288653833) (lf 3288653833)) (node (lf 120410953392339) (lf 114362765934666) (lf 120410953392339) (lf 120410953392339)) (lf 16577880279)) (node (node (lf 85771571798148) (lf 2031736) (lf 85771571798148) (lf 85771571798148)) (node (lf 12685041829) (lf 936830091722620948) (lf 12685041829) (lf 12685041829)) (lf 6241869909) (lf 9445872513900345131228)) (node (node (lf 7822122132367603810436) (lf 860277697908342792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 67624059232307) (lf 8560280132286187012132) (lf 67624059232307) (lf 67624059232307)) (lf 15503777959) (lf 3440925)) (node (node (lf 103914654638221) (lf 13288333382) (lf 103914654638221) (lf 103914654638221)) (node (lf 126457663250566) (lf 13556596784) (lf 126457663250566) (lf 126457663250566)) (lf 62129722499121) (lf 3260771))) (node (node (node (lf 10134560903) (lf 8855220867485170778140) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965370923) (lf 111059801817096) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14832804051) (lf 129757942218856) (lf 14832804051) (lf 14832804051)) (lf 16712130793)) (node (node (lf 26939175837705) (lf 9150449853951027707962) (lf 26939175837705) (lf 26939175837705)) (node (lf 846777896962130068) (lf 134150351650836) (lf 846777896962130068) (lf 846777896962130068)) (lf 138553297895580) (lf 2105591)) (node (node (lf 18143619751945) (lf 9932890132) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 7305757421183091310630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136355549880548) (lf 3244337)) (node (node (lf 778267) (lf 16376389748) (lf 778267) (lf 778267)) (node (lf 128656686538890) (lf 1062963868517138480) (lf 128656686538890) (lf 128656686538890)) (lf 1085498367919587536) (lf 3342709))) (node (node (node (lf 684626317392527492) (lf 113261375242286) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 8559955859918876213260) (lf 131403384938639) (lf 131403384938639)) (lf 14430036119) (lf 16980599003)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 846766893926055972) (lf 135801968418983) (lf 135801968418983)) (lf 1925351) (lf 8658067569)) (node (node (lf 10268876937) (lf 12819185706) (lf 10268876937) (lf 10268876937)) (node (lf 16980123837) (lf 990885382684278826) (lf 16980123837) (lf 16980123837)) (lf 7584194667) (lf 3408193)) (node (node (lf 8191210140627507527822) (lf 6567707497755597504520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 134152364916786) (lf 114912858300615) (lf 114912858300615)) (lf 9224480056519836713138) (lf 3539327)))) (node (node (node (node (lf 1161938600137375748) (lf 95667712540696) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 8560036922513145774088) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107839694) (lf 129754989428796) (lf 16107839694) (lf 16107839694)) (lf 16980549861)) (node (node (lf 13624500363) (lf 119859653066816) (lf 13624500363) (lf 13624500363)) (node (lf 12550856883) (lf 129751768203276) (lf 12550856883) (lf 12550856883)) (lf 138003542139083) (lf 139105067180253)) (node (node (lf 117108257235091) (lf 136353804124246) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 111061680865316) (lf 12416639129) (lf 12416639129)) (lf 7047274567) (lf 3244301)) (node (node (lf 51129237020685) (lf 12348809272) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118368) (lf 909828284765110320) (lf 869299194305118368) (lf 869299194305118368)) (lf 16175194319) (lf 3227987))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 8560090965708674318344) (lf 7046750217) (lf 7046750217)) (node (lf 120410819158163) (lf 134153975529546) (lf 120410819158163) (lf 120410819158163)) (lf 16577650871)) (node (node (lf 5301985295) (lf 138555109113976) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 97866467393556) (lf 16443138213) (lf 16443138213)) (lf 6241820701) (lf 9335178535360133824700)) (node (node (lf 10268893331) (lf 74773166424072) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 846767993437683750) (lf 138001394393267) (lf 138001394393267)) (lf 7584161895) (lf 3178789)) (node (node (lf 121506572181645) (lf 13959422032) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436399625) (lf 15570108464) (lf 5436399625) (lf 5436399625)) (lf 111225898279995991998988336) (lf 3244397))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 127552476479496) (lf 129205167055019) (lf 129205167055019)) (lf 121510330785941) (lf 17249018101)) (node (node (lf 114908697059465) (lf 119859250413626) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675118133396) (lf 8707908119275567382548) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 778319) (lf 2056439)) (node (node (lf 10330428896601853558792) (lf 1062972117538930708) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 115459861659686) (lf 68723570860061) (lf 68723570860061)) (lf 7315742763) (lf 3326259)) (node (node (lf 1319063) (lf 1099008066416705644) (lf 1319063) (lf 1319063)) (node (lf 7315529803) (lf 1044956066809086000) (lf 7315529803) (lf 7315529803)) (lf 7852679251) (lf 3424633))) (node (node (node (lf 83572548509830) (lf 131953073193006) (lf 83572548509830) (lf 83572548509830)) (node (lf 1071961176664227982) (lf 846753699786522636) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076798001593970114710) (lf 16846250203)) (node (node (lf 10403094675) (lf 116562057658446) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 945846087204601892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 8657969217)) (node (node (lf 12416458905) (lf 105015708942384) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 103365502009386) (lf 532543) (lf 532543)) (lf 13429788193594314408036) (lf 3522881)) (node (node (lf 4362346521) (lf 8559955857719852957704) (lf 4362346521) (lf 4362346521)) (node (lf 114912858267791) (lf 114361557975096) (lf 114912858267791) (lf 114912858267791)) (lf 13724936103172250681428) (lf 85771570872336)))) (node (node (node (node (lf 1138823) (lf 116558433779736) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 93467615510536) (lf 126455515504774) (lf 126455515504774)) (node (lf 131955422773392) (lf 8560280145480326545468) (lf 131955422773392) (lf 131955422773392)) (lf 2023543)) (node (node (lf 9887580933094851559428) (lf 138551351017536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308986035) (lf 90169885884436) (lf 16308986035) (lf 16308986035)) (lf 120410684874907) (lf 141304224719069)) (node (node (lf 10537345173) (lf 138553095848026) (lf 10537345173) (lf 10537345173)) (node (lf 136901614297241) (lf 127554355527716) (lf 136901614297241) (lf 136901614297241)) (lf 16040927463) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 1062972119954849848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 12616958000) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040911055) (lf 3359063))) (node (node (node (lf 11074183301) (lf 9298239960631389061144) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 8117396129536604045320) (lf 3825508361) (lf 3825508361)) (node (lf 1089988771796639890) (lf 134154378182736) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13872528070710259515496)) (node (node (lf 13892722831) (lf 9150449851752004452406) (lf 13892722831) (lf 13892722831)) (node (lf 16443220153) (lf 8560136008302017871892) (lf 16443220153) (lf 16443220153)) (lf 139103053766869) (lf 1056879)) (node (node (lf 12282159251) (lf 14966390792) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 990883183661023270) (lf 102816351084699) (lf 102816351084699)) (lf 991337) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 14764728412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477237857751449608) (lf 1062958370958917680) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 132507192107217) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 116558702215196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344099466) (lf 8560226073697495678984) (lf 128655344099466) (lf 128655344099466)) (lf 134705007206549) (lf 17249018089)) (node (node (lf 114909770817673) (lf 9298276008120105762874) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 91270471270436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 942181) (lf 2023663)) (node (node (lf 101715094462613) (lf 11006631972) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423205656265465884) (lf 7674755353052736733222) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 15906726091) (lf 3359035)) (node (node (lf 1269911) (lf 630578717843881992) (lf 1269911) (lf 1269911)) (node (lf 7315480589) (lf 1099005860212703280) (lf 7315480589) (lf 7315480589)) (lf 16846332147) (lf 3539321))) (node (node (node (lf 5033271307) (lf 105565330604086) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 990868890009862156) (lf 7583703087) (lf 7583703087)) (lf 16711852185) (lf 2072701)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1098968476816900132) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 17249018097)) (node (node (lf 10537361555) (lf 778288) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 111062083518506) (lf 1581247) (lf 1581247)) (lf 1135039063399416036) (lf 3293511)) (node (node (lf 12953329821) (lf 6936714436824497684488) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 129754720993336) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028083) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (node (lf 3825524773) (lf 9127198728) (lf 3825524773) (lf 3825524773)) (node (lf 12470404365078758055954) (lf 120959567364166) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16712130803)) (node (node (lf 702640716170477700) (lf 131955623329876) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685090995) (lf 801722100888240148) (lf 12685090995) (lf 12685090995)) (lf 9224371956933029675162) (lf 139104664527069)) (node (node (lf 14295441557) (lf 105015306608690) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184537) (lf 8117504231320823922724) (lf 136902151184537) (lf 136902151184537)) (lf 16040911047) (lf 3424537)) (node (node (lf 121506572230797) (lf 1004423675799896124) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 990895278289027120) (lf 127008023109831) (lf 127008023109831)) (lf 1974385) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1277980) (lf 4764803079) (lf 4764803079)) (node (lf 7046897713) (lf 8117414143935113560072) (lf 7046897713) (lf 7046897713)) (node (lf 64327672045651) (lf 134154512400466) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710259417144)) (node (node (lf 13892706439) (lf 119858981978166) (lf 13892706439) (lf 13892706439)) (node (lf 12684927125) (lf 115458653700116) (lf 12684927125) (lf 12684927125)) (lf 138553297944788) (lf 974959)) (node (node (lf 14429905047) (lf 9396019212) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 7674674288259443916838) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1117024664621465828) (lf 3309867)) (node (node (lf 8117414157133615890572) (lf 15571083368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314800843) (lf 1062960569982206000) (lf 129207314800843) (lf 129207314800843)) (lf 141303419347153) (lf 3178869))) (node (node (node (lf 139273) (lf 9298239962830412316700) (lf 139273) (lf 139273)) (node (lf 91277957943850287122137102) (lf 8707908112678497615880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14430134471) (lf 9445854497302812360888)) (node (node (lf 936836693155233932) (lf 9150539929242110165056) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669491) (lf 8707610890496253411364) (lf 135802102669491) (lf 135802102669491)) (lf 1594336947366314084) (lf 1958079)) (node (node (lf 12416393367) (lf 11140849702) (lf 12416393367) (lf 12416393367)) (node (lf 12685107357) (lf 8560280133385698639910) (lf 12685107357) (lf 12685107357)) (lf 16846250187) (lf 3277117)) (node (node (lf 1237135) (lf 8117197971152999383048) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 114361155321906) (lf 7315628045) (lf 7315628045)) (lf 16577880243) (lf 3539325))) (node (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 103363488743436) (lf 4362477585) (lf 4362477585)) (lf 136353804877976) (lf 68726792364093)) (node (node (lf 7748434236364146507923) (lf 8855419056655101018196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 8117396144929766834212) (lf 3825655833) (lf 3825655833)) (lf 16443580645) (lf 3162371)) (node (node (lf 12550627475) (lf 127556167467056) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 129753781469226) (lf 1581121) (lf 1581121)) (lf 138554573168868) (lf 3162443)) (node (node (lf 864779649611399312) (lf 8560027915313891016712) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8781650092566125265038) (lf 8560280143281303289912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980549875) (lf 113259361976336))))) (node (node (node (node (node (lf 155653) (lf 136349106503696) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 6936723444023752441864) (lf 1368103) (lf 1368103)) (node (lf 663569) (lf 115461338054716) (lf 663569) (lf 663569)) (lf 16712114405)) (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 115458116829196) (lf 1466419) (lf 1466419)) (lf 121510733439179) (lf 114852675792886373586534460)) (node (node (lf 10182981046450943836164) (lf 9150666041026793046100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 8560136017098110894116) (lf 66524816023577) (lf 66524816023577)) (lf 1099008067021611172) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 14966734898) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288176160) (lf 1062947375842476080) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7449731119) (lf 3490127))) (node (node (node (lf 2483134469) (lf 9150449835259330035736) (lf 2483134469) (lf 2483134469)) (node (lf 7046832167) (lf 1098953083654111240) (lf 7046832167) (lf 7046832167)) (node (lf 133605092925651) (lf 120959835799626) (lf 133605092925651) (lf 133605092925651)) (lf 16577880247)) (node (node (lf 1171471) (lf 2064508) (lf 1171471) (lf 1171471)) (node (lf 12685041813) (lf 990873288056373268) (lf 12685041813) (lf 12685041813)) (lf 8389369947) (lf 9445872513900345131196)) (node (node (lf 3691192343) (lf 747672311309844488) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8707908128071660404772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870068535266164902) (lf 3490077)) (node (node (lf 121506840682637) (lf 14966898758) (lf 121506840682637) (lf 121506840682637)) (node (lf 126458200121478) (lf 13959299120) (lf 126458200121478) (lf 126458200121478)) (lf 62129454063665) (lf 3309923))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966160039946) (lf 114358336749576) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16443416787) (lf 134155988795496) (lf 16443416787) (lf 16443416787)) (lf 136905775456441)) (node (node (lf 82209907429036952849072136) (lf 113262180548666) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520901284) (lf 8560226080294565445652) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1826911) (lf 2105583)) (node (node (lf 31337759285257) (lf 14966489108) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 7674692302657953431590) (lf 1548349) (lf 1548349)) (lf 1925227) (lf 3162419)) (node (node (lf 778263) (lf 1044946171204460618) (lf 778263) (lf 778263)) (node (lf 128657491845258) (lf 1098992666072973360) (lf 128657491845258) (lf 128657491845258)) (lf 1153054011731837136) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 116559910174766) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 90169349013516) (lf 855780147877691534) (lf 855780147877691534)) (lf 16577650839) (lf 16980598971)) (node (node (lf 5570207763) (lf 9150666030031676768320) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 11006246948) (lf 135801968418967) (lf 135801968418967)) (lf 1990887) (lf 8658067521)) (node (node (lf 12416393365) (lf 11409285162) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472861) (lf 1044928579018031146) (lf 139101174472861) (lf 139101174472861)) (lf 8389501035) (lf 3440961)) (node (node (lf 1318945) (lf 6936642379230459625480) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 103366441533496) (lf 131405666967755) (lf 131405666967755)) (lf 2007157) (lf 83572547584016)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 8707610875103090622472) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027440272) (lf 134153036005436) (lf 14027440272) (lf 14027440272)) (lf 16980549845)) (node (node (lf 1155085) (lf 1572928) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 134149814779916) (lf 12282388627) (lf 12282388627)) (lf 121510733373595) (lf 139105067180221)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 114360215797796) (lf 16711622839) (lf 16711622839)) (lf 7047274535) (lf 3490065)) (node (node (lf 51131384569877) (lf 14966784056) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 936849882931986480) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194287) (lf 3277139))) (node (node (node (lf 11074084997) (lf 119856968712216) (lf 11074084997) (lf 11074084997)) (node (lf 3825606693) (lf 9002812823478508863496) (lf 3825606693) (lf 3825606693)) (node (lf 133605361377491) (lf 120960238452816) (lf 133605361377491) (lf 133605361377491)) (lf 9150697582724241866934)) (node (node (lf 9731956875) (lf 7822284274044454305838) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 101165002326036) (lf 16443138197) (lf 16443138197)) (lf 68725718556701) (lf 9445872510601273245884)) (node (node (lf 10268893319) (lf 860288693024784392) (lf 10268893319) (lf 10268893319)) (node (lf 103916399583387) (lf 11140464678) (lf 103916399583387) (lf 103916399583387)) (lf 8121098345) (lf 3227941)) (node (node (lf 121508719730837) (lf 14966980688) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047012361) (lf 15838576688) (lf 7047012361) (lf 7047012361)) (lf 111225898279995991730552880) (lf 3260781))) (node (node (node (lf 11208417415) (lf 8855301932278463594524) (lf 11208417415) (lf 11208417415)) (node (lf 102266259726474) (lf 129751499767816) (lf 102266259726474) (lf 102266259726474)) (lf 16443482325) (lf 16712114409)) (node (node (lf 88520417976457) (lf 131953878499386) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675520786580) (lf 747687701318516772) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1827035) (lf 2056431)) (node (node (lf 10330428900450345598984) (lf 105014366699556) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 127554489745446) (lf 68723839311901) (lf 68723839311901)) (lf 7181262891) (lf 3359031)) (node (node (lf 1319055) (lf 5460866824533992112136) (lf 1319055) (lf 1319055)) (node (lf 5436432397) (lf 1062970465587003440) (lf 5436432397) (lf 5436432397)) (lf 7852679219) (lf 3449251))) (node (node (node (lf 83572548509828) (lf 136351119769646) (lf 83572548509828) (lf 83572548509828)) (node (lf 8781505959233624260750) (lf 9395634188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16711868629) (lf 16846250171)) (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 990882084149395492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315726437) (lf 17249050873)) (node (node (lf 12416393353) (lf 122607894986800) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 7453331375972059414570) (lf 516155) (lf 516155)) (lf 139104396091627) (lf 3547567)) (node (node (lf 4362346513) (lf 6125057697579801018376) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 115461069619256) (lf 131405532717255) (lf 131405532717255)) (lf 13724918087124272316500) (lf 95667175669776)))) (node (node (node (node (lf 1204359) (lf 1245208) (lf 1204359) (lf 1204359)) (node (lf 126456052375686) (lf 801715503818473480) (lf 126456052375686) (lf 126456052375686)) (node (lf 16107839632) (lf 111063962566726) (lf 16107839632) (lf 16107839632)) (lf 8121147479)) (node (node (lf 86321394720907) (lf 1687630) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619585683) (lf 91269397528596) (lf 102816619585683) (lf 102816619585683)) (lf 138003407855771) (lf 141304224653533)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 129753378816036) (lf 12953526425) (lf 12953526425)) (lf 16577798375) (lf 3293461)) (node (node (lf 86322065875085) (lf 12819333180) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 891816085010481200) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 3178845))) (node (node (node (lf 738671712145571973) (lf 95667980976156) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7046897701) (lf 8560117987306438590472) (lf 7046897701) (lf 7046897701)) (node (lf 1089990970819895442) (lf 120960372670546) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 113643749955258445950943288)) (node (node (lf 11745222795) (lf 113261912113206) (lf 11745222795) (lf 11745222795)) (node (lf 12416491669) (lf 108861583835156) (lf 12416491669) (lf 12416491669)) (lf 121510733455517) (lf 1056863)) (node (node (lf 14429642899) (lf 1004384090159480844) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 1044926379994775590) (lf 138001260109995) (lf 138001260109995)) (lf 136905372803303) (lf 3162411)) (node (node (lf 8117414157133615939732) (lf 14967079004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6107553867) (lf 936859778536783920) (lf 6107553867) (lf 6107553867)) (lf 132507192074449) (lf 3457393))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 8560235080896750436360) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1098999269653364884) (lf 141303956185273)) (node (node (lf 720655664502898824) (lf 113262583201856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 7674593222366639472676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 876647) (lf 2023647)) (node (node (lf 10268893333) (lf 14966620196) (lf 10268893333) (lf 10268893333)) (node (lf 12953559227) (lf 8560199068592405823526) (lf 12953559227) (lf 12953559227)) (lf 15906726059) (lf 3506491)) (node (node (lf 1269903) (lf 6789032397843495747592) (lf 1269903) (lf 1269903)) (node (lf 7315628113) (lf 101167015591986) (lf 7315628113) (lf 7315628113)) (lf 16443662547) (lf 3187075))) (node (node (node (lf 5033287691) (lf 116560447045686) (lf 5033287691) (lf 5033287691)) (node (lf 35737416622097) (lf 1044912086343614476) (lf 35737416622097) (lf 35737416622097)) (lf 16644751572) (lf 68727329366109)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 97867541135396) (lf 4362543159) (lf 4362543159)) (lf 7315693605) (lf 17249018049)) (node (node (lf 10537361547) (lf 1826864) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 115460130095146) (lf 1564859) (lf 1564859)) (lf 131957302051044) (lf 3424585)) (node (node (lf 10805780625) (lf 90169080578056) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297862) (lf 134152767569976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641320661) (lf 136349106503696)))) (node (node (node (node (lf 872488965) (lf 9297942723055982067736) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 936823494652854280) (lf 2617548809) (lf 2617548809)) (node (lf 12470512451469814947858) (lf 127556637229126) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16712130791)) (node (node (lf 79174300680324) (lf 1753174) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416606373) (lf 846758097833033748) (lf 12416606373) (lf 12416606373)) (lf 9224371956933029609626) (lf 139104664527037)) (node (node (lf 10537312389) (lf 105015709261880) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780440) (lf 8560226089090658467876) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16040911015) (lf 3490073)) (node (node (lf 121508719730843) (lf 1062972120223285308) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393151111) (lf 1044938474622779440) (lf 118211393151111) (lf 118211393151111)) (lf 70926084186217) (lf 3514795))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (node (lf 7046832137) (lf 8560136001704948105224) (lf 7046832137) (lf 7046832137)) (node (lf 51132995624981) (lf 127558113624156) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710125199416)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (node (lf 16443220133) (lf 120956211920916) (lf 16443220133) (lf 16443220133)) (lf 121510666338460) (lf 974943)) (node (node (lf 7896026202252887867526) (lf 14966423564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 8560118003799113007142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131957033582820) (lf 3326251)) (node (node (lf 270359) (lf 15838576735) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 945870276460675120) (lf 120410416439435) (lf 120410416439435)) (lf 141303419314385) (lf 3228021))) (node (node (node (lf 204809) (lf 9298275991627431346204) (lf 204809) (lf 204809)) (node (lf 96218744414351) (lf 9003056017858387312648) (lf 96218744414351) (lf 96218744414351)) (lf 16577650899) (lf 8389615675)) (node (node (lf 936836693155233928) (lf 117660629778496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107859607) (lf 765702099828031524) (lf 101717107859607) (lf 101717107859607)) (lf 1892581) (lf 9445859000902036996286)) (node (node (lf 88520954912905) (lf 14966636582) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091067) (lf 9003056034351061729318) (lf 16980091067) (lf 16980091067)) (lf 16846250155) (lf 3326269)) (node (node (lf 1564823) (lf 8559919828922833928200) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 115460666966066) (lf 1695823) (lf 1695823)) (lf 16846315731) (lf 3359103))) (node (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 8560136003903971360780) (lf 7583834161) (lf 7583834161)) (lf 16644751512) (lf 114852675792889672658419772)) (node (node (lf 1220629) (lf 9150566961834990714964) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 8560118002699601379364) (lf 8120639543) (lf 8120639543)) (lf 15638241445) (lf 3187075)) (node (node (lf 14698111123) (lf 129757338239024) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 11945787440) (lf 35738222010417) (lf 35738222010417)) (lf 1957999) (lf 3244363)) (node (node (lf 1351717) (lf 8707601867903835865096) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 8707908139066776682552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (node (lf 3691372583) (lf 91268592222216) (lf 3691372583) (lf 3691372583)) (node (lf 7583965201) (lf 120958896275516) (lf 7583965201) (lf 7583965201)) (lf 16712114389)) (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (node (lf 1378164161762451474) (lf 120955675049996) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 138003542139091) (lf 139105067245805)) (node (node (lf 86321931657363) (lf 119861129461846) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639513) (lf 8707709969688055742500) (lf 8120639513) (lf 8120639513)) (lf 1892455) (lf 3326211)) (node (node (lf 1286173) (lf 1044932977064927282) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268019740704) (lf 846777889042399280) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175194347) (lf 3162451))) (node (node (node (lf 2483200005) (lf 113259898847256) (lf 2483200005) (lf 2483200005)) (node (lf 3825524745) (lf 97865662087176) (lf 3825524745) (lf 3825524745)) (node (lf 118211795902611) (lf 127556905664586) (lf 118211795902611) (lf 118211795902611)) (lf 16577781975)) (node (node (lf 3154255887) (lf 136355548954736) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 1044916484390125588) (lf 16443220147) (lf 16443220147)) (lf 6241869853) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 765686709819359240) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 9003056033251550101540) (lf 103916399648939) (lf 103916399648939)) (lf 1908841) (lf 3440927)) (node (node (lf 121508719763613) (lf 13556768842) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035945575865442438) (lf 14093533232) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 111225898279995991999184976) (lf 3342691))) (node (node (node (lf 13355786375) (lf 8855274910680699322396) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965346314) (lf 115457848393736) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 14295916693) (lf 134156257230956) (lf 14295916693) (lf 14295916693)) (lf 16712130745)) (node (node (lf 79724190736521) (lf 116560715481146) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520901268) (lf 8707800032884510294036) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 778331) (lf 2105567)) (node (node (lf 10330320810210796666888) (lf 1004413777510744084) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 8560136018197622521894) (lf 35738222026781) (lf 35738222026781)) (lf 7449976939) (lf 3227955)) (node (node (lf 86441664369572614215221262) (lf 1062972122370768988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212746) (lf 990907372917112880) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1153054011731804368) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 119858445107246) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 91268860657676) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804116164807) (lf 16846315739)) (node (node (lf 5570453523) (lf 9298239982621621616704) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 909817289648767012) (lf 135801968320663) (lf 135801968320663)) (lf 1990891) (lf 8658034801)) (node (node (lf 101715631349897) (lf 14966669354) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980091037) (lf 1062942977795948586) (lf 16980091037) (lf 16980091037)) (lf 8389533805) (lf 3473729)) (node (node (lf 2214830105) (lf 81372987424776) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 108863999754296) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867093) (lf 9297843639466133225488)))) (node (node (node (node (lf 1138821) (lf 102264782405656) (lf 1138821) (lf 1138821)) (node (lf 100067236438150) (lf 9002758780282980319240) (lf 100067236438150) (lf 100067236438150)) (node (lf 131955422773392) (lf 7674755365147364638780) (lf 131955422773392) (lf 131955422773392)) (lf 16443547861)) (node (node (lf 1946263563) (lf 131954281152576) (lf 1946263563) (lf 1946263563)) (node (lf 16308953267) (lf 8560280119092047478796) (lf 16308953267) (lf 16308953267)) (lf 138003542139035) (lf 139105067049149)) (node (node (lf 14295408787) (lf 131956025983066) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 115459727441956) (lf 106115288719513) (lf 106115288719513)) (lf 7986798663) (lf 3178773)) (node (node (lf 51131384569869) (lf 990893079467360312) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 1044936275599491120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943823) (lf 3293523))) (node (node (node (lf 10000375941) (lf 131951596797976) (lf 10000375941) (lf 10000375941)) (node (lf 3288637449) (lf 101164197019656) (lf 3288637449) (lf 3288637449)) (node (lf 1089990970954121427) (lf 127557308317776) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2039929)) (node (node (lf 9731956871) (lf 113261375242286) (lf 9731956871) (lf 9731956871)) (node (lf 12685090981) (lf 103364025614356) (lf 12685090981) (lf 12685090981)) (lf 8389369885) (lf 1056891)) (node (node (lf 12282175639) (lf 12818907144) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393259) (lf 909818389160394790) (lf 138001394393259) (lf 138001394393259)) (lf 8121098345) (lf 3260709)) (node (node (lf 121508719730829) (lf 14093639762) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094281) (lf 16375513136) (lf 7047094281) (lf 7047094281)) (lf 111225898279994892218925104) (lf 3285391))) (node (node (node (lf 13355901063) (lf 9150449837458353291292) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124075) (lf 134149546344456) (lf 128655344124075) (lf 128655344124075)) (lf 14832803989) (lf 136905641238713)) (node (node (lf 114908697043081) (lf 138550948364346) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 6789149506826970382372) (lf 1499191) (lf 1499191)) (lf 1827031) (lf 2056415)) (node (node (lf 10330428900450345582600) (lf 860288694903832612) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1423205656265465914) (lf 129753513033766) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 16040960235) (lf 3424567)) (node (node (lf 1564833) (lf 6051162634893771505672) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 1098999263142838320) (lf 7315628107) (lf 7315628107)) (lf 7718199347) (lf 3473785))) (node (node (node (lf 1138699) (lf 138550143057966) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 909804095509233676) (lf 4362477615) (lf 4362477615)) (lf 14430150809) (lf 16846119099)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1044925280483147812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852597349) (lf 17249050865)) (node (node (lf 6789122479188201341064) (lf 105015977410608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 7674692304856976687146) (lf 516151) (lf 516151)) (lf 139104396091621) (lf 3162439)) (node (node (lf 10805813401) (lf 738665108900970504) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 120958627840056) (lf 113813078204559) (lf 113813078204559)) (lf 13724936101522781798484) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 828737101985349640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 114362497499206) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 86321394720901) (lf 131955220676686) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 765693303735009300) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956933029675210) (lf 141304224653501)) (node (node (lf 10268876933) (lf 138554572243056) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 134151425392676) (lf 16711688377) (lf 16711688377)) (lf 15638257863) (lf 3326229)) (node (node (lf 121506572230805) (lf 12617244732) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839118407) (lf 936852081955274800) (lf 5839118407) (lf 5839118407)) (lf 16040714415) (lf 3293533))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (node (lf 7046733833) (lf 8707691939896383438856) (lf 7046733833) (lf 7046733833)) (node (lf 1089990970954113170) (lf 127557442535506) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 13872528070710259515448)) (node (node (lf 13892706443) (lf 116560447045686) (lf 13892706443) (lf 13892706443)) (node (lf 16443187365) (lf 111060607123476) (lf 16443187365) (lf 16443187365)) (lf 139103053766813) (lf 1007735)) (node (node (lf 12282159239) (lf 9395757068) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 97867675353126) (lf 138001260109979) (lf 138001260109979)) (lf 136905372803301) (lf 3244331)) (node (node (lf 8117414157133615939724) (lf 15570821224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6107521035) (lf 945866977925742640) (lf 6107521035) (lf 6107521035)) (lf 141303419347177) (lf 3482023))) (node (node (node (lf 1677860873) (lf 119857237147676) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 9002956938666584981512) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 17249018041)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 8117315080136474017828) (lf 101717107957927) (lf 101717107957927)) (lf 942183) (lf 2023615)) (node (node (lf 101715094462601) (lf 1062972118612672548) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115557187741) (lf 8117504232420335550502) (lf 106115557187741) (lf 106115557187741)) (lf 16040943819) (lf 3178813)) (node (node (lf 1564827) (lf 6936606350433440595976) (lf 1564827) (lf 1564827)) (node (lf 6241787917) (lf 108863597101106) (lf 6241787917) (lf 6241787917)) (lf 16443662515) (lf 3391869))) (node (node (node (lf 5033385995) (lf 1490998) (lf 5033385995) (lf 5033385995)) (node (lf 62126769446959) (lf 1062926485121531916) (lf 62126769446959) (lf 62126769446959)) (lf 14363033752) (lf 68727329366077)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 101166076067876) (lf 35737953558553) (lf 35737953558553)) (lf 7852564517) (lf 17248952513)) (node (node (lf 12550643867) (lf 122609103093808) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 120957688315946) (lf 1564855) (lf 1564855)) (lf 138554573168874) (lf 3457353)) (node (node (lf 12953329817) (lf 7674584199774221926408) (lf 12953329817) (lf 12953329817)) (node (lf 8191291231262545068174) (lf 8560226100085774745656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114419) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 7084369463003828371480) (lf 1409359877) (lf 1409359877)) (node (lf 7046750245) (lf 990866690986606600) (lf 7046750245) (lf 7046750245)) (node (lf 12470512453668838203410) (lf 129755660517446) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16712130775)) (node (node (lf 85771571798154) (lf 1785946) (lf 85771571798154) (lf 85771571798154)) (node (lf 12416606357) (lf 9932505108) (lf 12416606357) (lf 12416606357)) (lf 9224371956382669815962) (lf 139104664395965)) (node (node (lf 14295474325) (lf 105015977697340) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 8707800041680603316260) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3375389)) (node (node (lf 88521223348365) (lf 1099000917242314812) (lf 88521223348365) (lf 88521223348365)) (node (lf 126458200178887) (lf 1062952873400696880) (lf 126458200178887) (lf 126458200178887)) (lf 62129722695761) (lf 3162467))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (node (lf 7046897673) (lf 8707709954294892953608) (lf 7046897673) (lf 7046897673)) (node (lf 64327135158293) (lf 129757136912476) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554793)) (node (node (lf 7600842263877932630150) (lf 105565599039546) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220117) (lf 127553281785876) (lf 16443220117) (lf 16443220117)) (lf 1135028616763703452) (lf 115457138689183988937637950)) (node (node (lf 1253401) (lf 1044912086343999500) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 8707691956389057855526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136355080093924) (lf 3506479)) (node (node (lf 778273) (lf 15839518828) (lf 778273) (lf 778273)) (node (lf 128657491869899) (lf 990906273405468720) (lf 128657491869899) (lf 128657491869899)) (lf 9445818464107210014928) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 666609713886167052) (lf 131403384971431) (lf 131403384971431)) (lf 14430134423) (lf 16980599027)) (node (node (lf 936836693155217544) (lf 119859653066816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669479) (lf 801730896981262372) (lf 135802102669479) (lf 135802102669479)) (lf 1925349) (lf 2105473)) (node (node (lf 10805780629) (lf 990883183862710310) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021021) (lf 11408900138) (lf 139100906021021) (lf 139100906021021)) (lf 15772246187) (lf 3350935)) (node (node (lf 1564815) (lf 6272559592575707807752) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 120958225186866) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 3383707))) (node (node (node (lf 11476770955) (lf 116560715481146) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 108861046964236) (lf 7583703057) (lf 7583703057)) (lf 16644735128) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 8707691955289546227748) (lf 66524279136281) (lf 66524279136281)) (lf 16443613413) (lf 3219847)) (node (node (lf 12550627467) (lf 134153237332016) (lf 12550627467) (lf 12550627467)) (node (lf 96716463925156082222497824) (lf 945853783786012720) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7584211051) (lf 3260747)) (node (node (lf 160535408844804) (lf 9002749773083725561864) (lf 160535408844804) (lf 160535408844804)) (node (lf 1712209) (lf 108864268189756) (lf 1712209) (lf 1712209)) (lf 139104933028069) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p28802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3c747b58f6e1ed23bbc7b70eed1dd63e687748f5f1f643eb47a38fbe1e8a3c9c7df0f251e0e3ef87828ea71f7c3a9474d8fbe1d323d3c7af0f7d1d6e3d7875a8efb1f143be47598f8a1d623a1c7c50e851c2e3e2870a8f3f1f543cf46fb8faa1bea3c3c7d50f0d1afe3f186be8f4b1f8435f47a38fba1afa26dc7a309b51e863d084da8f3f1e7c26d47298f4e136a393c7a509b5071e39481c68e0f1c9c0e3400b8e0e002a382c70500151c06380800a8df71bec005432586da0c9222cc4c908b10f8626583e09a870dd46a1406d899a01b2696c3731a5934be1ba8d2e9a470c546914cdf8a46337a686c54d1a1935ce0fc8d0099c717846714cab89ea32aa214c4cd0851322e1bc8c8a98f70dd463d4c65896e3192133c37904cd09b61bc826c87fb13441fe4497899a125a1fbc4d107ed0fd626883f487f713441fd42eb86ee0baa177c37705dd0bc61bb82f086870dd41a1433d86ea0cf219dc37506750976041825c88d7133c23542e986ee0ba2176c37705d9317e1ba8c5e871b0dcc1c6438f86e60e3a1c5c3730715127e266849e8937133424d4499899a126224ec4cd093935c61898aa49adf140466d436583e60d92650c377194135b62c685c69ad7038c1438cf1020935a606e804904251c6e3e6871a84d3083c10a851d04d11cce3e687328e9f1f343a74d678b1a17026b2c1f501b9358e0bb81b09ac307cc1c84d5f8e2a1f026aec0491aaa084a6adc5210a32196a6acc56d0ade13a2131c6dd04c6078a6abc0510a460e9a32fc6650cbe0a626aac0b9016a0062552c3770c4204bc1764a73954a2e6c0c48a729aa7198c25b86a69aa30de40588c8a9a9f00b469b84dd0405353628c8ce1001a085261ac43f1869352e21f8c369a93060405681e29a8f13e429f4d4583ea05ba6a1c66506792a4e5878a93087a2c424f5c4cf08e927a628c853e93b716242c384e88f971f343e5481f860e0bf4181881e93af28f44ee818913d527364eb89db031a063c4e649db93d206244ed4d418a3214ea4ebc9e513ae062c51d48858d861b2c35148258bc23502410c825104120fe442883e9a8303e42194d3f8abe13a2442c891068e221219fc375067d22ce0e481d302dd1cf63af873c904b0c0417d88b29043208417a88249a7b34cc0f781d3036934ee07784349a7334d469bc045042934d6290851d0db934ce0f7816e9a6303bc2194d2f8cca0cfa65dc6ef197534b6378838e9a5700ac0b180689a530bbc097813700d1349e28b83a29a4b14641084d2386e607dc1b1838e86830dd41a04d2186ea19941a04d1f82ee06da68ec55f0116094a135c37904d5346e1b981f3071534661338d178b2a16442744d1580e2091a689ca8715160f3c5404d1187ae0f346124d0f87a230fa686c079048d342e64981028e2b1e6c38a4d0989ee1e1c3ea87bb060e17b238bc75f0e2d341e27184e50ce1341626f84e10ce131862918c609a0713e428c8cd49a0302c406d436586ca33fe378839099fb1b941c14cfb83f20e4267cc4f319ef00840ff4cf589ea152c0388cab048a33ce39a872a99e31d143874cef99aa1bb436e4ced8c8a195436e4ceb80f209123a2c7d50e89037e2b388a481b3037c0e680d881af07d405980d699d308bc1118ad299cf2b94672c21d1659338e07c843685a70dbc1694ce189fa080a66fc2d718c1337627e8cdb8062080a66cc0810781335e267857b003205cc0f147218fb21c8266ac66119a7197c2744cd183f2333e05880dc81472ba4598821d1439027e04f800f0145333604083c287270dcc37a83110725331e6188cc71845332e2ad83bf0cce13a2664c3730725331e1e98a8287f3134405e83f8998b02041e244298cce10a424d4cc398620f6c5414cc189f2154c2ba4cbf805e31e400c4cbd86ea19b465dc5870db932e626683750cde1b720ddc0b103f203520dcc1b9039206ea65bc17b003132d62c685c49967199436e4cb1835e0282657c6a10aed32b633a84410bdd32ae01281fe99530cb40f147ab8f8a1eaa653c1a3194b033404c4ca38cee17ba650c62b02760bb264fc59b081d1dee3bd87d50e5532760ae815103c5326e2db85b10db9326621f80e50209325e27b81fe992b0414649c72f0e271ebc3894c918c7e192436e4c8f829a18ec3e8c71d0f3a1f42646c58b0b89322e2c6826a99130dbc092861705aa18ec3a687df0f8d01b6331849a80d701b4006806a990f14e4642c6431907194c36e4c818a3231fe16e85c9809a08522e1c5c30d8a172263ec55f01160f0a63dc66d067931e607580e903c531de3a287d50f750fe62cb83f898eb0de42cb826a98e70de413446ad89a2165c1fe46ab8d561b043564c71825e0c2c0b74c6f89a20fe23b9c79b0ee531b635f85ad0fba1f7c3d8476f8faa1dea37ec6fd0edd1cd63ea87348f1b04c40f147718a9615245b947038e061e3237fc6ff0ee109961bc826498d71d1c39bc7c50e6d15ee09a8139003115de2bd84df0aed31a609b81330031319e096812b00310e461b9839098cb198c0bc849a98c7171427c85c698c3014410a4c5f86ae07cc1c8438586d60e1212ec25d049931762d285a317f9316e0e581d3036d31665f783d117d1315e0ba8179078931565f483d317e5314e0e681d5036d314636486c102ee0cfa627c40508021fea626c6c90d8e312e024804d03c5) (ReplayFast.packedGroup 6 0x26864d08e25125d268672f83ad134139961ba83791cc7157c04582549cc3138c1e14c9f8182327a72fc37706f239762918051042d396e2718013042d39662a98cc49caf019472ac0130135394e39881fe9ca3044c23f4e4f87c631f2726c0471a55392e2428cc49c93116c723c0470749391621c847e9c8711342614e418ce6130a71fc5d50c2138f61ba83771c7703e42f082989c73154c2b847418f5615aa002c003000a091c63582888d7f1d0435f4e378812037271ac37506f238c2719c37506f236c268ac3210a963452385c70b0e5938c603f824c9c5f116c6984e2d88b638ae28b83a49c53173c073841c9c4f07fc2f687a70e5d38961bb83791c4701141074cad881232b2710c36d0cba1e8a3b0c74d0ec1176e2ef85da9c3715542b843df81560f7a70bc6c30da61702707c1f70715380e0c1866f093537ee05680af003137d60ba817317fb018402f80188e1b1c341c3432582e219741924b078c520bc2094c61902520b52371c1f906e602c45fe86e318e60994362839119920d846fd46e38dc607e470c8df51bfa037a371c1f91c3237d437188a0947f2c1c51f822f173d1b8e0fc8e191bea02c45fe807f1c061b8c18a8cc907161b0c1aa825309c6137c2aa8e1b19b6350470b46e383f238644518bfd03f201fc0588e03102a38843718e23061208147074e2383f238646fa80b117fa01fc7018cc907161b0c1aa88a304a6138c26f8e1b19b635041838e149c4337f44524e1f8bca0b2a100c0a10402336a52dcbd114b608bc5924e1d84662bba70bce171c29386e01480451c2634da70cc3170dea332270bce17047608b45924e1795e208d45e84e159c2a385c57e822f171d385e11e823715c1385650b8a35046227c26facbfd00fe37d2709cc6900320a341764e0384d61b141c883551b5132fe03f8cbe9bff01fc05040df81be22826f3c2ff024a185c16a4bfd83f202c40dd8dff1ae637f41b98e030d861b1436386f50dee09ac709838b06aa228c68e8541008a385412984e3042a379c0e982ed051a00640308bfc9bcf078c09d8de708153856022800f010e078c034840b025e31841fe4bfd8aee2054450830701be14bc5fe4e139c061bd437b80b10d8a09ac36f8309062a081445188151c1e22f43eac5330fa938463ea88769c1f21dc29687d49c1b04ec2354c2582e606c207bcd130f7e3092079c0f701e6078a705c42308f9206e40d8567102d38261fe840a9c0f047c0d84e05836e347c0ba82529c0707e405881bb1bfe0e446648355062a0c24701826b008a34dc2718253001e01a2701c0b104be36a4700c00f002601a26ffcc7304ca1b142ca8cc9061234da6fac6f719f60d5412984e309be15546fa4dfd86c61aea6fdc3091bf309a46fbc00d002602826fac53f1acd37ce0bb835b036137c61ba817703c537be0bb83409bdb1b04334866d18c613a26f5c597017a0fea6f4c07f1b8f1554128454386be371a2a0c54109ba150a6f3c3a507f9046605c820904d5042e08581190031379601480989bc3165c6f047938aba094a3aac75503211e0e01580648ea31d4435f4459886e11521f0c7830f2611641f04de39aaa09aa6f0c0bd04d5377e0bb81b49bbb0fe468e8d289bb705f40f14dd98d821b1424e8dd783aa31ba3aac7250ea9375601c850d1975374e0ea849c9a5302f46944da38dca368c1c34dc186ea37026e8c02b19860062031ccc300c5373e0ea80dc9b9b1c6c3b283869b97137c1284dc9870a064c3928768852b082414a801899f71bdc67d4cd7812e335a67fc17302ea006235dc1f919fd116635d84589b8f05dc6904dc58d861b2c3544dc38c461b721efc58507bd3706334833f0bb7176c36e4dbf83e636f637b83909b771b141354db997520f445d14db78cda0d026dac171068e064a6d9c6cd068136c62aa824e8f1b133c3c64daf8dee171a6d6c7af0ec536ae0888107003136a6132826b0b22094a6d3c1db02dd36961c18da38e3a05326d0cc6905dd367e337849e9b3b081416a4d9b83ea03526ccc12f05d9365e3dc85aa9b2b04bc1774d93808a084a6c8c5190425363e0b6806a9b1b162c05985c718c633f41fd4d8b82f212726c4c52307491ace0f78115036516be0c1866f093916a62d786b30b51361e0f48d858dd60e12386c70d0ed1360e0588c729b0302c46a44d7f89f614fa6bec7b50b5935ee04080a09af31c940c94d778cc612723dcc76b0f711c7638e87689aeb330c0334d498b1a31ca694c59718e5346605880669a1f146469b4cfd8a2e14fa675c22b15dd33a639e872899cf07cc6644cc38082010c0f14cbb8e0a1c9a29dc4f90a751e960fb8cc8838f071c3d24cad8b160fea653c01300c5322627c8d40903f162c2df47e38b1a099a3f0c7530649098e1bc82628fbf0ddc69447dd86f234623eccce919cd1f5e2798cac8fab0bfc64447cd998630b23e2c4cd1a911efe1e98d0e8cc3198465d47b7903e20821b5c36b19f91e762a68cea8f371bdc2e24785804e325a3b6c029194d0e1e1b5838685ab0dbc16a425b86e2096a1c1c36b07050e061b5838086ff0dac1bf43df89960f7a3b5c76d0ed51d463b687508e831db43a041c78f3a071a392c79d0e491d7e3ce87848e1b1e74386471d8f3a1c72005c75f00151d763af875c8e631d7c398474b8ebe1d2a382c79b0e091e5e3cd87968f1f)) (q (ReplayFast.packedGroup 6 0xcfa3e5cb5d044629723d9c3e90815169e30b85a70c761f2c3d94f53816209927a8c6590a8109d613a886a9e9f14cc4534f4d816207c406e4f4b96160f4c5324f4980fe02727a3c1c903aa03527a2c3411bde05fc0504f43819e00a404e4f4183e206c279fc3e519993cf602383a29e77173407182889e7307c406a4f3781c60a1a79ac27b111d3cce04382509e63138426e82d71d46005414c4f01887e3c02743c5cf1d0d32560128c949a1700946854ded8d9a37b2741c4ef1d053a962798ea49a73389469c4f058a263c12659c37519653b1e0118ec69bb718ac6ed432586960c92717c4471c5d3cbe0168ce088a703f42294cad816632b2691c6f11a4531962668c649e5b07240ea80da933710fc4cd4f2b9c2a08b411d89fa848b01c42a582449e5312141e24f279b520932792c4fb0c9a27a2791c5130a2a1b7278ec4b51e393c8630b82d29e3f01fc03d8c729e3b108c78c4f1b802e004406881a501353c660bc849a9e0f1b4c36685e313b53c162a784f909d13bfe28d83a29df7012c0f14803880a100c4014e1d8472307611f8e1c982f07c405781e29483290460b83ad1839305e5208a450752292a520ca41183a0ebc60b4ef5861a084260ecc2f075e0eac60e492992b2087410c89289dbb134405981e29da307ac0a44e0d8a4633526edc4451c1936d62c784e899e7022424683c4993f01fc12949cb8d8a1b3435149c983ea1f145fe84cd1bb5271e37a8ed0933f07cc1c7499d83d236d24cdc0271e010a1e2e682869327134477f49819302252c499823d12e92606785895492fb140c66d496d8f0a33cc3ce4957875a24ca4a5c503005a080a4a4c60708ed251e27384e10af124d612c879c915701fc12846d588a6251233cc44f0979114e33c84530356133425e844f0cf1114e229893c8cf31b3c3638957126a3bd449a89570daa0b0433c89cb139219ec4cf4679915619d433c82bb133922ae4e386770576266a36ac93512ae1b6436385c113761b5416082b50cb6251c4c088ab12d9251e48b85a11396264c455c631115524d64ab8453126a25244a584d1099a33641e7894692af114c4ab8d6f1269255e16082bb0d9e1b1c35385010af215544ab4977823e027a4aec0e70b9e1ca24abc2bb03b21b3c1a089bb0d8e1b544b389b513320b0415482b51386196c3538985131a19e4190863111a5114e2298edb128a26ec4df845312ae3b742768ef1099a13444b3895d136201c42a5844f12ee0f6438487a9135a3c1425d84bd126619cc0c3801d0ad6327c04949778a961e7c2e785cb130a0ab44e1495787b626d2229c95708a608c44dd44539e0e2514229897707a625f2229c44f08a63bea78bc40b13593c562278f0492af3c1c4a289570bca113c77d4f138d421302788c0e70511255e78389451e223c4c4ab499f8576267a789c4531385255e4ab82c113953c461e989a89e1f061c25e452b8a561e7a786c55504a53b762258edc9aaf133c0b6847c92bb133c268850d0a1625746ab89a49e1708c44ba4f098056058477ec04500d13bee36386d51df63bf2783c9b507a226a2782c4cf02c611da781c4cd09a23362780c5cb1abe326277fc0cf08193bf62678476807b00f437d4efb82ca196c4f54ef9899e134476a4ef78b8e15c2735c4dd1cd5114e34d84cd08a612ea76bc1d103b2133425e8ed703613bd615d86a89de70b043524ef1899a1344777c08b0abe0f1a776c3670d493bae3e5863a9dd3133c2668ce29dcf133c23e4ee58206357e6af85ee9dc71aa415986a29dc335bc1664edf99c611526becd7d0ecd3b7626784cd01df03bc2184edb899a134476cc553077d3b5e26686a109753b5602383a09da719bc0c183409b7336e45364ed183ee0c6c6644d8980a23622767c35d1a5d32ce3778cb299e333c41444ecd8a7a14fc2c58cec9d97196429f4cab8a323a8a64acc9519553b263c787489d8f062464c4ec58cc6125a761c5550af13b062aa835d04a53afe2aa85749d7b189c2744ebb8aa60f0a75cc4e304253ade2af83c49d6b08f45794eb388fe3ab437986dc82d705ac0ad81e29d6312ec0bc84c29d5f05e424f4ead88fe187c23b4eab8ea20b52754c5290bd13a9e33985ee9d4b328c0c487c10e2a3262751c2d70429342e6858caa9d43182c3524e9f8c56383274ec4df09ba0f8c1d18e9b80260f0a010c02500422762743c0e705123a1c0ff4e99890a34ea3d1c7a30f8e18ea743c7450e5537260f48dc89d0b3a1c4a8400980120a224cac5530af126263b587d28f5b1e9c3d6472985121d2c39449638e8a1d5a49cce8712a20a744c482a31272265471a8e8512c53a5e33b837d11253a5600b801101393a4e009809c9caf00a472b4e918022005c04d4e8f830e027a745c4e11d153a3600b80a09d17139429f4e898c9a33f273cc4f91cf13a1e7438970994710fc2e58ca29d0f08644ac4e8592b20de41b9897104b20df44304e838c6217b2740c011002a01a2002c321000926860228e7092b325641bb83791a4a268273fc64d08fd39f6226847e9cf713e42dc85749cf316e429c4ce98a9a33a4686408f811e1bea73bc00d0405396e1ba837706f2093c72d824c9ceb138c2b849a193422562739c4dd09c615d2738c02b02c60192737c553199939b627f869b0c2139ae2718578934326844db4e69801a0272733c0cf0829) (ReplayFast.packedGroup 6 0x3b3c81cc1d305d940de01780a1002e048a783c44d08863c1a7dcc1cb1f7105261828148a06b15641275033802602e46d44f878b1a407a5aec58d1ead17d61ad829316b9169e7c385f50d8a169c7b38ff68b4f17d47fb83170b4d40c61478f32941328241178ad49f07146c7c1502f8a2614f2816c1170141405e34d85789fdb04240b7463d861618f241bc83504de20da1b5c1e9069a0dac4c490168e4b221c1da888a829303fc0f5834d095a0dac3b287690e361c940a445a78b4e17d47fb4fcd8c1a3f324b1c96306a13f5e66d8203005a0362799c2ed05d604dc1094e219e660cfa437c17f04a1169e4518f870b4e17d40e388a11fae37f443b858b112a132c4ed88690d8a07e41c88f6705e615f445286e11c4221bc14d901111023fb444e502b83b60372710c6e110ee185c2be8899202e1f1c7108355110140762c58ff29faf1b1480d8f869f73076c06d4f878bea3f5a437c6c506aa21bc7b6c1c9072121be366833f0526276a42fc13108e9169e2fa859b10d6169c7dc8f868b4f17d47b685f510da3e1c6fe86c51f0e3d9c179901d0bea15f4437885f0ace100c2d3485f84e6217a814c54f0ae5409e0bb835b1f5b0a2c19f41499f5a0522437c27310dd3bb636686c51dd9409615186a48eab12b4192834b02e21d52811c5130a7140861398868a03b3e1c2fa86c52039407e2a78574a03b166c435901b86123d9a436c27310d93e1e2fa8f869b6b164c6da501985260cfa80bc6e10bce18da80ac1771d9d404e15b86a4a0231b3436984250bfa178a807c02f024540362f084e8a0170d8c1c65001801a004c7e7c19b01413dee14782ec8feb0c2c6cc45f58bea1fd27b8c02900d11fd62c688a08beb17d47bd463d851e36622fad0010dc616347b8805d00d6402c0e385950a7a165c627841314a618f429987f50bea3f3a31ec58d1ee201740358597189e104c0e385950a7a294c23f823b062e28c231cc63d0d6218e2805c5910b2a071c274500986aa0e327b8cf71102d1fd63fa88a69e573cac11c8e14838f06f40e3858d1fed401e36286d30c0a0c6432d500590c2170a801c0bf03c5071e0e390018d8a3f427edc08304a1071e80081c71fb540060de858d10d13f7e437826f1125071e7ef8dfd038e22927ffc49f03a611aa7fec00d002607c40504ffb8886127a7f4c47d1fd211fa0e3c1bd0b1a071c7fb4ff99156094404180d49fef21a47edc26f1119071e0de81c71fb6228a7fac2310432282a7f9c40111293fc61a6883a9fdf100444341c7837a16347f581c69fdb081c32e81289fd709bc43441c7838e22327f4c4231d3d071e40a81bd0b1a3f7c2c58cfb0d8a3d9c2be81c69ad3364c6b441c79fb20d5418488950dc2132c434883b110221dc1b880ab03ce071a7f3c23d044608bc56c4fe5896e362a430c58b08191fbe20685c28fdb21843f7826f0fd9218613d827110c13f8e1458ca09fc304ec1784fdf837a16347eb4fdb8a6e3f6a7eec231139d3f6e3028fce9fb30d846df4fd78fe23f5613888689fa709c441a4fd1862a1e927b7cf6f1b513f3e36286d3062e196a3a8c3110cb518661aa829905910dbe6fe857682530dbc30c875102513f3625c86a69f9705b432d463b85f218ea7e4c28b1d9d3d965898b1d845e292a447c28b111e3b3a3a7c74f047a08c44fb488f83a60bc23f9c45b093d1d3e58e822f14a5169e37385a685ab1d3c16a42759eca1fcc13a888e90d73db4447826f10d52c261d68b08901720444058277102d3f1e7bb81e29f8b31e409e4fc38666078a7e0c0f503c53efe30b8125191d315662a8a789c17382c23f4fbd8a220e627ddc18302f610d23e8c14d0fa218da7d8c13b05dd169e29685a6837b06f47d88fae9f731b147dbc3171ecd3ec645082731f62165c4344fb189be13747d84fb583d20d341b54fb3881603627bfc6591efd3ec637185989f5f3dec4504ea18d9a1b1475041bd9142053e13f87f08297053c0de814a9f5b07040c84fab86c235820e3c1710cba071a7aacf870fe609c44354f359eaa3cd43f94fa9874602e41324fa79f2201447d2c5971dfd3e8e23f847d088611aa7d0c3270591317611d822115b12fe662e8bf90b422fda7cfc239044227b26d2c1eb1b49026603e80989f3b020404e4f9b808611aa7ccc47f1bb611f27cbcf8119853e560148f809f27060c1a14f9180a2084a7c7c9ed044a27ea7b7c0b51edd1d8637481eb0ec13e360f58f729eef07547bb82649597013c23183a4958f16846184ac5958a16942d18aca958b2b1c2d08ac4838f185c09281c69f1732040f14f89808a010c1784e55801a395204cc19901313e1e139827f0fd93e16139880a9eff19442824b25964a168c7bf4b25964a169458f4f8387d201441d14f8180fa06640504f7f8b422c72653c00f194d379e09d847c8ec3379c3b083829efb117c0f14f7b84fa22327bcc7c70fa61d343b582d5037a0e0a7bbc32d010e36a27bac32d04a53dce1c18eeb9dd61d927b8c27f0fc93dbe03f82648feb09fc3fa4f6d84fa09cc4304f5f9ebe3dae0ed80d49ed30eb460f4f6783f233227b2cf6504f209dc3f74f6590c20a043f64f63835e027a7b0c16305993d7e26f84dd0db63d1c06a8f5d9dba02c42cc463b8c2e18ea588cb11079e2c2a7adc29f03613d660238d269eaf165c2054f5584fe09f43f74b5d82ee))) (q (q (ReplayFast.packedGroup 6 0x28f42c685890da63e9c77a8fa290130c044044b3f861a1b3436286d3167e0bc414d86a497670a741784b3f95b60c7257fc51d04212bc64288347118928f67c78a3c8b5716ac83b4a7584562ca20b8c17114ea144c27e853c94eb426c0b890131a5a28346c3883f0da641cc2d38f6b1a8a0bb43dcc7b7171105c684d87b914ea41cc289853d037a1b3436286030d4a0d741a285270d463bb4696883f1ebe07d40b84a758f7215042d38c1c94b71b3436286a90d46183415f8dc88f7320fc53a87b90b4e3fd432c8a5a94eb3fd42d385410f7220fc52dc8a10a6229d420583e507a62ee23dcc5a70f72196452d47b99fea426c41f85410b4e288c5e883ad0f722eca56dc2a105e128de0fa80d501623fe2506c6cd0d8a0aac81249fd941a2bfc56d89fc941b28dc56d821b141928de51b821d167d2b6e119822715b5296e84d8af114b5404e36686c5055e404a578ca23046e2bc26c2cd8511192416299853112091ee61f48fb28b571ee42d54ff5907e0362696c1f906c634b27f3cc671a893e3e7f38ff51f1d27ee4fd831ca13b0c0c17e88729d1b08cc5004ad9859a03b41624a35859a27ee16b82ca93db2b6451a89fb13da08a44f84a35946a08d410d8a0a946b3a3451a4ad9a13a08fc113823315b1427684e8acf04562bf284ec237043a2cf284cc51d04253a3610f8a0297db2fd421f8bec9453172c2e68a2899d7279c527843f148d28f66758a21147a27ba675ce8d19d62b32746c237043a2cd260ece15183a2d1e510823513dd2c165d7843f174d2b460088e8c947b08dc10f8a00940b172c2f749f395a228f44f9821f14092b465a38b0504562b425a3c21d046e2d1a41fc5a7107d3d5e301853e97432e9450d83ab174120fe41f8f570b6a344e2c5899c8e432eb43908ba4907f42747ab85410c063bb4289853d1bee137c750835d193e06f427e883f0b2e3d4c10a830d08022e242058a1d04662ba241fd09d1eae15043018eed0a2614f4750835d068a1b1436686a3037a37f42cc80b3213e03447ab85130a7a1664059909d1d420d741a286c50d9a150430186a31dda06f427e84e10a4e37f432c8171213220fc689509f8a4e359432c81709eaf169c7ab4fa583063b3a7abd09d1eae421c2c590811dfe0d9c6fb4f57a13e3e946fe8f5710d53e9684f8dfd0db6290428d908903e23e92845c60d21153e964358df71f49427e84687b3210d427636d909b0b12162c2d885b3148242247fe8efea137425480f81bd2136102c846509ba12a407c0de909b07d2421a84dc1bd2119426641f9097861604bc6a250958a26424e27c853ca123110c8484489a0e60c642445091863a423e74f847ca11b2e945d583af1435422e301847e8fe70fb43f95089a056373c06e8edd2091421e50d8bab075a2e82842c5990ae9420e23f8475026211aa83fc60b20fd420636686c50d4a3a8483fc5fb13b541d623f84890c063bb27bec31d05363f82779c35d030920fe0b28155022620fa771ca3918120ebc6014d1391a6344a6e4c47f03ea1c7a07cc5e101f1361e36686c505763bca689c2c30d3e0b224cecff317492336305850489131b6c36c86d308ee12f42448f7d1ffd225e2be86d308ee3ec42d3888d1076225c45ec4031141225e5c687e111791c861e58ba28803100c2008896832741d45d24171894215f4446883b119a079c41d888102e21b4c06c902b011a064c4ce8dc9050a1c8437582ed0ec622f41bf41e79a26079a6bec6cd0d8a3b8a466c3ff10bf1f8445041939a2620ec440817103251f863758d7d1b0d1c7e42f816e8913074c23b84bd091211aa0c9cdc903261abc375871f0fc2233283ec35d068141ee5f583a917cd41e607984308b5b14b42d650778dd60e1a2d5c6eb0b553f361b386cd0d8a3f3283acbab07522e82838c4f90ae922f645e82f7105d03b60768122904315f43699071104136166c2883aa0e71b14369902d8c06196a6c2c347110121be6a1886f1a5d20fe0b7904d20592086689907305e6208481d883f1b0a2452838c7670f6a24543759070a0e70e1c37588a6a0e3100c2d550618db61b644698c790595344e0f581e9101121166898349069a2112689c8cf068e2162213c47f084e11f2469d0610531217614c82ca909321741a4834d1091217642e834711a51efe2ab83e5077d03de68980f70f7e0f6c614506f889e11fa836c11f0371238e37488e2a0d7418400c40f981f210d2834c1131a6540e61459039067d3ef601f8fbc80cb00a4032439d873a014a4b6c25912d93c462e68f109fff1b343698ffe91c71b844715067897211fa832c0f91d3d3d6e0bb8f5b067d418e27f8570a0c31b6c36c80f11f8122fe37483829097212c45f834b11c5417e36686c509661834353505d81660fda82dc6e911c13dce3748f72a0b302bc0294f8d8dd23e32811c4fb2045415e28d839e9ed7072c7b55055815e04dc029459989ba1662473c8e7109a0d2c460502b839640aa0f3c82303ce212a829c4f92045166626f8598a0a3155c1e1504f8166102a826c6db0db2412e03e807b03c540d60b68cc89f8f1b6c36c825f04c23f1a654c6db0db240d47ed8ca8a093012c1d14fcf80fa3f3a823c55904a1411606a80b110d53fb66338fed0031410e1518342a083045c08980a0a07f01f403d816903c540f60ca80a09b9f07246e7503b8516) (ReplayFast.packedGroup 6 0x1d7c39f4981930226ea1c0c6eb1b2e0e0254ec6f30b8d283628b853c940b03940718bdc933b3ac47a084c290b7062c0c78a9c90970d2442d4845908a212a2d4c5310b51266e83d8bf091a713dc4cd489b89e6328a44bc0231d49223e332907c91131b9c82d485f8b62414a41fc6251ef518f6312863c8beb19a42fa48098cc63f923f9c62b1f6115f62918f908a3b155c79f448989a23b32131c6cd0d8a144c52d883f0d4906f60238f9a82e3098c28e81711e5e20240fa815902c61fcc0de858b0b6a036c2d380ad0af906f6289853d037a122241fc60b1ead20e62388473104a1f8658288988afb4144390448984c605c4797815902c61fcc0fa85130a4e1224696857d0a8214f4301847108e6137c7508eed059220941a28b05107e0ffc44d88890fc220e241fc6db1e5a3d7406d47f382e2017c03081f50a26122436980c7209a20fc2c68ff91b2a234c3f9853e907f15043f9c6030fe520262d3848904c6147484586cd0d8a1a944478d2d1dda0d14293857d107e0ffc2da888d10be202241fc897211620fc36d8fb91e5a3b744ce48978912098c0b8851d211620fc69681cb01a6344c36286cd21161a8c352835d068a3bb47408f2f0a26149c369853d09c2281403480450fbe0a6444b844f059128167978e010d9a1b1484586a506ba138474085130da600ac164829905de364c2cb90510b5514765028171167e056424482630da6147450682ed0d9a1b1436c8d390b4e34066be8baa8a3b2cfc0b88159140a374428e85a716bb35f459a821b15dd14760b8805f03ea14746c98b5d1a0137460b8805f00c207d436d86d9018e41340f180191bea2b426bec22916592cfe24490730b4e098c69686cd0d8a1b4c845847f08fa1a8c2218b890f6e3ec474f8b218a3a3e9a2f0c0291f71098e52d8a05091241cc0b8852d1a5a1b6c36c86d31642032c069826302b2058c02f81e3119a2cfc07a8cc71afa17844e4843508de338a663c3e91dfd098e36686d90d8a1b4c7008e810f6e11fc23e903b1f6204ec7e6851d1f4e364c131846b08460612590ca5b140a122483981710a5a153c69686d31642058c4668b3f198e16242c5856f1e7a40346bed0830c1a1152663c48902e234b45028b2102b207d42a786db198e3cb406d8edd01624212663c48902e214b46968a051642058c59f805f00c205640fa80c7209a41aa59fc2c30d3a0b22590ca5b20e6169c36987b708fa3ec428e8fa70325296e2d8909491a7138430582cd05920d744694a058912223a466c6a10d360b32447c5a7171121d610f8b2890530c0418188288b57331c2d583d907962a02432cbf317d60f6453c47f3a0d60b22244c48920fe1fca410c0cf0b851fce3f986cd0d8a2084352829b1dda404c6be84890cb221d418c886508ed21d64668f0690cb05c418c8e010912162c82886591042404c6be85891e7a11b425e8fff085a23344ed47f382e21b3436288210d4a05b4244858d02e23fe43f94821891216cc0b885b10b12162c79e85a703251f0e1e48ba2891305c40b6908b091235f43e186cd0d8a1a942cb81711ff21fcc32c829b0b26163c80986d31efe208422185e309d120862cb86cd0d8a1a941b1886b016605c423b88210326034c1f2907490431b34369845b0bc636d23f9c3630da63d7a3e1c17102da1f0c0b8860d0c06122423d8dfd0c0617ec305831d0276345c7fc8b3e8f871f0c24485990d9a1b14352836310d640bc0b885951ef91f0e05886cd0d8a122435281710db61b643e181f502ae0c2c0f18d391eed1f0e0b886cd0d8a1224352835d0162404c36c8e011b5234e41868541119a05c414d8f8e8ebb21d410388648e671ccc3b245ab95160f346144595808e3bfa244c4890c16407a244c171091214b60168bb8891305c47fa859502da380484a854f0ac20bcc2be857509ba13ac27081bd0b3212247e6905f078a14b41ff8dfd03ce22842d5888c8a5b1b3436286a7089e0b2c2218fcd087202cc0b88ff902da19cc82e80471c8e01a4236801b0a5a0dec0fc830911a60c7c580834f0eb61d7439787c303fe1ecc5908a05164d1ece2988f4e8a5b1b4c18e888f111a20846c288a10a5a2e72244c1710d9a1b147fa86a70b2a153c2ba8599016606f4270816d1c02425452d86db0db211fc23b830d0fe6034c3d983e509123d6c46990610596065c6e847f381661b3479680db03e212f43f9819286ff053438e837ea003146c1f68f3c9ff3011484c4ff582e216542a7857509ba364c84a836310d63e5e5728bab043e2cb27c7c16d0d9a1b643628d39061a11fc23e90111a2d16562a78575037a05c42ca85971e7a42547bec40b03253d7e7be847c9deb129c47c4b2b96562ea26e4c43f15093406680909896032d04580821f181130765868b49043e30ba582cb05153d29d653a8b9c977314041014b2b953e11045d748b184de09f44584a7595c6087c5954a5b82e205b4845883f82e2033436d86d9005201a466186cd0d8a20fc80086a6907f05c40148069019a1b6c36c8f9682e32ee441f81711b0e41cc60e8a5b1a5a162c2c486db0db2169c7a38f6b14ea07d40f19049210d29d683986d31f4611f47d38fb10f6e2e3c53a8a16977305c42c68bb906162bfc41f8c1d2026361c51e4bb9907e05c45dc8d878b6a036260ec5b301b12ee60b8883f1fea16cc7b58d7d2026)) (q (ReplayFast.packedGroup 6 0x1324476845d085a430e26284010dde3b164ed89210db923ae21184b31d8920b61ff90c121451c8e67b84c70e4623ac47c846f08da20b42b4891091d71c8c67b84cb218623ac237846d104e15a447950c387fe18c406b8723214618c43918cf7098a1b1436686db0b164304236873f137143062c58564a17f10b46da472389920ffc06b84cb11da1c8c63780b3216b10143ff47238992132c476858b2179051e391871b00ba051a852c3c91365428e1fa8c6f08b60e6c0ea849f194b199c33584e88853162c63740d7885218c406b83d507ae24ec4de80811d7639642a98921098a428a06bc0d7136510a6264842911ee429426389070776035c67b86311382131423a8c8313723e6c1f689b31242194c85a8ca48853429426384c9120e0eec06b8cf70c620ffc64184050ffe10a42748517137110a627284291c8e373a85ac6670db9429626484cb11d915a602e8568991f02cc1fd4569860e323a06bc0d70ad2320e26584c911da100c2028909195a1ffa2b4c0d70c62132c26284c90ad2122c24690a511da0fbc1f684050ffe248464190b4a17b100c48450b599ee26e2641c5171596078c0fa847d1f36320a852c4e307760e7a2b4c0d7098e132448340d799ee18c426384c507fe42d406b90a5198a0efc1e280851372248449d856921760fec3868403080a0f644878801137a07c464d868b098142ee26390b98b1642de201890ea14b035c85a8cfd81120f12647c6bd037e071435a8c8e8f1f1b4c1f6846a8e1b118c1f781e28acb100c47f40d78e1a1e3c38689c10c6233dc2428565135e10fc4a18921137210e424590b5098a0ffc1de856919fa00ac01789310756200c4d180d707da320c23f4cfd8ad215ec235851707da320c29c478f8996100c478470d8aca10e4246848b090a42d467b8631138226e44d7843f12861c3449084c50b163acc0af81630f1a24c41f787278756268a386c921098a333449d85690e19159624590b519ee18c426289b912421594666893b0ad21004386c3d9193626f22b4c515216d15964e084850916123485289af08321e3c2e58cf7137212cc23690b50c62100c38685390ae2245c28389bd0ad21594393470d89161234852892119ee26e4236846f216a18c41ff858b21721b0c67e870d1f4542e62c584c51e461b7485bc62309d1429667b84cb098a23ac852861f1372248420186530dba162c47f50a5899623ac23f81311242101485287fca16b42c41dd90b389962252858c4c7113d42be22d8443090a3ca4273842ea15b0ea44d150ab8aa613a2854c4cb098e01e42a683b8a14f132444e50a38aea15e42c586ef0cc61b74850c6231d7933de1d483af134624c48508cf712a542860238973207e08ec4c5503f82da38be01680688c6318c44e04cf7846225ca652c43b088226bc71789428897112c69d4419898e13242e584188c6333dc4dc83a913460ebc4988631127625cc118895307b214044de463189ba391c22d89af0c623cf40238921194a0194059809503e2335a318c16302da11c42378943131610fc3188900994b00a426e8f3d008e2b2c49084df098a32944d9903f019a4284825801902fa0f2466289a6994b00a426e8f3d008e2b2c49084df098e13141ff8ca5207e02cc06690a118de25cc825858b0b4a00640be890ea07f00a404d903f1cad42860668edc994b00a466283ef0102123465281e299ef13e44de83d907aa0f2c49d89b3134e020426f8ccd1c9626bc662848d21461e4439884fd12a613ac3c28943214233dc49850a583ea3b72851c5cb1242131c2648421083203840728439128600bc0d580190136048c096815f1db942860b18029089e06ac7408122a13f01ec0408c6e8837131c26480e50835426e378838ca13319dc279856a84b702ac12d5095805a011403350858be617fc6da507d86ee188436e4eb781163ada83dc1311392359283bc4090162322c82dc05120b541d61b386aaa0e714dc29a84e8a0d7187c32d5061838e318a625cc4b042d417e5b88b79075a284a584c9f516122c4a82dc523074540462c68c8b2022099a829c4e309be14fa713c4f71c4d3e2e7c58c8aa077004c05a82151915404e63e9013078517662ee85d90db94096197879293a308644e85013816a31ca808c0b504a540366938517209201446454ff58a3208527f2c65919f910762e985d10db90a1e2e680e7050e3b2420e4341998a19b42af83409f9b043408e8d549f631bcc65a4fa7921a0d244644f9b8c3a186c2744f918dea0c5c67341ed8de6356430d85f30cb503160f680c49f1f0c642a04f7d86263652386c1db07f5031638680c49ef710a41e24f778dea3d9a38ec71d20ed3d7e0f88f410d4206ca7aec02b00d237d464e446988d2013c1d24b5d86b637ba43acb5d10e93d6e1cf90571eaf147c36e473f9e4614e2088cd8904d6165c82b41078222041c1bc8d5503c605d46d546e780323554022826a8d7f31146a58abe8b5b08641168b3c8b0b347413643df8dce16b212dc58507be1cfc12d437189960dc42c286bf04b53d3e097816e9927324c0804f3f89ca14e2783c4e5209139d626e8e749dd7019c020804707f521d65c7887515c13b361d2804b18dd3a9602380669ba33bac1c34d978ab60efa6bec5510ae5344e25c86aa99471b3436085c0967f1b3436085c48ebf14dc29a8cd48e7f) (ReplayFast.packedGroup 6 0x167e36087c70f921d343d7867d0acb0d141a6834910ae232c6289027050a3c8445d446781ae179435e81bf0d6a167c2d1846686d7070c06b84c70c962442182c305098e0ffc0e186c30d8a035c2ea84c9120e0fc427386c9098a10142018801121e02cc3798c6f078a022438681f50aca11fa182c1c30d82035c2ea83051e32126c2b281d509ce1b243258c830d22418c37b83ff08ea11fc31e907b080a1af43fe8805100e1fac3fb836b0ff115962fe80d6860b035c22681c301ae1a4c35c81bf0d6a13242b284c3217a243447b85e50de61bdc48588dd0bea3e9c33f87db0ed622fc18282f9105618f445c463187ea0fbc63745658386035c2ea86c50d821b0c26283ff07e20fbc637848d07db1a4c364864b07da130a1f8c46907f50fb638681ef08fd070e06b83ed214e070c2b284e107e218c4226882c87e3035c0e183ed098e0fc406b81c3089a035c2b283ed218217442eb84c5083a32e41bb89591cca246448d88c7116e0c84168891c8acb429c1ff87230aca36d485183bb09d2189c6e98e408acb0fb406b81c3089a0ffc27f84fb103e1592391c1c307da18c606b84c707e3113447c41c3a14e0fb406b84c707fe070c47c83f10c620e6c2fe895f12c118c626383ed038623e406b85fd0386131c39183ff1b6a18c41fd47239c92035a1f8c1c3098e0fb447c80d70bfa23d46da81c3098e0ffc39141c3a14e0ffc1f881c308b621421f8d0a70f1e07541f88dd30d96117424d478fa14e035c1ff8e410f1e1b2c36685d301ae257c4c7478f9906131406b90a70f1e0ffc720895e8f1f175424d81d303ae1e3c20e45698a6615a248ec91d0566247a1b5c2f906d526462e985d51e3126260c1866f067d0fb61f690a68cff12a433f43f38a2e391a1f6c3f307da131c3184635932226e2233c387131218d21f9c3f307fe0fb46e9846707ea0eec31381df098a035c20e80d71c9213a2233c6cb08ce0fba6e9c0b303be076c26283ff0dba374c1cd80d707fe329427f84fb0b7e200a6e9c46b09220fd21f9c3ed01ae0fcc4c383ed07e6035c2c58dd293230ebc49849878c9a33da1f6c3ff01ae261c32683ed07ee375c1fd4987930e0ffc720843901ae11fc09883ed07ee0fec3c785d5090a257c64143ed81ae261c4c883ff08b6118477b83ed0eaa070c34d89bc9def198c06b84c507fe31bc4c786dd0d36075c24d4c83990626ca762c2ff0fa126464c383ff01ae3b141dd89910c8219346eb898f09fe3bda6ebc3ed19ed26467628dd7130e3b1421c80d7098a0ffc1fd8461131e13fc4c88610931f320c490898e9d8b0ffc637875511ea162c81489bc99070f544de498f898a1b7424589b2930f0ffc4c3898f07fe035c641845b07f636d4724c4fb19ed391627d86109c83164c1cd83fa9baf035c2c583ed1ba7408c67bd0ad1371320e21c898f190611fc49080d7131e131c1ff81310f1e0fec1cd895f08c2131436e855b09d213ec67b4c8381ae131c1ff864d19060fec1cd895f19ef16fc85b4c838c0a36d24c7c0d7131e17dc06b85d5098a3914098878f1323248420e498f87fe261e85d8c6e92c3100c646890e92bf13fc85548f581ae13fc3aa89bc9193329436e8c6f0c460eec27447558796269a256c17d00310fbe0ea83ef093d051e3af86dc81af0ffc06b84cb098e051c47784ad0e4731bc318c0b3080a2002256c147098e132c85c88ee88d3076c235440783aa127a0a3c14701ae11a42568631080e42fc641440781ae051c23484ad0b16164c36d8723087213241ff845b1c9211dc48484070ffe07d484444ad89920ffc63783f50166116c85a446988d2051c06b863107fe12b485180d70d9a3abc1ff81470386162c3918439098605c440144ad87fe13244868663093e07542018c6f0b162422234c1470e4610e406b8631037e13241ff8469032212b423a847711920c6447a86d30d9a164c2c58db51d5e127c48485e310aa074c0ea8407050a0fdc3ff87551c8e03f46a248f598de0fd40ea80bb093e0e9436586c10a2e196a256c0d707fe18c40a390a30c621c8c0a383ff19ee035c25684690d9a3abc21c8e4088d30ffc3188cf701ae1c8c0a384ad0ce610e4234845b085a23166da83f488d313241ff846907ea41742c587ff080e2422234c4c908ea11dc4128d7111720c646c484690a2e261c4c882d112c111a623b8475063239242349069098512b621c81bf099216bc4dc81c310a2116c6c4851708ea11dc4648e4908d2329432183191efa41a424e88b31172215407e84ad0eaa263c168895e90a30fd41fb86cd1ba5070e24b84990d9a375a0a3c72301ae33dc31889c10996132447690c511ea179c479861f038626e40a38497093232940e9851708d5051e4e08cf70992132c4768723218a23d42f388f3038626e4238882701ae10b426585af118a051c4288d8b0cd641cc2004147895a051a0e1c4cb099223b44e08723218a23d42f388f3218e10b424381c29b3f276c75941c389961324476861f0c62131420086f31d89051e07f81468323060c6cf4147838606fc0e2834b028e0642863c4cb13821c8c86288f50bce23cc21c80d719ee18c426184011d5e26e429a8ca4a18b132c26488ed0e46035c1ff88090cc6431424f81d503ae05f4863907b189d431e26588510872209c07f89a712860f34091802f1275431626586310cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x942070c3d917b60f4c5ec866707ca0f7420b8bd7007e144400e8aab00462f84201898507b62f7c03886550b7a2df4413873b0ee61c141cc80e1140a115c24287be8cab01c41ec8bdb07a62f6433383e507ba105c5eb803f0a220074555802317c2100c4c283db17be2df4413873b0ee61c141cc80e1140a115c2428221086e15045ea86550bb11efe2ec84368ccf0f645ed841717ae199c1e98bd918fa2da4038803f003a2aac0118be1080626141ed8bdf16fa209c39d85410e0a281424282210f7e365c6768bd48ccf0f4c5ec8c7d16d201c401f801d1556008c5f083d917b6100c4c283db17be16d45be88270e761c14502848504420efc6cb8bd519da414a20bcbe107b22f6c201898507a62f6474e83e30a2e349c665801320a2321420b401d97c2199c00e4709810a0f9c1e04093904e2df200ecb3707b22f6c201898507b62f7c1e98bd9003a122c0a38c8507b62f7c1e98bd9166e0074242848b116a0f645ed8403130a024c791841796fa086429f84fd15e9051e2da83e50815024e36185bd028e102a00ec8b507b22f6c1ed8bdf07a62f6400e80930d8616f420583e3082e2f7474c863f89ca138429c4417882e420a049c01d07a62f6475b8b6907b62f7c45a84bd035a12ec1ec8bdb0f7e100c4c288bb01261b746cb814787c6420a049c5610d961a941608b7d15ea096467a401d87b62f7c45a84bd035a12ec2b086ed003a1b2c31f86a4803b0f4c5ec83db17be261420188b507b22f6c3df84bb0dda22ec5ee8eb716d2152c03884bd030e1b742ad86891b2e0f145f183e307ce004c27985cb17ae051c28884150f3e03047ae8709144e007404948bb8bb23a62333c66717c1216e24681970979199e1e98bd907b62f7c4c2840307b22f6c42d8a270a3222d445d86670ac213f457a8f7f04662f5245dc53f09fa2bd41178b7c8ccf14f42de85b50cce156c2af907d11730854692804918e5199e2da85bd0a323e6c27481470dba199c25d485b8a32216c45784df19e522d61ed844f17bd22be022802b1b263bf403380b11939216e01580451e12343c0348aa50a7d1e16006800f1cc20e8a047c0e500461e1464a808f0e5521462428434905b13ec5f1482b8c423df20a3c6ed0b6a051a413c2590489207e2738434900307dc81a47fb899e370a3fcc5db05311fde270857086530ca414c47eb86ce1f6e0f881b48fab2564491822312991f4e0e9833e8fa31bdc1c647c98cd240623e3c1f91c311e3e37b8f668eab2bfc69285c68e4f0c243f947238436087450b470d9d1a2ca2217c487085d1af637086bc8e172fb455646bd840e1f5235cce6b0a7d1ad607c8e9e8297052c0f58dcc87ab0f5c1ea8a8a8cff2c341e68b0a8cfb310c1ec8c2e8c6f1b4c7fc82ee8c6b154c1e246339f8a078a318c6cb08d517f601281ff0e16024a2f2c30111c9167e27184df0a7115962be87f282670ddc0998fc1098b188417644ad8d9a0cfa24dccff0361107e4ed85c0880725c44ac8403044624ba201c97112b2100c797821912a1100e4b88959044a26da1f8c64d1afd0fb61858d9486d7216c52f818d14d50bfe0198ce085a716e42bb42bf81ca10fc0e2c5cb083d05f60be80fa83871bdc2e041bf8afa02f482d41838a2e0e7a06bc181095901660c1836b0992132c0e188ed01ae179435e81bf038a1ad41ff905b08b60afc226846f08da209c47980590c6a01543e882f305fe1fcc45a40598996131c4778e0320b63d6428b8ca50a72126c24b8dcf201a1fec4578e6300b2249c492825912550afe0c1836b01ae3a240e18183099618d479e84e5099223b4230836b098e23bc06b82bf0c22198c86142bf8306070c265905b099223b406b865108e21fcc4c5882705f622d20c1c4cb03860fc406b82bf07da0dac26488ed08de11c43088d2311aa23cc26388ef0bca1af40df81c50d6a33dc29386330f8e1d342018f73068a2bc40c18d2f1f920a1416988b48807070c26584c711de198c1b584c911da0be445a862b21850fc60e184cb099223b406b85e50d7a06fc0e286b5104e0fc4479847f1bb61c9c76288b487e3261c06b43ed8996132447684c711de174c2ea85d108d6074c24d844d0bee420a15fc4cb0386131c47782bf096a12dc1b584c911da035c262840311e224841f684e70cd618442388d9e87db070c1f68ccd0eaa0fc21f6c3ed07e315e44de43ed87b224ea15fc0d70386132c26388ef132205e41b583f119060fb42718565057e06dc0f88c4e8acb06e434e857887e3035c0e184cb098e23bc4c8817906d6132c0e184c711de035c64190a507da138c66689a687db32944af849c86d7035c27d84dd038633dc79e8634860b183c27441c381ae070c1b583050d8a1b041ff83ed088a1134318849b19060eec0ea84ff214e390427443ed81ae070c325830507fe0fb4377861109fe13ec2e143ed81ae070c325836b060a13141ff85650d263ac430888f5090a11d436286c307da0fc22b2c36b0386035c1ff8dd9190613fc3488e3888cf07e41c5436b898e0dac23386370606237a233c36b0386131c2cf856512261bc437788df08ce243a2b2c36b0bfa1f4c3b587c70e9a070c36084c7037e071431b88df0aca22fa31bc1c3098e1bdc85b459f86d617f40e180d70bca1ae426381c50d6a42dc37786f71226167c46f45fd81ae179435e86b50c6d) (ReplayFast.packedGroup 6 0x362422d84551d02380417e8d2918c221e459081bf1df2337c182813b06f2078c23f86e3059617940ce81850966123c2d2c6f90db90c1606982cb195e169214bc27d1b12116c82d806b008e01a40158c6110f22c8429181bf05fa0de477c846d0766235c2ff80d303e231bc3048297061a0c1426146098ca2192c20e895f11c917fe6c4845b20b6318409d887905fa34a45908523037e0de477c81e30c120a5c32885fe8c1311b475886ed19de0c1436e868b1efd0ece0fc839284972534630824b061a253482d827f008e3624630813b05fa0de477c8b2110f201a4015845b049611b469483b30bff192c36e86050aba209a1d9c3b3047608b458943b38e1623fa182c6ed0bfe41aa14bca9304621afa125c94d1b12116c82d827f00d6011c034802b1c02318443c82fd1a522c8429181bf06f23be423f83b304961b8c2f281c9060a0a5c19a84e90dba1be430484550d2a1412182c24b06f23b3c37c86dd204a19a418282ca8bcb04ec1bc81e311a20cb419c82cb0dba422c37c43b3929a362413f806b008e01a40158c61027621e417e80550bca0bb4179891520b60e5437183b307fe37721d9c88911c220bc29983b303d61de43bb876b0f9e0e0c31c83451c3d179613f806b05fa1b8c4a68c6105ae09fc40288310bca201e5f8823115ed20164a68c6105ae09fc470882f0a660c045f8427f85fa253482d8d291b12318409d8879037e0de477c816d02d236640f180f5010e2ff479a846f08e205b470788f7130e09fc48a89170bce0a9c2998c4484ff09fc4028807054e14c42f38c44930f23fc13f87fc929b0bf40238de11dfe09ac058894d00d525861f18eba85fb0bf40358f550fda254637b8800925f176421a49278b8a171c490c5171a8d232614582f0914f10242e148798a3e18ac72342fd808e0bf4034802d12422322436c68d1cd50bf643489270afa0bf448747c78d863d9a17ec2730f8e249c03089210afa14cc4a6820309ba0c5472387f310f20bf41038b3c8f8f249c3e388a70f8e21b2493c047125e10241d184e31daa04c406780cb123a01840fa89210afa25442e086c90dde249c3c649518a5a25360b685ac925f24842be816d0b8614b42d6492b8166102406d4927939233fc1df8925898203da490c7c70a82145c7ac891d0a7e102463186f71fed237e04483c6917f147c30f8e468f8f237c3e380d31c3221aa2d6c5ad18ba22fa46fc7c708123b54238804700d200b47ac88c98afa237a3e3cef9008e1f1c379891d0b8e318c2e285171eb2391c059877308e2154c7b88e0101b6073c46483c4923f124422a47c78f8e21aa48ec58b0b29246e2a785510db9243e487886a9233412c801491181ea006246ec8dd0721243e79a890b8b4e1efa47bc6f105ae402a47ac58d117523ce3618cc891cf345c274855518e523461708fc29097153c2aa8d82908f1814282434791ce0d1c423834d11a10d1e1a3884a91e340941c486dc91df05e433848ed839a1b1463948e5964a08b45fc48d98baa10d22d2c8d90b4a2b1a46ccc2f0b46310a458cde118f919f633e8a88915b22c4456827311b120b62aa882c91bf237c56982251625237e1188219169923760e6826a91ab0d8468d48c7816602b41e148278a46209c63048bf8b5a2b3c1128afc91771bbc2e345ad846216b245acf1f0141214636186d30b8d00261908009048d20b6786824f010609aa413c83f09d11f9634d90628f7f02c413547738166162c2048c6e8e77155464f45ffa10a17fc6774667825e172232ac5a70b81131602d805d0fc90f763158fe0828f121407c40e1856e0aac650403781e61214221907910a2117c2738036803b0f4c5ec83d917b6038404280890806261400e8a27028e078c0ac8e00828f034c0b48ca6803b00740a383ad17ad051e1ec8bdb07a62f6400e808f028d0b9e281820281c300740708147966e08945be40e1803a0f4c5ec83d917b6100c0478bd7075a289c022803f028e2bd401690951dfa038406589c8828f08c45be40e198ce3bf2049c1e305da034c0b3806a807f0f1420b8eb8806f33cc0f1401d87a62f641ec8bdb007e2cdc5f080930a322df400e80130116084c2d38c72803b2f841e98bd907b22f6c1ed8bdf0806261400e8037028e0384642817d8ab6122c1e240e1a0a6150420483c2803b2f8400e803f166e0f4c5ec83d917b6023c1ed8bdf012614642018985011a084c10a8417090a122c24680e11d3e0b9c640817d03c600640698035028e13f467689e885cf2df4201898507ba034c0f182e70b4e1b742de8c850a810f767b58d45098a11f2047c3e320b500de1ee803f166e00dc1e98bd907b62f7c1ec8bdb17c2007428c8aab080626141088417090a122c2068bdd07ca0eec20a85bd0dba122429f84fd105a2bd421f808e891314dc7cd44179d6e34a41e043dd807e2cdc02683d317b22f8428c840301c20f041e284df0ab6414c24484c481c30f4c5ec83db17be0f645ed8be1003a00fc59b85191556100c4c28481090a122c5028bdd081a0f9420a85bd0dba0b7c83e8bd50a7e13f44168af5087e172c0e28d091a15024e1f3840d009214640588212807f0074555802307b22f6c1ed8bdf07a62f64070808507ce1c241e18c7d090a138c5b48a05209201c45eb803f0e0a1cec04940e1840a199c0708b6907a62f642af808b18ea)) (q (ReplayFast.packedGroup 6 0x2eb2635c3a514813176092837e98a3181c1644c2b809e3bea5fcccff03652fb6045855f04a12f9e0bb835f0fb52f8e72c83c50ab61aa25efc1ef116606c25eec0bb00310a1e1b38179096e0a1a5ecc0971e812f566fb80d4955b025404b8c66820712d40bc8aac800f15f41fc905a80030004003810296d300bc59b4b3d8cc61a9231dc6e90c760be430b8f78966f01f481e4b258da61b1432d46498a3213ec3248c91083a2c5e2ae84e8962b146429e451b8a363d5a340c34d1f6a36b43404b0f8bba121c21b472981c61734394437f83d60dfa57ec6cd0b8d1ebe0eb87ae861f07dc187472384321c8a494cfc715f910be2ee842e8fab24a43ea432981ea0ca2585c025192d25e637b8cb480b301644bc49ab80b226aa57ec559195104a626481288ec312ac77a42f785ee1d8231dc6e90c752bd63868acd959a2b8411389ee95e302cc6374ac7879e2922556c1ef022a06d2002c5cf000a3a1a552c1cb071d02a605480c48d5f0f7423d468582360b22307c33b0392183c19e46838dd20312340c6850d5e1a0a1f0c6cb0d860d54340833e872f0e5c1f04a9391623d4a539c45b1b1129ae19f833b0aba22aa52fc0b31c6d295e320864b0db928b62d985bb083928a62c68636940b187429249b788e612ea4cfc6f30cb2171a3e1cba50f862ea2336c6690cda41ca4c8ca29145a173c52b498f86d629ca4c3c49f0932198c261494d827618ac7d14917863a0abc67d457189f215c248aca39075a302238ec1eb0e3a3b42488c3ad17cd23fe81282c491ef16e484348f38dda40b2472c6f5071a0a8c141470d8e461c32470c6cd0d4d22be31082ee86af0d5c4cf48a78d961a9a444cc3d15120f446134875988e30ac1e98a8c906305c42e0482f8dee339a413c35b1bbd20162778f008ef3173c3bc47ef881610543e9c0b307f91f3e0c884bc8f5f076436e42eb8c420baa3bcc0e700eb0c841448c6b1a1900f603a803c8843132426384208eef1bd41c6477585160bac17486cb0fa51dae15e82c103711d8e36586a48e8716b443a473382e20ff2385c60d0d550c3e18786ad064e0e2a14bc357052d1ade16f82148d5b07dc187812f11e60bb2340c1c9071d18e61b1909a8c1f1b041c845e5839a35222d2c6f106b23db4697451f83a6072c0da43b18b160fd2182cc3d14920eb460d42fd817a1ab214bcc511ac10a1e0f7811303690a0e188862105da072c1c9427b89ba139429a841e848318841758d5b1e6507960b9810d036906766308de082cf3e8416640939fc6377200dc2fd033a24742d283791df2059c143905b18c221e404986dd0dee17942de8ddd1fc60bf42d28167050e067448e905b052e09041bc8ef918c221e404986dd0de60e5402a86df0dee08c42f285bd13d213ac0df827b1bba1fc479680470a3e0c14034801b12560794116859b04ae337c19f834503fe1cb43a1828307061d943ba83b08bf307bc6f845e584f6229c3f84241833a247414381bf20b617e417e83791df2318443c80930dba1bcc29386f70dde169428f8297040a011c02a85e5060a24ac0f88815114620ec44688a5060e3ed439982408bcb01ac2f286098fe209ee13d888c8127318443c891d0a3e157404945f985fa0674143905b052e059c45385c3212a023c2f1cf4b16290a1e0b382fd033a37846a88f590fdd059e17e819d123a147c1bc8ef9008e059c2aa88bf0de61b740498de1105a0a1c1d14093923a147c2d283791df2024a28fc7e3092306fc6394093837e148c630813b0922094c6f683350672024a0b3c2fd033a247477c816709c6147c2919011050f32cc73541678a5a0bf42d2819d123a0de477c8f3d1a8e378405e8d2918c2155416788790276124412985f9064e0cb419782ed03c6059c15982870bc62c4a143c231162e2bd422b845b1d662c3c21c8286852f378463088791a5202f42d280471ee200a414b45e3845a08c40ce8ef9123a0bf479e8de118c221e469485550b4a02f42488253196604ec2b0859b06f2095c02385f9068a0c9c196832f05da078c45786dd03ca059c36f806b00d2030400d82b308b63acc2f1845509d2128427581ff0e5a1d0c14183830ec6205445188a50f5e3e3435b86808bf30bf479e8d290aaa378463088790b4a02f40ce849104a617e42ffc5551fc6094a2fccf3d1bc2337c023816d1b1e3dc483b8f2d1bda0cfa2f2c1f70dee0c3c66445a59b12378476a419d833a150428b8e4705fa3d646f08d0f117e02f46948a0d0922137c129830d1fc51246023800f1c020a5e1828ea4833b0bf414b819c860b0de40fa80610f1a05b404389111b310a5e023802d1d4a02c414b8de11dfe09aa14bc379008e00b40348ea5016204440fa878d20b6318469488790616021c709427f8dba1244497424b8d2a1a2c36e419d929a416c13f82fd1a52148c0df824b052e11fc0ce85a50aaa0c142fc90628b4b01ac0238f7108fe113470082fd1a5216941f1855f0bca3cb47bd45e58c1e34fa2d2c47f089a03da182c4ff11cd06764a6905b04fe01ac0238f7104960a5c23f8d8908b601a40158e811c02318443c8b21037e0bf41bc8ef908aa0c140ce8c6f1ae600fc0be84b30b4906766c48ca120b604ec43c8d2906f23be406981e311a228d41bc819d030a12cc24786dd0dc61be2182c04704fe01a4015894d20b601ac125829708fe) (ReplayFast.packedGroup 6 0x25d465c84ba966f16346c08dcf12661cea58fc0d1166d0a560588379012e05dc80a8945052a30ac2bd8c67163d396616685f70aba26ea724c41d0bb60b2a70fc4f90aaa387a720c8f50af12cde01789eb166e30aa71cc4ff202d38de27f8dad0af1389e0f7878c9b5b15bc37789bf0d0e36b270fc57306f2097c28c85391c3b3e6c36a4df18d2210726f6c84b0ae9377e693825b02ee37da6ecc4630741375e73582169ba731fc10989451bed37360fa80da994f329c6e1c15902d2078a268c55109a137062fb8b249b6726b404e4dad8fd613a2029c37703e2025c04a80cf019231a40298da799fe078a5accca516b1367e4d680189aff1a344c04d75839e077c06d4d619eee1e3c2a04d578d861b4c2e24d39830a078a58fc0f102792c6e45782ef0a2a14e256dcb1b04322c7a327c64f0a7e0c7428a8ada9a6b05c41b44b3b95f22e3410c8b3a95ab08841168ad49a171bdc7e84cef9b2a20ac28a853e96b3156c1e34b578672094a58fcb59168a19ec5ab4b1b963e2c6c33d8b02996f329424e4c7786ea19b4266415d82fe32da0a8c02f02a205744d68c77013606544024ced930a37da661ca6d174a0f345d14595832616548464cbf8812323265ec1ef00be37d40f180ad018e36ac0d94cb3839a369a64ec377025e078a64dced301f1326608481171aa932460fa80b103c5321e6478eea880f0eec335840707f93216185906887c30a2c1aa83e0849309240bf8db318e531e62dc8a5d89f22832516c1fd145a08bc1188a5c98ef26b40178dab0135312e26689c3198d30ae026804903c5305e19981e289232c84248857c968f06540f14b17957a2aec21d8ac295e719941ac86a68267034c065812f062635c40f189c9026623446fa8087030923c62c686f706e607e467d878f0162354447881e3136231fc0e184dd09c61fac346857891e336043c78cfb0b1a1bdc1b9832d010e23c478682531ace19148294a57810e078a3a8c6210ea128b65798bd3046e28924f5c0d11279174e1b98283131a176c58b45d18c2227ac2e885d30b6a16f426649eb9e7e18420e8c1d11939270e0e88c2a80c70744031464983a2192228dc1d10a3526fe0e88a2c9377074452b491983a2246248dc1d1123509fe0e8827e925f074449745f983a217e2125c1d1049523c60e888f091a30744468463383a218ca4dac1d1190905ae0e8816a8ff307443fc403783a200da099c1d102651cfe0e8873e820f074408349b183a23e2a4d6c1d1209517660e885d8883b074420e49a983a23d6a4ccc1d11895264e0e88d74931b074483e498583a2305a4c0c1d11e4525d60e88cb292ab074475945db83a2176a4a2c1d11be124f60e88cbe81e70744079493383a23702402c1d1198519860e886608fd7074469a46dd83a234e236cc1d119d91b560e88cee8d9f074464846c783a2326a2f6c1d1197913460e88c86899f074463c44cd83a21b720f1c1d103c5114e1798e1d1e562d1a12dc1d118560e8a0f0c0451b210766103825a83a3076436c86c709a207440f089550816114c79785c088a70744499893d099a251401186d51386114c4da8ed7088626c426787c10e2a3b1c64c8999030e3582267c1d1099a114c4da89331dae10e40ec84d1081616e44dd84cf0daa270c4c285ed1d0618bc6ab898c899f0744268840b0daa270c27784f30fd626ea266c1d908a63c544da41e183a2134420681d1126624f401286d5138613dc402898508a626d426680c103fe17f439781870f4e12f426084391d4d07460e889ad09a210020e8c1e1135226b40e883cd127907464c089ad03b2114c4da86d90d8e074426889750b8e133c4c68cc91fde0df43678998930326b40f089a9079626fa0f0cf03135a07840e884d101b6313a4b3c4e509c214f2288c5110f3d24ce4c981d88dab114c4da844d0da92016039807112cd1b564f5898083b324cc0ec8955045e25d2367c1af1ac107660ec898d126608e44ba42d18b9a0b4479b8c771d0507660ec8d7f0daa26ec15a86cf0d8e0abc15b8d0b137e266435289c309da19dc22989b5099a130425d818708863c044d841d99afe1b5415a82af1ade07440ec81b11376342c49e89990312114c4da84cd1dae130422684430ce6270c40289b09aff13f466d82af03a219640f086c707220354773830b12ea1b640f08d4d04d61fb2655c045195535ce00b82529ac3114c4da84cd1e2534fe00682129a17251400f8932800b0c840024cd9804a389a267c16d099e196423e496793523bc44b349eb8c9a27aa552c029013a2696009806692af139c270857488a7255c22984d113520f2478b49579db62a92229c45309a213344ab83bf1351114e1e483cf08a626b43f5c5b9137d114e1e883c912ae128436c86c70b8226ec268893d135a103406789331e162554229850103b215e43f584cf09a237dc1d083ad1349255e4ab8cd9079226b266cccd90aa626a2684c00d1d25255e66c855313520f4449e8cd90b7226ec27184cf09a20e7c20689a5019e255a4c2c5cb0b9a26c4774898499b32a944df83cf13512a9626684d119b226fc1ed893c923f122c48f43e186120f8481c82ed0d822a9267bc16d171133d66b48ffd042517de30285f709d132a60f586e91f7d32761b986f70bb132562e684f30cee152c2f787bb0e6a1d140044c8385320a6c7694c7587b6))) (q (q (ReplayFast.packedGroup 6 0x184219bc33701ea0a620c0c18102fe19c2532c0d719f919fe33f8a6495f7412412d819901a928ce5198bfb046e2bea1ebcbb117950f261eb83c91501133e2678122a27b0cc41b481791a091fd614587f4a277114c70a4bb1943e0eb45d8513989d244de3138524a26b127424f8443086544ce1ba8298a25f16347fc4f4582da1d0a4a8c06112a244bc6e14b8b9f3631da597cae7165e086c5c54b3195d22cc410d8b8c8d7313e435c4bb380623d121d3c7f305de368402780810ee60e9a48bcbb3122d2fae5f58a2f075e2fc2898cbb305dd372e00680131b96080a4a6c94d08f9448e77e9122a25f017c6fa8e2182ba0da246fc6c30d921f7c77e8d93025e32744e484e311bd0936710824ca25b13742728610878f022406b83c6a25732446b451299e9a33d2893c19b20e944961b4829b1f25448e7008c69210944860238f70968700ec01c8b42a23f0f0c2d549498aba1332120c30d222d03861868e8901c20aac6b8830d1292090288ec6430de6446e71a8c77136a157464f41d9876a076288cd11114f5445e379827b1c2e170432d85870bed445619a8f5c9bb3270c6ec81e2a22718ac09d82ef053a0f723c2ce9d0f0a080a888c3d31801443e1cf83a11cef137473b510d967a130a885c3bf22160f02126c24f049a442e26f800f040544261bb813b0c56078c19c84cc982f0ddc09d8c171941441e83490caa20b0a8c15782eca20714543165101a2020b341658333136144066d4832713620b2286fc1f521be351287fc08704a609440bd858d0dcd43f681d824e973b1bbc35249999b9e08144ac81f11e9a26625cacb9d172a0eb450c50fb818e033465687731c8e335c6bd50f98ada15bc66a90aca1ef1bbc0b885c6a1eb10e44aa50f388ae2ebc5be845b1d922e9a878c2ed21da1b0c3698c62a1df176c83950ed9f8e0bb26cccfc71b31410e27c8578a047410c1b441d186e6074420e84549eeb076c640826a9b53021c7ba48e58dea0abc6708cc906aa239400781cd1a9a36a2808c2532022146481d41dd883a408a0b7c1cf03ba05ba628cc5106d143ae04382529d6707c40cc8097130a3aca874c9e9160d439e29a8c770daa0da27cacf951b9d35fe27c90530a7e35fc2bc50e588c60ff2871c08107f943860aa90ca933314644cc50df822e3fb286ec91b0ae9436e27c853b1cea1a5c346873ea1b32da485b502785160da22f6c375099a17b48134ec99e223b2471450d78cd20d0a75ccc671d713f1606380cd005237d404a8fc48c471bbc31184cc98a30a6c1a142e182760b8462884768ae7246c2b950d59ab6196c3108216a1a703cc21b4cd7812a335a868ce3b08a93e4e3378f92a19f246c33850cd8dde1702865c9ad01413de60098f78a193118423e46238a360e943118d58a18f32846c450c58af611f2418c6ef1061430e0e781df01a92bf63608afc8ea31bd43a850c193860e9285fcc2b041d42f685b89ad030942ee0f881b2a173169c37c84cc9ffb1a3c7fe50b781a203240f1425d9e720d6c12e50b58ada1bbc2b7868d215b3f1c26650ab861a17dc32d426786f2099c63980492095429602482149d4f004c75350a393860e82844c0971d654216177829b05e13cfe0cc80971e7d41f6310830d11e541ee376898ca0f318ac23e505d9eba0c72825c7eb042940f626687eb1f8e085281cca7f15120eb44ec503585be1332816c1fb063a0b740f150278cd213a2753c00d1d4d3af63fd8ebca0333ab422a845d08f9109680c8423084a19c2811c5d908a94066539845d148216ec2665017806222d27dac4e31f6940360188f48a01711dc376906aa00703cc2194ffd8d3213327fdcead09993fde0d381fa9fdf0cb40cc83689fc7146c1d14fe1957e279c1d68ab49fa3140475f4fc78c5218942744fc598ce078a7e1cca501ae12727e0c25309ce0a627dfc55b09993e862af8d1d0bee3e827dac4e70c593e9e26f8c9e9f1b110461f4f8b8bee15444dd4f7d8d1a3d72416c82d04cd3dee2aa84e89ef3005c09e4f73865a021c7864f6d8d1a1a5c2664f5d8c8e195c2664ecf91563b1626f8cda8c93338401984fd13d2353428c8f5b0c921bcc310898d1d9e0b1c63b855d194a177c3384d1981a23b120e3c02d0406071c6f1826b002a34627adc9e9061a35327abc5011ea7212c2bc4f4b8b1a2ee4007852d1ade140442585791b063d1c6978f0c9e7f0de46338c90993307340ed8c9902dd3b3e66a8ece8b23164468b85f504a53c8e0e781df01b93c86845847f084e043c22a4f19923615e278bc8f30aed3c560f781b09e271b2436d85c09abf357c0824f0b98863da45264cd399a615e2781cf9b0cb53bfe0aa815f03c5245648a8bfe9df731bc82d8a409b770e2c1c681cd1b753be648d824b0af13bde7a38f409deb31f42d54ef19d9e1b2c4794eeb80fe29ac1264ee983aa07347e681b09dcf140470d4edb8b1a08144ac856d11ea1bbc71b82c70bb613a4290820b12ea1fe235bc5210d6d195637786549daf08144ac85db05c6246c2744ed18982130c6528ffa9d9f180c37686a49d8b00c4058820512b2336c26e84df038e3c7c6c180a104a63acc02689449bdb14046f64eb982f6078a759c21519fe31a40f14ea7802a1b9a74cd05304a53a4e0ea81cd03693a3623084cc9d131b2c360865a9d0f06940cd81e2966f02c459b88e69ccb) (ReplayFast.packedGroup 6 0x4ec836828b1a710c9e700802d18d2245c3ef429b80a6053414d8e171bce421214dc053029a14b43a1847d05360f72093c5c31cd6049a0a4c1491119049e6d785c315fa053470081270482364c77e8d81109600a41298f2d1f59090602985c30a5a05344068c1d08fa0f741458ff3195a1b940f888451601049e0a6885100a6448c0148fb9210a364c2e1884b1b023804129832721e20acc18f8377024e32b47f988a30a6630ba093cafd0036362487a90f280a7014c0b8814d0c420ddc0298661048214d429b8e1c80a7090429a8537029a18843798645197e17842da898d1996195465285ed00a63604058855d193e0972029c14d048217842da865500a6049c3798645197e14d429b898d194a332c1bb8d91001a02bc09b8ce104ba42dc5b4864d1469097679c8924824f1bcc29a86210a6e17b44c683b306ee439c09382131b02157464f825c824f07c41bb8013015e04dc75980d480a719542f086f3029a09043228cbf0a6e14d42da898d19960ffc1d986211aa2014c652865905de1fcc7b58cdd13fa049c7ef864d0d6208b47cf46b197ca19dc5fa40538de616d429a8537076618841bb830d21ce0bbc0f88afb00a63daa32ac14d0de609042f085b5131a14d429b86211c0217b432a81e10f26360232acd51029a178412086f30c8a32fc29a85370b6a263465280cf1e5e332c1ff83b3061a1fcc0938c55045a08845694127965e049c39245e18de6053412086450a6a32d42f080d919ea09040a685e12056196445745e1829a090432286f30b8a32d43108e011ff2196417785e11b41191629b86210de60ddc78c4241829a41f4120461383e20dec0648c5286f703540f1809719fd09060a68241029a18843798377123639ac85542f7815e004c0068947185603540508179219d053617b814d111a33ec478836306e3228c40a8877114a1af443442079fe6028a055c8a310ee229444a88691102185c37080ab040e19741b842f78de63edc17b4301890e12ea17bc14d111907ae09c8cd6829b053417b852705ea205443b81eb11450bde0a6837b063a0bdc37782f5060209bc32a88691b0235441c38e151772003c7608bb9002215bc6a88f4b05523b6a1c3ce010dba19947864301971e14cc45141eb80ba32a20a6c2f705ea0c040a681eb0b6a0e1c13788690ebe0de44da438792d60dfe3af89b483d7053418082f70dde07ac137865510d215bc2b683791aa238dc78141eb829a0bdc17a881510ee049402e837f068a0e5a0a6c65905ee0dec0b88301106215bc2b6814d04de3e6c4ba886906f2360405890771efa1cec7868e011e7207666c28914829b0bdc2b6856f0c0605c4180840907fe1bbc17a837b102a07ac43b8f9b024a01744ba837f029a0d146c287190e36354c3a6876503b20e1c6a886b11b390c063aa8d511fd60c0417a82f70cb2190c29b853512d619840b88e1c860343dc17bc61306020d3417b461386020bd4379899908122e1c2d38feb1b02354483b8c7d0c2619142dc8ff51bee3152322cd510b8239ac7ab8d371c29184e6c083790b4e1bcc62e864518ee184c36c4c5d9aa2169c2e08e6b1eae34dc5848b1d84622c725c3c2f5102a0d3402e8c5c93331d546a88feb0eaa266440682f50c8614dc7eb8b3b06020d344b585370de60dec5c3901d21cd1d5637987551b0216347d8884b1ada318c5c59010933319644cac6f31043171c2d3913e8ee71dcc4ca8c8c901b44842e143019ba20dec18e8301068a07c417a880d1332169c13788691b0202c46a88da308fe17244f490770162385c4108f3919b63852410c1f1019e3a9c6958e070372074c7d145c989ba137c81d85c9128a094a406c1f1133209bc43480b11aa23d346d180db101a2082890c7430a023f5a6e8c6f31332169c13788691b0202c46a88da304f6359c69b911d1e71368e73581f11b0202c46a8903b0b922514786499985ea20540f58877114a01740928da2901b343c4cc46e5925632b48908a5e86031b9417ac30105ea203217bc815114621dc17b8205040e354443446e5902a21dc45281250dca01746d246138aba40420f4cd851076228c4ba81e906061ba429986131ba1455e3af864d17393fc63328b9c824f205418081eb00ba21a444a889d0156049a354c6cd0d510e5e0f68ef0869b3fc4452414b902a052c4524349821a047400c414b869a1b941a4883b02960e5c44050cf83ae1ebc0bb90ce872f03f46f94127824e05341cb8718a2ab1934166509d822e042400c503f81e610d2580c047207e2c020bdc17b17f9248e3438578843b256410e82270436248a5fdcc9d01122ff2448d09d11220bd443d492d86ea2fea10ec959125a08744a74819a2aa22441808818a2ab0c0c18388109c4333fc7105153891612ea8a8cdf51b8507b60f6861d11e5453e2c385891b8145361028211229725643f551498b5629147009050a28f0f742be8e9e8c77223443488771146081c299863a83b321a443b889503b2227a8a2c51b2181317662e88768293229440a88a31132052441d4d11985a34445435143967208ac51750bd81a22b4485e51418b8e44fe2c58594966f16dc27c85b91aa2146459b4eb980523dc475c8018830301146c98e231dfa13943f58c9d0302035c00c817b0ce133f6109801316b12fee034815d1b8518ce67f863297632da4165461189fe)) (q (ReplayFast.packedGroup 6 0x76601081490812014c03886ef029a07642dc8326870730ac1094327a0b60ddc83c84cd0cc6365c1d941d9824e3dac0a484090042416c03886ef029a0ddc2e0856f0ada43e47e38ef90fd608344ba868d19f6184c0ec40218292014c09380710dde05341bb8021048216e423e862b027613344ba90b70cc642f48459126848317046b78a3c804301c4377814d203605340298127029210247b582410bc2414c2dc80710dde19cc1bb859b20f2421446484cd2262178c07b83830d1211fc0108875087213dc0ff872f0e5a1e9c3d585ef09b215ac6c28a3e8483049c03886ef00a605342e08a3d0ade15b47e3891705dd0526038817100a601c43778d8d024e40ac06c814d06ee171c2e28c63124e052466e90531a8e39bc4f4905519f62cdc7e38b0705de193c46488ab04963c8414f8ff3084a3614193412780e205c409380cf005201c43778053029a0ddc2e385c518c63cbc493856d195a33347008e811dfa05247f986e701423f1c67d880904961f0c0e08207076a2d4c10c8b18840f222c13788668383221c137886282931bbc2e38d7f0b89049e03881710292014c0a680711c021bbc09381c10b82414c0f08d8120f225d412941c19dfa00ac01686ef06ee43e42b68e370fd61a3451a412782921024029814d00e238040e085b91eb2049a0e0c6ef06ee17042b790f90ada3aec7e385250496006c6dc414980a605340388e010dde0ddc6c681710b8e17146318f2f20a627a47e38ff30786092c33f87c3026f08645a4407180e205242da81370b16169c0a681c11f06421a0e0ca3d2226443c8434149826e01c42d3814916422e820a4c13700e2169c84680d919ba162c103413780e21b140a6901b00a638040a68071123a162c2c381370b66033c32a413780e216340a686d31ff2162c2d38587026e00a489182410b623334390413780e216340a686d31ff201542c58fb9210a09042d88ff3229103062ea82ca80e301c40a681490b7a406c03880530292414c74585bd029a0ddc06080c919ba03440e089e909f604dc6c08209193e27ac880413780e2014c0a4814d0b7a3a2c82980c119ba07044f484fb06ee3644006813719da2da47c08a3483830ddc23e847f0c560f743f9813b099a2324150829f216e19c424a848f08a9030603880530292414c2dc8409029a030483b9013076503060298149103203047b5807120a616e4204814d070614cc21185e118aa03dc83c8917094223244228819147e228c88888e30381178682983c3077e004c6938fe88a67414c6c8905b00261952211d07921090e0e7a38f6b06ee07c44c2837b1a4e231c1d9414980e2014c82990430f3601c402990532086171436f80c101b233740a684231aa23d344f488b509f600bc0a4834514690526029881901b202340a481c10942205422a8a73195a01747f98a448383079c446881510760e0c02e8da50ed207046bc442380a601c482990431aae030406c902b029a0ddc6e78ced1b22421417888c9051a109442284231119109604a80970031108e7f58b92818301c4029814d018207846c08423081216e406790770bc1108e03880c103c236040228053029a0ddc211879b167e2064700905313d23dc412984fb063e255423e8865195610e42d58c7d195a006c879442389f23d4a060c07100a6053406084090b72033c7ac8e01024f414c32a40c181821e6c6ab8e011aa201c4797814d06ee049c01480cd1ee2028489186e5100a066c7f98ba515b63f7a193cb9716de303c5a28b03182225b45584127818201c402990531c02049c656911e824f03043cd8d57029a3ee48428f2d05de0bc414f8f411192006c09342f7908a2e5a093c8451725030603880530d7101c6029814d024e0c9c211840920b601c42e081c31032030406882f71f32109466d8031210e137468c82131fbe31347e789151e1619ec33b8c40884b0ddc70a82d705ba2ec485b42f780a6385c0a68377114614cc23e847f129a04ec6ed90b7210e3c2c7f791051b022c247ef822f145a19d452c40c1a0b6014c0a680c11fd2253488580f68183014c40c905b029a385416b80c108fa11fc74f8ddb088e0b2a060c0531e8e328c0a682b1129a42ec1d98c7d18a101c62118409064e014c093814d06ee03042dd8e6b084a114c70a82d705be246c2668e370af20bdc16e8071216e44f45d842f79cd607e447882f7042501c61bb85bb08a6385416f891b1c6e0b5c82d8071059611f423f84eb888e3a7a212cf571a7e2ee2038d05b06ee228c299847d08fe25343158e9f210e40e448d84cd088e10942bc8fe1065e13ac280905f161201c411785fd03162962211c1271482014c6d781270536206470a8327029a0b5c06c85c30ac2416c2918d89000e15f46ee909f2252115c20b831f029210e42118e03094222344518815114a20ec02e85330d0228ac7648a54864f014c093814d147a444c23e429b8b8635bc06c412780a605340938409019e380414d905b064e19146c984e30cab0f0c1d94645824e0a6c193840920b6014c067814d1b02178663e83b3929a03da193ce0100a6032c069814d0b7639ac6c98d811096094c884847c8537014c09380cf01a601540a6829b19f620641d986290a4a0c9c00d8a750297052c44643b3824e0a6c7408e0100a6032c06780d3081205341bb8f3d08fa11fc7f4894d07ba) (ReplayFast.packedGroup 6 0x49c10e878f029a07d452f8181112204bc1778f4f0fe61b0c36589a920aa11d408580ad135a366a0c0c37f15c227c41118ace815705240a68053004207d405582050a3232044ac813705be27a474590531a8e13ec0c085bd0b6a13340f48d81016226c451b807f16ad07a610289590a3207d46c880af1856366c6e98df7064e23ba0c0c20512b207d46e7912a826f05240a68053004207d47fa8d25001a004c0578d811b3602842e489e8815700841858d510292053401081f500a6297c09b8cdd19c20ad41578d871e8e342c14e800f17b2414c128888d067621a4137863b03d202aa09bc0211a16052409b85b5029a014c3ea8d51004207d452f888d10d209bc10381810192090412681d320b20dec31d81e9038509363ea816a84833a2c28b8d271bbe14fc12d801509f62da442e4181829a354401081f500a622340a4886904de414c0c080d5118e2eb45d183d30fb22762103c3450c7504de0a4802103ea014c52f8d65015e349c7f98ba1026e2c320c0c053029216e406c85b1029a16dc3ea902b004207d44d68dcf0301070e1a6888c8303351c4c0851520a613e46bf904120863be434387db05962b4432f414980a600840fa8181038644ec0a482071c2e04bc7a782a905d9070e0c0802103860c2c103c053004207d410d8d810b1a02c46cd8cdb1e3e00c4103421b842239dc10741c380420c2c0c0805318c2070a103c5c90141070e5848b1d210d06060a6802100a628f40c0878f0292385c6ca88910383450c5f8418180a628f401081f5056a31c40298a3d0302169c2c386cd1aa2053401081f514be05c4157829d0156093419e418180a607040c086c90482430a0e0c053147a0ad484b80208303014c51e82b5053635440a6802103ea297c10d85c11946070c37782af0302032466d8ecf0062137c5d98ccd02b605ac8658fcf02f202ac0e08fdf040e12941da8c49047a29420c0c053147a0a6c6a8802103ea297c77b8181221e1e14237899d01ed086e0298a3d056a0a6c6a8802103ea297c2dd8d6f177214041578f47001e33ec78a8ebb0302443c230845b08de3be44c38db9040e07041da8a43047a088c5aa4181a072421c48a8fe1031220da0a6c02103ea053410d8535030216342da8d688303014c010821b03023604058911d1b35060610d85350a6e053410289590de6014c01086670302190c2668ca50daa35140fa8a5f1b2235a467e80af185616e45b4825c8437014c01081812276445c0a4cd6f029107662c68afe829b1bcc029814d0db61f548618cdd04810536029802103b2086c1bf8127029a169c566414d8042014c0ec821b024e14d429b81f514be05342dc83a6824f33746708f6b024d0e9e1bf89fd08e6190c4da8ca519962c4436a84ba86ff1c34391822f045a280a0a6c0210436076429b81f500a6297c7eb814c843719640ecc0210de60c648a78053147a008412085c102933dac5dc812780663512029c02103ea017c03080530dde049c0a48e25225e078428c8ff51b0202c487c8c9d0b8a43fc09990528293049c79781d904360dcc1bb895911220524247421b80a605c4093802100be07640a490531e5e014c377806106fe171406780cb1b86299462a85e3045a086c596437f824e07640a483a71e5e16e40a641d98806049c797837f0b1616d40ec437f824e0dfc029442385920d7414c418186320082093c0530dde008409381811c4a44bc2e385c10ade15b471b8149084613343468f6088471b2c7e386dc88133e6c7e5418180a6049c7a28020824f14b441840538042018402f81f500a6108c09381e120a63fd46c080b121fe3272093c14900a63894010806100be102409781271b0202c46488087139224b46fa81851e1a03d470b82ec824f00840b18409025e07d402f806100a638940938cad0292364c27184a1019e032c73589511392060446f849b1249128620480530292364c271802109ba366409781f500be018471284a1193a373407a8d9e8943364c3148495815a384a204c05300420564204442380a644bc712802100c2017c37984230a6a07847fa86671b0232444c6855d21fd108e37980531c4a00842e385c11cd634dc6c981331b01049e82d8523024d1026712802100c2017c10a820f09c6360487f8c9080a71024797805302921e3c211837712b22244247c96b0432253a211c40900a61e3c797842311220fca211c02102b2058c2048f2f19de0bbc27d84f91aae032c4a882cc87e72e2457b821916710e9e3c780211aa201840fa8cad1256006c1f984610a2e393422d83a707e22c1423788910eba2ca2204c0530042018402f81490f1e20343a180cf019614b41018f131c2e137c6ca889118aa29946e14127a1f624aa029c02100a6161c2c4858b024e16d479781d98cb205367f98070824f05b46e040538806008409380530b72032c067840903ea05340f1847313923ac407b8089078105360ac8020829305b401041278de617140298f2f0a6e410c3b98ff30aa201c474286d880e32cec56a8b3080a7008437985c10a5a3d12010c07102e205240298071029a0ddc01081d901a2049c2dc905313d2146427d83270426360464f907912e90c9e0068c2b1f9e3e0435541278292076406480d10042049c03886ef029a0ddc2e0856f1ade15b487c8fc708a638543f5820d12ea0b74331837b2179))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc03586bd00d2380418e85a710d6243c0368ea71b06212c7848da90e3101b62d3886b0aee360c4258fc904a501a6035806d01a6052c0de8e19171209f401680691dfa010c45782f484fb3804036827d0e422e8c16d814b171201ac06981bd1c321af4170864d0ca61f5432183c3078a0f9465c87df03c20bd43d687f3131a00ac48f847685c309f43908ba302962e24035806d037a211c17084e30aae157c6c186079b261d0a170ce0105b601ac0698e191d020f0c1e28f9b07ca23cc36e8e2505c2192c3038cb908ee09fc3ef8e9f1c451b767cd87bf140a13a481882f485c3386403580451a560b8436d81671a390b863cd82e102f23b7213ec52d04f9195e2a7880884fb1af40a581bd04fa01ac03680cb1c0215dc0b886ed1c1218d4660866320fa183e36e874284fb06f40a5806d0d7a22fc63c8f16837b052c03686bd04fa195c3908b89174600b4034804700d6034c7408e011296080c26f83c51c16183c23e87c70379195e296827d829601ac03680d31c0209f43908b8917460b6c23f847d0f72376c32b87b68f73380416d806b01a63a0435e860f0caf195c233460f8f6e218c30746578d7a1504700806b06e623547b386e306aa1b0c13d800d076a388c3a143b588fa1c9c1da803e8c1f21343db427d8d7a052c035806d019638042bb863902e209f470486351fd21ee213ec14b00da3804023896100d236e401588cc8297183c18b88430e422e8c179806b00da034c700805504fa00b415b82af04062e4c26f83c50cae2cf40a5427d8c1e194430786570c8e210c7bf86590e422e8c13e806d0d7a102c1f2885d1e1228144b884cd029b156c0a6485d8c1e195c32388431efe19641868721174609f4700806b12e213342ad8241029a1b6c502460f80d601b4069885d055e183a42ec85d05660ae423f8e7d20da21964c7883a90bb210c3908ba304fa01b47408e0100d61af442e831d0dc6388c2a08f9690bb034c42e886386ee102c23f847d129a3fa409d870b20ea3bcc76e485d861221361bb840b08fa3fa437c83e50c563efc1e248438d7a213403688431c023aec1f286350aee198c4b88f5c909b1af40358e01108618d413e85771bfa3fa418e484384fa01ac03680cb0d7a15dc0b88e0884fb01b4700827d0e422e8c16dc3e31cc23cf213ec04700d200ac717806d198e3a0470086bd12c236e416d830d117e09f44ab8577195e092c89982ca85b7011c034802b1c5e01b4663806b0d7a36e42bb8caf1bfa1a6c34a868b05960c7416c82db06ee1ebc09b480994b605c48318b24833b1bb4353406d80da01ac7dc8d751c02330c2508ebb1e5a3b740fc86bd101101b60358e011986128475d86bd00da323c0b8857680db380466184a11d7601b4186819d00d635d431a8e810d7a011c45f900100d238bc015827d12ae15dc6e38c831eda0b2a036c06b1f7235d47008cc309423aec7968edd03f218d418e8fe900d63ee46ba8e011986128475d8f2d1dba07e418e86350d7a21e480085770496382c036484186ee42b241bc5a710d6360c418cdeb1de9203627f8166901315dc6618b891982206483e82f48fef262475b47218fee2eb213ec6030aed06760ce8dea84df09bc13e87208ff705c412547f787a629b23f5c4b703711c662bb83770d6e1c6214dc5a710d61b9c1bc8d830f7e00ac69b84e304a6059c4dd902505351f7e6948d1d05f91f663108e128fab138c26f853c8f5b380477e8da08f4b37ac63e42f585ea21cc17d88108f370b3481382c884831574812824104a5071e0e3886a8f1f011c717421d82ee08723aaceb71312398a391c5a71d02380403586bd1dfa1b9c48783090d760dc219cc4df0c16094c19c90b88c1f38bc0218047053a00b40358723063a0dcc37183911b961b0c307875484df09bc426477388662c123b4c2fd08151d966808b88839f073c0d843879a6e39d43768386843f2ccc5e5821f15d91d7627c853d09c641c23aac47f1f4641b413d474d8c7215da396cdb507f51c9668b826a8e4738bc23e862b1f1109be13788428e4309cc420471b988a110461e4719946a1c3627f869121b91b9635e85768a6314c441e46db9c4a011471180b104d11b6627387f68d7b008403546b98042169c6d787ec8d63072c0d846698de631da2c7c0211bd9041e0f7810687930ffc1e44407812a3cfa12ac66904a909262c78406816b02d4124468186f2324233fc12f1909177e3788af2866f177c19b4655840a452a327c379136119160108fb28c770ddc4684629888a38fa12ec25d09522162309c25d10a517f605f81e28bc71bdc3d245e18052172404d432985920ca416645c9801e26922b2cdab1e290f261e48d108a6743a429f45258f5a15aa27bc43d187512865368ba507b22eb2247ca31045e2be2213c6f30b6243ba1dac47d0aca3fa21d3ca3b173608f4609437b88fa109c74f40f581ea078a1a6c6f30cb50a6e19a82c284f73804740806908fa20140de8e0b0309097625584af12050956149833c849b43441654241866a0b2a10ec08704a9081e6208c35162d07a6079892e829b380465283c4829315bc3778d5919aa1fea09bc0d30196078a093cebd099902ae379827a80a7202444f4021804207d402981490156049c10e814d0a3204dc7a781e916d23d1a0f4c66703ea30ac6488212829b014c05580210292) (ReplayFast.packedGroup 6 0x2c120dec4a3037925b67ae847892c334a432245fd9a6203bc2728cb685bb30ac16e85fc92a334a482d87dd1e0e09924a7c1d5039a06c24a6cd5518e525265768bcb046e287a499ca4f075e3112497c4f9162924ae2be820f15fe01241fe4925816e2f7248fc04907f524761fd80b70c6913ae2be84eb1469238636288e0923303c43fc49179dbe0b2a453c6c3114d24461cd9136910f33cc443490b89863ac40b28f148e3b06840cb81e28d5f145412545dd8d5e0c72255cac903122a3a19ec5d91a610cee76980f9067a0cec2ee8fba8947128c2558856824b049438e449982f21262373c2550676345c3734901993638ea060c0f9018210d2083c209025e041c69948f1833e36ca477c1a503362462474c233047e2c8a471d14f1539237e5278c21075a311246dc55d066a35cc3fc484988061b52084c8490211235e20189b4916f29846e48a8c90e7004c78648438fe2024441d42f991ae22dc17c89008bc7152c2a48b6c821321cc2f1802111b6042408b88430fda2e2246dc8730bc6008465984f71711096e4e181e304b602dc00c40839386078c041801891a31bbc84085c4919b3f1c6ca48c998ce34ca461c08314ad101620287f08ed324cc3b443059e1640e41ed8304873f0e7c1d084e31d3522fe2d385c484ff117413f48b98de622ae010888ba00a1702443c3e703c5203619a880c90f7262425d40bb827202ea439c84910e511666278ba483bb11b40ee8458873b01ec87140bb81760e7243cce351292327a439c021098a28ba433cbf1122228ba431cdef1da6365a42ec44f098521364268bf2909f113c22682cc8847108c166484d97de0f3c5f4484b935a026a414cbf317de0f6c53c48139052204c18388da909321241108239140d212650d82271659211e116823913ed210e2c68de2906f27a467741839d9a060a40bc0331771061600a8184901b157433848098caa0e0a38cc1ab013d07de0fb86f7071d17de38c85f6900f008420648058a2e43023e6cd491b2116162cb82fd017a16123e3c3fb0f7f02ec6c8437f95d228741198b8c83032bd40c0837f1f3d1ee64c084e884db165c13647a5874a004c3d247ad8042027a136c0bd04d91e960108e6907491da66db84e88ec30d543e847238a3222e2316c4cd0a3618b20c2c013030a30aa390cf331a491c662ac855d0d9d1b9e0ea826c8be303c414c45eb86660612269c5f109a617aa358c03304050a161428ca087ab30ac6c8434b81623f6a1a3c4c121a611520a6c34707aa14bc0a688c3069623a2353c18d14c50f6632f86a687ab0d1c297884887931f341ea8c3f07b22a1a16dc3c905b634420dec76110a5034e0698a87031a29820a6c849109d034e0c78189157903360e986b08057100c035802b1ee2034c0668b691009034e035802b019e03347b8880501a6053437a8f950721034e0a6802b00d603347b88805008600840148efd037a259c66e86590c9a034a0dec06b004200ac7b881bd008e033c0c9414d8e4201ac010854100563dc402380cf00523bf47408e010b4e1b9c07a847d029a266c3f982fa829b1c8438c814d005637dc7b8414d80563a0470080290b4e1b9c1b2814c8e4300ac7b8804700d60084067849e8e37154c679471980d600840158f71008e033c0de8021093f15040c940d781ae127a386c021121621aa372c1a30332078a36ec6b508f10bee18382fb10f503d67c2881681e303c407a46d78e1a15da32bc0210ff615da27bcf3519161fb2103c207162e110427b46378dae1b2432d441782f2105a2abcdb507f9105e25a90ba879b298456083d3156d0f0e1b783c4876b29b463a8ba887671c845d143878dda196a1b8c71b157d0dbe2ab8fbe8673169c6c1886a85c3121421842db95060f4461142d79a2e18da14dced51c8e164c578427d931a412a13dcebf0fb909062cf9070838f0ddc310891a837b21ac2d38ea681a722bc194406d8f4a2fb2034c06d01a601a453b40d387b20f2c537406d94e22ed41e98bc280d30f345dd402b8d7a01ac034806d005600b477e80d31eee071a0a5cc5914f1034e35e802b005a3bf4036806900d6071c1b988d51ece119c0fc86c306aa09ea015c06d00d201ac35e80d31eee21ac03586bd029600ac5498de1081616aa015cefd0056052c036806b01a63ddc034801b1d02380435e829b0b4e360c4188379041639647d08768829701ac05880d300da1af432b884b04d6360c838857720fa0e1a069c6bd0a8201b403485ad1c021af40358069003601b4069814b10d6011471183b50765052e2a086e31032201a069c5a71c0201ac2bb8639121e21ac77e884b1b0600ac2ba880d04a501b603486bd00da00b477e80d3062e071a069c06d005a0abc391806880db01a435e80d3062e21ac03580b101a60c5c186806d00d2006c70086bd0b4e20dc3df8d831a6e138c129837908160ff420b866f1eb9034e03680690036380403586bd01a637f441b890f063a21ac16b840b07661f7c7d2841681a7034c0a5814d86120dc20a5c0d30d7a21ac03440d380da01a400d806b0d7a0de4371831d01a6169c41b890f1b060b7c16e820b026e006c70090b9067205341d940d380d61b8c18e86bd00d2380437183790b4e243c6c18f0905be090485c406d80da0c5c186806900d61af4372817110d601ac3df83871b0501b6296806b0d7a)) (q (ReplayFast.packedGroup 6 0x13cc621434789da13bc623425595ca339450d424d98f609520b7c0210e1a21ac630898882af042c095811b02ae37dc56888b302de32cc239846f03ea05fc018897d04063fb416384e100fe0a64769888f068d055e0fa8315049a25bc0108d6502ae2e92126c24d0806042c018815b03ea432a126c46f08e600847c783150216032408d8e8502d607d4095849f049a18340e1424d9d0a0324165824d1bee13042d38cc7210d130601085eb04d228f224fc91518c227ca0abc0b3080104ae08d81f5093e042c095806106e61302095c15708e63514096812b116632cc0fa846f093e0dcc085802106c61a1401882bd1fda02042a0820309ba13845658347226a1b344d88a408d0b07d40ab849f0dc611cc45983730042150485f89ec89830564865449f82ae042c010849f00be018406380cf08de11cc2a084c11a9e080c38684dd074a064a260ce8500c2017c010846f08e6370c2a084c11a6e0e94386819289831394194860d1c41127e0ab810b03ea00846598d45116604b424f80311fda01fc04084c10406137456589b11ac9130636681712045127e0ab847302ff00842a0913a82af042c0ab80c9018e077c0ed81d503ea008423789f51f1e29020abc10b03ea05fc0ab8061055e0cb674290ca82ff042c0fa846f055e3a14010847302b605ac2a080dd147a36240bf8929065a34744d8417f804211cc2a08a3d02163a146fc410b8982076c530817f015e02b408584731a8a02cc2378ed5019602c4233802110d6127a260c02108e6366c2a0806102fe058c53084c117720b3427f860d1cea239c30344c1804211cc6cd854102b2058c030817f14c207d426083771392119c342894b058e0a3452a87b31756169c4a6886a8d0b05fc53084c11b36058c42782c314ae03da260c02108e6366c030817f00be24b40ac816314c207d4233821f121e13044a58203058e138414c897101e113062a08742892b4344163421985d20bb42908d6882ff08641b98a5f00c2017c0bf8a61004211cc0ac8dc30a821a0409b8f670d86125410784c10cfb14b43a144c18a821ecc33e421994be05fc0fa846f08e60564340802110d61504201813713ea064a0e9cacb07f905fe79681d303ea046c23780211e8e05fc15e81d703aa2724030805f0816080c0eb81d509ba137c2708e4714ca1ccc1a3417f83a629840eb81d50d0a00847a384730a820d5469189c906d613040bf82a70d5a0862342cf4703a6075c0ea802103ea11cc2a0817b14c2018402f8e211a6a1834342817f0d323ff43a182e3123105fe08d846f0d0a05fc22a4a6388e61502530c16d14bd296688c8c0a892f124c24684968bd703c419985eb14b22462126c455122e124c1264a5f83ea285252cc4b30df128560108a1501b1295e14688ec94ab0ddc64e80f10bd5129e253889e800b152c00245eb810e17aa24bce031a3a094c3358496942b413c06a425584aa13a24b7c021199e21aa215c021208905361ba896f029a25ea0bfce3d02fd086610c821f9c4634dc36d868109c643aa10cc21f08562c8c10c8b5a885708c41128ad682ff338c0fa842b0f8a2ff20bdc17f02f50e9e0ba8c571f6a0f0a178cb9b179e2f345c08c9516c5062e0c583a685bb31a416e82f08c9f1fb46aa864e9423284450c8a25192a2852528ca51181126764ce8f6494a331145f08b79192a310a50fca4d158e290a478ca4d14860f4c4ec4859813e06946d944a98952229242bc09f005e23c20b0c1610055211e50f84548c27046c08984c2895f449426041c99cd615e42a98dbd1b7e072476844a594e22ed41e88bbe86ff0dfc247c847091d0dae2578859094a215a0c5c18b06d5097612e8612920723e4252890293f33e6c1a648e991d2296411a89f8948b02143964a2d8a6e28b2502c56d1b59218e63e88628fb30c343ec49118b2624423c7c16d0f1d15662ac8a048c93396c3244a3f83e24222070c6c101c128ee1ba8eb888131bb42044a3786324552517ce5b163d0a5604a82948ba71bd42e94133826620aa516c6f3171523b60fa8bfa8f0b0f8c3c241d18dee07422c8c591208d174627d85d08d4f33dc843458181022f8a2bfc57f0b021e7a269c7a709a517f62fe84e11a610e2e1c688ed0715062e4e6823d03161a9c53e4a2b84d620b40ea8d2e91cf39d436c88e6943f06d40b98179086d129e253883a90df15544378db0931326644c487de941f3a5404f85430531281e46d84cc916322c45f64a0584c23f6a312c4e50c4a3cca501cd551a2e31ca489d13b1a820602257c4af122527fe63783f70b260e92469c8d3177924ae63082fd125527864f08aa7075a2a822fec0ef02f217f2132c7dd04ca075486b43fb888e423a1e3c1d507f60f1a251c4390945020e043808293fb05b401549f788c611f24facedd21450e261c486f893e302ec23e4951822239720c2c185042524ce4998c32822334a44a840b9822202e405e83a092a3254482d84dd1f51244e253891293d7088c10c89f693630324704473f8d0e1a4439f45af823a15ec38e418f945a2c9c75a89fe8317062c0c78ab28957089411e8a0e874f0e9c4e6898f047a12aa126c24d0b5e245a4d4c23d046227e24d2c9510af918ce08e8632933b08f411889f488772e9c5d7843b175126666948eb705f924065728bab046e286a2b2ceb10aca130a251c2cb1202) (ReplayFast.packedGroup 6 0x159c1c0888c82df036c67f415b800e431474341158ace207206dc007004227c420540cb88be400a046cf5d219101862ed880d0999017e0038021101500fe12584bd08ba261a00dd10d0979001e20180070226006c003803f012a025c7e28fe68037006c0108f8e807f001c010801b007e37d404680610a821f544b381f502b2058c6e184710c8632f43408edd129e37ec25489c7136a3ff421780fb065619c42bb848b02f500fe010801b0a8219642f5401b800e006c7e2801b02c6006c00381f51be6032c7dc805f00c2126c06d80b1007e04541538219043e252c3a14115807e07d40658fb90036001c03080db1bf637cc08a82c9051a087c3a1411580360184010805f03ea001c24d80cb01b60d84058886b0a5a1282065c01b01964544003403f82da006e003801b022605fc0fa8315003625bc846401b800e06f404b809502263f9c0de801b000e025c173803f0cfe31840108315121e095201fc01b000e044c33f803f05660c541509087004205bc205403f837a001c04a80971fcd006e08a808d037a03240038095012e00840ad816502d600fc743817309820c6418a870d003504560de8007012a025c0898fe6807f02340de80c9000e07d40ad816502d617e43728e87063219fc18a803f0596045419c9086807f008466d84df193e0ce401f432da02a21ea194cdfb0e39077e36286cd0d4906f60038021209e3ce20bfccb31ac905ee43583b2826f27ac50441338a360e92056c99d120100fe2a0801b965624145d54007807e018400d800708e202b4797820309ba137c723813301623f6c4e38339032504ce0038471007e0184056820309ba391c26f816d1e5e252c31b8b250a5a006c0ac805f03ea370c1e390cb0b5502b60038471007e058c0b6808d004202b405889c710d604cc3268899160a20941644133804200fc05680b1000e271c435815908e207d40ef81d513ea006c0c940ad83ea006c06d803f00c205641964007804200fc2a0801b02c605640b6808d08ea001c3d9817f1a5a22643a1894b09860dc2003c06103ea001c0588dfb037e388c8328218800f389402f89c9000e085463084e50a4205ec23540079c4a02340fa8ca1015a03c44768006803700fc0b1816d00c202340fa80cb026e3cbc4a5820309c2006c23889c70c6e400c099870d0fc104ce79780610406401c26e8d4f1b2604cc6c1401b807e00843d981371e5e05640b6808d08ea06f4712801a837b00fc0308137040613844a58f2f0196058c0ac816d011a05fc1b98d2d139205ec25f8207113105ee04681f5139240fa09bc03f0196058c0ac816d011a07d4010817b0a8219344b38d6108e204dc7128d0f0266400c19c87e0826f20ac2018329026d05ee01f80cb02b205b4030805f011a05ec4e387431c4a24b44e4821f026606f419cc021067106f625e81bd175105ee01f816d02f60dcc712817e82f700fc01087b3011a11d40ac816d0e86006e09b80cb011a05ec4e4821f097a06f4056801b179505fe01087b3011a04ac3868891171d02b635a8ca0807f07d452f803f015a0374791902b06321aca056c03f14be07d4056817f006225f466d8cdd200e18dc26e849702aa441a24bc0211a8a3f9c5658081136105fe0568a5f019200fc23881f50042125c35681551bee102c0bf90408d5b07d46a28f4f025a3fd40c04497815a44ea0bfce2b010241341fe40ad863200fe0fa803f02fe037481580ad015e437a0bfc17f007e02340fa84970d5a119a0bfc03f02fd1ace659802f2195125e01f8a5f0042150406481f500421ecc24b85a70e1a21ac6398a2f1e9e22445f844978042186201fc31503ea00fc010896f0a8242320a6c0210a8100fe0ad8a5f03ea00842a0803f00620abc6b7897d19b60c2c18a84dd1bee432c10a86c90da21c34352814c807f00842a08a5f0192056c0fa8e85135a42dc1858df70042102c51e892b04d2125c01f46ad85761c7a34cc02f21c11a164338915210e237c74b8f0a8c331ecc5d545eb83ea035405780ad1ed6437a2ccc6930d121eba276c61905991306028801889531664817441789da13cc622440785761aaa1e0c4a911310b464748a3282571fcc4158474823733540ce4115810e03c41998fc082174284235408d8782023408d805f021604540ac82d11bea3f1421287db127204aa168c021023611cc2a081590782031c04684c10216045421c84070dca0dcc4ac8e85127221ac15e8969128225ac4bd82d112fd0f06085811503ea008420b85eb1e5a35d406d8fb90d663b7405684b9078215dc2d545eb8236032c0858df509df100c6e144c182da046e0858a5f012a025c0fa811508de046c5568fe704060abc15b84e1053a211c0cd844301f637ec14dc4031d0d04ae22180fa8237042c52f8095012e04547f38e8508e607d4237802102b615040958dcf023504ae18a8a5f02160454742815b01923a1c010840b0256040c239854105e611bc1858917054205bc353815798c228f2095c02108e615040ad8a5f02163a140fa846f033242dc08dc9f51481042e085811b00c2017c095812f03ea0ddc4d68ad10031046e08d909702570084531810b02ae031c030805f03ea04ac03f8a3b18ce1302095c12b0216055c27784670db61c34067806108de064c0678d7b053513be0b681568983087c793449f9422288a1a3c347188a))) (q (q (ReplayFast.packedGroup 6 0x2fe214bc029019e264a149c2fd04da165c7468d8881d303a485b427f9d121a8a0f5c1eb18b509ee015913a84e71bdc6b342658dde13ec343856d0b6237c43dc4137800e1052051c137014500ce13285010d6200cc1398d4d0a32296c29e83f10b6e3b5c1634273806609942808203001e09cc2968a4084e7044405c85ff18c10996019850102a6020c2968d2920b63d6c52040338a0200cc7c3882c806714045dc802d00660abc151835d02123b9c1324033977200cc016850104fe042413986e7058e386c2fd8d17145509ce5dc802d04fe04246dd8f351ade00cc280827304f6263c0dc877505560a4c3ee8e1b066a06743db85410a622e3a13dc297052609ea14bc6e7058e1a6c70d427f8a020a7404186e684e732cc45987c90e4909be735841e84d317340718d5e84bb20d47e98273107a00843f4421f8056036206ec0070056037210cd02909a215c2107c8ad00be03fc13741fb8a2e1cb20fac0070055074e6188c23079e30b20e8c6c50d5107260109004837b008443040678056001c03341a38b7a15020ccce331d861a3434b8ebf0aaa162c09381991b8e3f6c009862307f9066605c82fc8317201c205417b8c9a1742041c5551772003c7868fd10a020a741bc8021010639042c68a2d13d228ac82141579cba247c10b41538806020e04181498b721d72087c011002a019a041cd8f010502fe1ec82ca811b010405f4083811a342404184ff056e105420685bb137e1944087860d140a35644888474821f15e448d86b714790236041865109fe0ae4159810f2116183434d86910d0e0c5423a808d0b6615b4093410f810610544df85bb09fe0adc7358579081a3dec48d8d29021e28f2046c1b91e6a263c2988a2100b61fa2041c08d013e103404182af03460d9c1ad81991cd61cec69483831479020e0468083029235bc0fa4149811a020c20a85b30b7610346b782cb1c9234240a48de911b6412c6f04149947a34246948a0f1bad023620a85b30b760234041840d02920abc01a815302ae0c2c184830d216a0b7c7f4837b128e246c2668671124a0cc41ad902c82af1034495818b07ce266469487df1ee60d6c1aa8cb902d6191c81641539b1206fc539849118c2118c7b9830b06120c340f1847f1fee11520a4c08d082a10342d985bb0292140414e8bb9001a1adc48d84cd0af238344c4821b210e0c243f6414981060524206808d010628d449583e70596337c20a85bb0b66392438d816b02a613747988211052234a40bd8fd9210e20ec3f884c501223f744eb408d811a0abc51e408d8106105451e8501039202340a4c1b902ad02365dc800d0a0216cc2dd82f3081a3be46f086cb0c8e1fb404681bd1216052423a41bd88de04cc353408d8c8e1b2c0de808d212107262d985bb062a0c5c23f847d039240640e884551236116c89c41c98b6610340e48149922205220dec31d222611ea0bdc31d222a0a620a9c2cb1c92054c134801502f5062e108886d229905ee1658e4905321da46908e6a82af062c41d41539ef61484503410f85be0842041c083005e0ac442b8719013e3e740ed8153023e043c2d9840d21ca11da087c1db081e15dc73988e103a5020e20a829f056216ec2d98083081a043c694816503f6131418b87ed1435043e206856d0ade16cc43781bd1bc201447068622810716cc0b28083089e103442e847709762554086811d09162494872871c810716cc2dd8165056a0a7c04184c503f618bc18b830d02ae10e40878121088e25344c887ed144a274c66c89ee82af055c107810d023a05ea107c40d04ba34a43f683d683f7059415a829f056211fc23e810f0242111c4a681fb09d60f720fdc2b505620c746de8a3d03962544318914c81070a7c1588083062e0c342d98555081a06f46308e4f07d613dc6dc41bd881a06f44c48fda8107059414f847f08fa047c0878121041e0c241fd83dd03f6020a107c1650b660ad414f82b1063a36f40e68157037b06f420640838982118c04141bd87fa26243aa417b929a1fb4843416f98c224ac13f846a81e306f40bd8ef7037a07c404b80c9012a03c463490b7128a33fc09e80db00420c24435815b8afa421a09ec2091edd03c60de80950192025c0f8800700420c747d586e30d821b140788b5d052e25141488bed0af604f44d840f1837a001c18e817b0dc60254064809703e203c410d815b012e05bc3ed40f1859603c414c84e5042228f20bdc1bd03e20d841b38007063a083c215834507fe0bcc0108f39016205ea107c0970192025463486e4837b0864184820f03f206f41c886c5142a001c01880a1219602047bc802108c626c210cc20f037a0a74010840b0432087c3c2898910d6186210fc007102a017447842198042034410c8618841f083c0de800703ea0c7210cc0210b4e21ac80b842a83eb28d451e41bd855e28f400381f506c60c741ae8171055e0b7c7fe8505000e00842058219043e34743e981bd08fd087e4d290868433008443587b30fbe0dc40de889883eb0abc0fa820f83f20c243718255041e28f20fac02107120d141b481f5065e0084003831d04320ffc179840b043e05ea12ac0af17a9087e6f08597206908662d39035121d07d619c9125095e0dac4a441b783e206dc086811d065104f6027813c837b29cc22a417f86ba05c439d8d8282f721a44508583114a) (ReplayFast.packedGroup 6 0x4c08c8f0d0cca417413d417f8aee07d401f858f0aaa41c406c8f470162021c2d3826b000e09ec2aa90711ce600fc2d38379043a1adc751824b1eda34bc68e8d77094e26a444440d9807e02c404385a704d603642bb81f5043a10c406882551ce60bb206cc57703ea021c01f8379000e373c06c8cd10b4e1cec332817f1eba075a0bfc57703ea036439d8665007e02c404384310b4e09ac1bc821d04a205fc77d8a411d6e29cc2598e0282ff001c6b7817f059a00bc56c4087800e00ac043425f8f662e3a043c0870aee0d7c1bb803f1c3e3afc12f8379210e3a7405c8c610c56092c6dc4377807e3784322835f810e15dc01f821d0862034406782551ce60bb46f0818a85db35bc39d866501a202c4003825f042a41ec31d85a508fa305c884869706ed09464da8c88810f07d475f84f9211900fe2bb8431007e36c42ef8bed1bd221ac6dc403f807e155412880871f9236c214ad0a105d900fe350821d1b622fb4437803f052a20943e742959c661a842188007089e3afc23e85010cae191c166403f9c66155412886a10862001c01f844f08da3afc2808657059a119446181f9063900fe719855504a22fb410e87fb010e1b4c01f421d800e15540f885771c660a546f4821d04a236c47ed8f5f03c6003c009835f202a347c22786570516119425542958aee10cc1b380b10aee07c421885551c0a238439d829504d510ce00385771c6612e475687fa886313fc75f42418cb2090210fc007043d10ae35c8f54881b37842918dea87f3392c24284e70e1210d478d80f287ef1aec19c43f587c6062a1c1c51907050fbe01685a700561224033cea700cd0e86022806686eb00a47ce435b87c639ba1a1cfff1d5e0ff43658468868313e442f85390d5e39d2178c0651cae01040218e8685db3e6c23e41578caa055a15cc1b910c90aa630081dc84c313e4206421799423b5c3f9411b837220ea077c1db05da4292031c09f05fe00bc04e811f0226018c7c8847e80c7100c16082bb056a0aa40d58195033e044c08f80ef00c60bc44d6807b1dd609d408d8d6f0d621384065843b1726098424f823f0381046e077840305820aec15a82a9035606540cf8113023e018c1788275135a020403d8eeb0236139473980cb20ea126415c411b81de004c18d82c105760ad415481ab032a044c08f806305e209d40408eeb005e3f0c10b8ca10bfa11ec08d857705710c6e26e821285e3004c084847f04f31bcc86a4063832a044c0cf8403005e018a077c19f080606547e681e3021a047c08981ab05520ad415d82c1005e346c6b78279127a00644a680810d9a169c592849d05e2117c07742f18876204c4264279985640cc2568de2822b09e408a42b98876240c178426583561aaa130cb8317a22d9464a8bd28433100c017811302a905462018150836f001c04f4123800e113c09141b389fe099439f419189f239d410c412d9dee3d1c7b581b6816f02c406e406d82260c640f7837502ee01b40c5812d1b8602dc7a18df2825b01b40038415021234cc096806d0316001c20a858b03de11cc7a782150de61874732882680db11cc18d81ef03660d0c13084bb0cde001c23882b9032201b45ae426182ee0d7c25b854303620d041304343863611cc238817706ea07bc1a184bb0dda19948a24343836611c40bb81ef06ea43042c9800708e60ae4337819107de26ec7ae83bd128a319c1ad8df3065b00c4166431b83de209a15cc17706ea209480a831b057210c4219866f1f26362c27290c100d90c6e4128375060212ec242834307f2098486089c309c63f6c4ff426187ea15641fb41b388e611c40f7800704c220940d9835b065906ce412817703660ae46848431074219bc7c9806d1b15098618d817706ea07bc1308dc31bb22902130c35b03b611cc0bb837503de001c0da81b110c621642158191005212ec65986650a8609847ae431b8ca60c6c0bb81ef06ea11c44028643000e12bc6f58c4f174a169c3348f34895f194c18d8643000e12fc00384af174912fe2d3866904e912be1ba8c4f1006323433686c686af30e4623843f15810c6e18d8356871f1bc41c74377800e0c741bb8c7f21b227ea1c7c1f9071d12ae31984ce82bb057469044a9851e189224dc67706e5125e2ae8acb0daa329403090ec8913001c3f68d0b1ea9111e34d844d1c72251c735854f1f1639b2076c2cd058a00bc38c81ab000e03b2215cd0911de027a207c91d1db110362a88cd2881716dc27c86c71302122429f43fb862e1fb21eec27b0a3206020aac00702be055442543d989fa2c521ebc54113d204221e3c045074b00a4033439182be1a621c4c621070d0e0e32c8d468107003c0418dc68333121475b418f89fa3f92044c089194d026601480990b921db44c941118e1a1fb2047c933175e237c0c783830afa416c2918c61011e362409d81110712155428084e90332020c41f438991be0e0c6c48c610c56014472f8933071201fc01887d91c26130415a80f11d290e2646f83831266023c43a438389561f2a1c0c6f10dde3cd21bdc4fb0c9a11341978e4486e7345419087390eb60d421b5c7350ead0d8637785be83bf077c8664345823e11fa198c6c30ec5075e7e4831c839f075c0e7432f8d261a2420e87b8865743b410a8108865300844f4831580d6042216fc16300550ae600880151d2a)) (q (ReplayFast.packedGroup 6 0x293c1e582ed13fa00cc02682b7056a17342798677078a1eec2f7843919d6100c0cc88f107160e4466d900d0bea137c1a5c34b01950f161e582ed13fa00cc02687451e760c7c1c889d9112e0f1452343cb93fa00cc52643c5833223c21c5c3bf1426017c1c58a4286bf0bb44fe8033009a0abc14e8a4908823254509835f143d0efe0188dfe8753008c0c4826887233e9c66d42ed93fa0a7451382ed053a0e441d5818f17ad0e4617684fd053a2f6c0c586590a8227a40108b7d06fb37841be42ed853a2f8414e89fd144e0a7411e8b7c85c3110c1708017215d09764b18f3a8017038c3a5800b1e6e00ec1678c6117fd09362e68d6a83e7003c67041b183e606c2107cc1f16e2126c53f417382e6124c40f8c56840f062401180e30b9a0c846788104839f325402f8c28806714b41078501055e3f5c01982070a02083c7eb82af006635bc0e7804d056a09344e6825d13a6062450c425d8a02083c7eb82af08560fec3f684891a8e36f40c7851503963e8a126c501041e3f5c1578033049a063c5d0825d1fb21fb2126c6b92119083e0a981cf009a0abc15a8d6f0a5a0efc77b89d31432062441d41cf856a0abc280820f1ade2ee400782ed001a253c1268153039e15dc73584290721073e15a82af0a02083c6b78bb9001e0bb4006894f049a054c0e7901f1ce631bc1c8c3a30721073e10782af056a35bc0dc86950d1614045dc800f05da00340e7894f049a054c2148fe307230154019837d17410bb62a986350fd615e2126cd6f041e015415782b51ded083e1268d6f055e01343ae820f077e2e4c53681890a622eaa126c02102a60154157803306fa42340c78ba0841f054c15780550066081e7aa8125a11a29745d040838042083a026c2af072201340418501062e0c64015830d040e0ad414e83a913ca278c4ef832105da0bcc010824d10e221f44078339024a220a1d4c2af072201346b782b506320ea40a983bf153d0ea610f84c4809b0ad40268ac087230ad40268391158109366a18e7504990bb60a982ed157d0e4610382af056a0ea40108391077f00fc01083f70aed0ea64fe83a885db0bb455c43a982a6081c1578033085642321c8c7b3154d0df624484c486f3166c7a84377890a3c3a026c2b5040e2afc0268ab907522ad43c782ed875e279a026c2b5040e2afc02689fd13ce0eb41fa8ab4840f0ad427e89fd0cb2279c54f89e904462a52026c2b50ac20f3466e820700620adc15a8ac305da19dc279829d009a2aac2e6837700fe403466d80a10042137c0c38c9f063e40541a888a90eae158c29543778b9a19dc2798ab715321dc4190800919d21ea43dd8ea92131002639a87450b9a0022103c2b7056a2b0c17686770ac20abc14e835f06fa081c1bc86ab06ee2cac66d84fd0b862b14454437986f23b14725438b806235ea1bcc29d055e0d7c103837d056e0ad456182ed0cee2a642a58c9506422c1455d8ac309e62ae478885a30e821d1a103c2b7056a2b0c1be829d055e0d7c1768377056a0adc15782ed06f20a741af837d040e2b0c27984031532152c19083f507f22ad455d895d0a0e142c35f833b89fa3b2a103cac30cee15843558377040e0cec54c8321119d0df615a829d15550de614e82af06be0adc15a8ac305da2aac21c8377992a2a621b5c4f30a4a17ba1afc55f0fee327a176c2b5055e2aba0fec30d115d05160d7835e824729cc48a411589ea394c3c8400589ea0012079c39909ae1f5a026cc2707a62a2402680f30052048a079cc27079601340798115024707f40564115985e100c06782f102b2216207ac07f196103a6074900e81e7309c1e78c3c809b309c1e7804d187901d607185cd1dc9013661383d307962c4c5448403185e00c40268abf0356018c0748122809b309c1e98a89079630bc07a8c090ac201348068b7900ea2fc40798503022a19cc2b382ab17c21de41908c3708920cec71f8bab0eee445c1be88c0822b2fc48068b7917560df408a832105562f8208acd0d06d60d3a07fc4b9096e03e2079cc2707a62a241e58c2f01ea30246228677009a01d45f8900d0ac22eac1be80f31496051408a8811071603fa08ace0f1126077c20a40ff9022426c3e887e7022a20ca079cbab181240345bc8c450a9203cc49a9095169903ce39a87a92132166c7334075856e30248068b79188a017c14e8be080bf038c2e68074809b0f4c54483cb185e033c525801f17560324068800701ea302401884031f9e169c85b80ff030e02542bd897d188a105c33b8f01186e03cc5878019009a378c02f814517e2110c4b640ff9756169c0678a4b00621584050883b116a01fc02f814501fe0adc5f8405f85da1aec02f40ff819e292c07f814514a20a745f840f5806206bc7b180a1019e032403f8bab1496169c63982bb157e03d40a282af17e103d6003802101e90d7e34f8e4281d703ac26184bd08fe3ab43768ffd167903ae2268e430d261a247fd40e981d603a474840cb834a032c74342ed800e008440d40b7816e35a212ac40307210946201885683771b040dd424f8e1a13da10ecf49007f008401f41d7833e100c5a341838a2e060a0ddc6cd11b505fe2e381530b8104ae171812a8233093c1298f75118503663ef818a810f0f1452283be8107020c5dc403f83ea00fc06c81bb010e169c2bb8379000e15542c7907102fe) (ReplayFast.packedGroup 6 0xff2080c0d3005a0404069802b000e340475286a681c7038c08087648237100c1d98887094104162018db28203034c015816d0b5a0fbc06940e393fa034e0718a3d020208ec06941018202038c51e8a0b0442034a080c0e3147a08e406940e3947a038c069823f044e2cd2071ca3d1402288411480d380120702001c32109ea19ec2a583510eae1d6c39a872f048e000c0ff40cb807e027a047c2cb00120b1a03cc58b1bd61f1a03bc40309fa063c28b83d9164236240df89e918c215f42de84611a92125c4da40759fe23a62037c58b03060ec202fcd8f2119013627a84f117a100f60de84148073008418a40338b323ac200fc5190e41002e4ed858d0c4a0762004c00b0066002401c8bad080613f408d89fd056e0ad432c89e9031603c41be401b86ca3cd2005c0090072046c0198c310756063c60f400980720de4047800b05da006c2a5800901a5006e02682ed0236023c279800b0cee007c03a80390a4e173407182f300be063c00d8189112e0f4c1d4825d08720db4191806f007600f409f81010e1e1c4438a86fd0e8a1d643d587c11e6e0d4c2b585e90dd213542a386170f461324265839880df306c60a8199183100f601c865908fd006e01c82b5056e0134176800b011e046c279867719ba063c201801f00ea038c1798a87127624dc53f801b0076061c1348439116e01bc540854900f204040a18141007a1ea42b5403d8b9a038c3a286fb007a1e7c2888f3700ee1c1c28782d480f313cc2e6870f0e8a144479b8a67059e353200dc03919ba002c047867709e60bb42e6804d0236007c0718033055e0a7415b818f003610e422183a90bde2a1453f87bb00761e1c37d81c509020edc75b8a808037196400d85ab10621d5202fc403009a0bb408d801f0016023c03a867709e62ddc02f8a69112e0f4c1d48b7516e610e424284bd00df00e432c84fd055e0a7415a80cd129e05cc0b581b10a660c7202fccdd00730bb404785cd0016013408d801f00be00e4279867700ea01bc065807904d217bc0c387bb077e1e1c5bb810506d615143b88cc501023ca424082bf16e904162d08b5e819719dc27985cd0642152c00487a90f7615ac2f485290e5101e603c811b00de08f45af4079809a023c21f8439023601bc201805f055e0a7415a83bf201a0e4466d81f102ee17d453584dd104e02c41158e87019631fc5a540758cee13cc220818d04d101be005808f0072017c176804d00de2eac79d87470f561d6439b867709e609740c383bf069e2de42a5856b04ee090a037c05f00160bb418f832107222de201cc033056e017c176808f009a0ad462181291e761d2403a835700de013408d801f05da038c0198705007200ec5a78a73183d01be15a82b700660d5c047804d1f1a10e408d806f0402066c7b48033055e0a74091845b185210bc03c833f020901d6026808f05da017c0948f3b0e8a00cc0058075023504a600582ed00660c7c190810587222dea03ac031003e038c3878105030e0efc5bd8d7b039d017e019805f009a27f408d808f056e310c2018a8b056a3c2c1d78c3100ea10e47c683570316116c1f4842f1eba11d203ac04d00160624047811b003e0bb40718033040e09340828b7b059e1c4c7278c6118522d3c03980390e01017e005808f0cee00cc15b834705da013415a805f151206241d4837307a6352c1b88b790332309a02fc00b011e19dc01982b7068e0bb408d804d056a01d40948a6900be32541908a810872110445b825d06ee2a1a02fc05f14d104a633b8189112e0ea41b9844116ea2ddc09483d316e504a609183ad041d048e22d82e080eb002c047867705da013403a818904ba0c7c68e8033023608f41d940d38f52426203ac00b011e00cc15b834705da1734026811b056a0bcc03a8441116e2a1c0cc8a810a92034c3d087ab2132168453640d38a16143453f8a7314cd01d633b85cd003e038c13480750bde034c0a087bb0f7a24ec49b87450f563cdc79d832302462a140cc8a810a9242643cf859d0afe14242868eaa82471e1c2e681c51c52120475b8a810a9242643cf859d0afe1434094408f811e0adc5d7408f811e196427e811b056e27a41118b50811f27f415b808e80170adc1578c0d023627f4157800b07162452005c2af0016048c1ca835f18060fd4888401b8346006a091c033055e302a005c2af0066302c157804d05da1734005811b0246063c0c38a7b0cb213f4279801f01c60cec4f485410a0e2d0c0108031077e026c03780810bc632ea19dc33b00170abc4fe8123030e24541a58ee3055e152c279800a869729ec1df8b6a824727f41578123078a3b8a091c4f30696152c4fe82af078a2454005c00b07ea3002005c2af13fa245460482ed0b9a013408d801f01c601e41e58b41024636240058c0508ae1e4421f8e28879701e46ea43c582360abc1c5c4fd172619644f4822316810d2e026811b003e0bb4071834b020a1c3c3a28f3b063e0abc53d839116d50d2e02682af0872110421f8c07080629ec5b58c0519b640341df84df09c20d2a1afc11b055e0ebc5ff818f1811046e4fe82af023628e2078c0210a8203c208dc3cb009a0bb44fe82b7056a046c527867714263254190805f08721104675825d14860ddc524411b879627f415782b7056a0e2c52783c506be046a1e2c187077e27321c5c9fd056e)))) (q (q (q (ReplayFast.packedGroup 6 0x24ec01189ab031610fc4d7807301fa132c26384c9132e062402983b90f021cc458589530a0220ec44f889d129e116c216855680a726ac07e85450a9a259401f8973019614040a982cc804724ec03989ab0996131c011872f0efe0ee42a28052804726ac49d817700e6132c26387a700461e0485483b912ca136401f8e8302a6262a011c73100461554029cb0b12a61404065897280471cf41e889b312ca008c657802112e608c43ce895304b2256c84a893101861fc2011c965098e1c0c15f89af0046265c0418189040e254c41d89831a1a1404029831f0aee15e471d85bb048e18ac8534177935605dc13c82750292271213cc441137226cc27c85b9068206443218e73203e212213ac073137216e426584c705a639ec33985450b3e0ee431784d30efd05de0a4893e825326ac4b982f70aa6032c73d89c1099200842dd856f113a2294093889908da11bc45185691029049e2f388a302a641aa065c5a7099215d42bc85bb2162198c093889c817b116c094408392ca269c1748c9680b3032c05e80831cde0164694827480b3016404180cb198205dc1ad80cf210d09d681088a0810705dc05e80cb0aee001c4b985a700a609d46c19037128637f40414275898e132444e88eb113d05de06580bd02ee15dc13c8e6f1a52027c1b2827484f3027c029c4c700a505de065841500b1032e4b980bd0042132c44a87f11a523f5205ec973007e02f445087f10502032c2bb8365111902f66f4873b007e26ac04f85bb02ee169c26584c70992225444e889f017a09e43378cb91e3a3ab217bc2f7082a15dc2d38d831bfa21aa17bc03f08290ba63bd90a8811300b41d04085810a022216ac0cf06e9098e88183370379083e8298e8b1c8a13ec131832e825b22443f888691146016c05386831119034e1918386816f07c400382f300560e9c1d4812d012e02541078cdd12fa35bc66d8c6901a6137405b80c905aa0cec17b80510d09083e0968095012e001c01582f3074e07c422983dd030202dc63480c9059e0cec1f88b69059904b61d38007005607c41798f6b1e8e04b479c820f01620ba42298d9103010ba688282a30d861b2c1a982e887530bcc46a43a785e623541d2c00705e90d5e190801c831b12cc0c6434382f207bc098822106ae0fac1a1436187fe0d844014105805204121cfc027192607fa111c0290336088a1cac3eb008e060a1c9cf2f0591048e0c58cf302450466201811881d7100c07540f1880603c21c8c4030be10e2e20184968553100c154437d8806329a0c8c403032106ce20181b2825b100c09642f188060bc21a0c4030681055620181548113100c044432f88060cba14bc403052d0dee201844686f3100c1bd43778806102a04cc40301310a4e201829283d7100c0f5417b880605ea099c403026505be201816e80c3100c0304373880621621b8c403074d0b7620182dc86df100c85a436b880616ba19ec40306790d7e201891886af100c44341dd8806077212dc40304b506ee20181ba86a7100c404435188060f521a7c4030c590d2e20185f6868f100c1e1433f880615ca19dc4030dc90c9e201865684fb100c13e432388061b5a0f4c40303d10c5620184268627100c7b641278806049a17bc403064d0bb62018ffc85c3100c86542d5880628fa167c403216d0b2e2018efe858f100c86d42b5880635fa153c40320950a7620190be84f3100c7134277880638da137c4031c3909a62018c2a84bb100c77c42558806312a126c403137d092e20189ba848f100c48d42438806092a0b5c40302d508fe20187f8806f100c01b422b880626b2114c4030bb1089e201841c8447100c4c9422188061e32107c4031309082e20189808403100c4aa41e38806176a0e7c4030f89071620186608383100c36741bf88061b1a0dec403099906c620181e28347100c81e418f88061bbc3318980830b196401c4173808e0e920afce8b1c8901b603f8007013e057c036864b0c8218142c8887882bf100c003807f013a00a4684809f1b5607bc7a7912d02be085408488b319661e3420a8c6a82bf193472284e70bea327a08bc9c70806188431e882b1ae20c4c0038173022e1bcc0af8185212a0aac659865b0a6e41cc67089db1236003432487cc830b20ac0af8173146a181430181170de618f4326826f02e635c408b882b02be28d432686f30c7a18144ed8ed7083d057e20186210626045c37981731ae21fd431e82ad0226196c83982550cc20dbc48d884514b1045e0b9882b0626001c08b804502be146479781851ce20b320c2c6050a79057e310831311e620ac08b8045031e001c0b984731ce20e942e485650571045e0c7882b02e61884189867f08e2362408b88f303862e5208bc40302e635c4238882b1b1219fc0c78007051a18843fa812f0a3219341ec87d50a7a424c3298a35022e057c6ae81e321d6068c0c28b3d03862e4a0d1c7df129a104c6278ea105ed063e0038f3482e7001c0c78f350806063c2d38d71054e18843fa882b06261bcc1a685371ab61b540b98368831f35c415282a7107105ce33f882b000e11c46c486210fea0c4c0c7820b0fbe3cd41a6853702e5063e02281e104f209d2074c40301d106364cc818a8307100c0f78da682e71bcc2c68d711056062c76b8fb0828716341c985d30bc9050632c8f7682530f8c1cf4123807a) (ReplayFast.packedGroup 6 0xce4ca85b111ae14d4130401d85363952000c03300020074020c51707e1000600089a2806700cc02789b9046e254a019c04f000200cc49889ab1346254c067804102da262c11a89b8809f00742818cdb006500960128043819e01040148c671bca0e540c54041808e019201dc04f002a00bc0ca819f04b500de02087828047008c7828036804739d4011403783661a1c0e040239e0a13ec29d802309d1000602189a7135600dc02989bd003a0004222817b0c9a13ec01d83cf136500ee00e84450baa062c3448693007611d201bc9ab006600dc07e4043800226ac02180fd003a11140bd805900e7001c8454059803a11140bd85d50c9a00cc74a809f086a0a1c23f404380660b544d54001800226ba01dcdb5008500de06780279e86009603d807d06f9000600e8001128611440394001804a106c3c887890e2e1bfc094895b0996132402c89b9004e142c09f80010731009e4dc83ad005624c2012c43900e6250c21e89b3010210e40398943006600944c180e50996132409f80070106254c05e802703fe0e7c39581870dfa1dbc3c380370842379426b893100760e6205ec9ab09ea13c44de80531371020e155801c804b0074019843900e6250c21e89b3028a265c07285cf004a1e443a5873105120c7c19089650e7626f40408007201a254c01384f503fd02064d58033003a020449883ad1372193473e4081819e0bc2039c9ab0066020401287890dfe04a44ad8083017a01cc49840bd803a0eb473f89b8810700cc003816302ca018c498898b0466254a040c01d055a260a039c0cf13410166792801c80a7007432685b903660642021c45d037900ce49d80331366010c4d58973003a13fc01989b312760f444d38553019500ce00e8033137a13fc34d80590db21f94814855100a501664d58033137a16ec2d9801d09fe0164365825c80b326ac2d9801d049a014e34d844d04961842019c9ab127615840298021010601cc4a980591262172401983e520a100ce4d580210b9205f4035801d010200cc4dc408189f616f40e0807f841614fa019c9ab00420074293844d031600f41f38e17006613ba039c93b00a6020c0108073126242544ad8f2f137208944b94073803a26ac03989b90b6a16f4113837909c60fc2039c9ab075a0fd44d14053a16624ec02980831356001c00e83e5089a39f4125868922a5014e20a89aa80870f6c4de40258b9e039c21040238aa2070200ec01d004627040128053008624ec4de89b30882250c03983cf134d01ce0178f9c8087014c012801d00462704263893b137a26cc33a80430f2a01ca021c01d1276270401189bd004a26cc33a8053098e010c039ce8f0961010e4e08023137a007449d804300a61e643cb87310f8201fc031807280ff27043c38419135e1bf44d58023137a00944d983cf134e010c4a1807f017a268a03fc4cb099200ec079404380a6009400e8023127626f44d98931079e0dd44d34041808601040eb407399f2254a029c05300e608e44b9407380a6262c4b9823d137219640a640539356007449d80cf126100de040807f00a500964e08023137a009401b81af132e19dc263889f096e229201bc025006e00a4018893112a601661178972806f26ac01280371286008c4de89c1098e016422189af057e1e2c3c3877d0f76226c4cb80f512ca42a46bd89a680b300940db89ab097a130c331802500b201cc00980d7013e132406881cf08be2272039c0a1004901664d58025004614740754037805e06ac227815501d1009649d801d935600dc00e89c100b213cc26384c9134e01cc4d785cb08321e443c487030e7a1bfc0c583e3134604a44ad80251d6e241c4b28e9f0a96091426d82570a0e0842012c037134e270402c807303160f8c1f283e7003a0f6c4d980250046123412483bd018612cc632885301221ff400380ea81870f6c4d984c9113212d4061890d10aa159c048890900421ffa061c9a3135e10643c387bb0f121bfc3c887170b963a7c06181cb0216113c27e894313723b1c7418997055e262a061c12912b609a40d88ff50af626e401680c280e7016403983db136501ce01b89a7003a131c242844311f100964e0895300b2007401b89a7004a26bc1ed89b3090a42c2012c025022a106201bc3d300b1007621c89c100b2049c039818b003a26bc21f894300b2062c00e802301060fd41f383e510b60b2c23b906f1d5a03ac2358135006e022c1b54037835a265c74f8965114a131c37684b70a8608fc1ab88ca803b131c0418485028e06641f384bb097a007480a8965006e232c0d38321132d04a626584c91f7901ce03989b2824f01cc4d980590ce610e4264818b0976049c24283e509160eec44e8673098612ec0c583430402037a093c05901070f4c4d3407387b6016601189bc80a7259485489a6804701640118073135624ec4a181290106014c2d981770b72049a0bbc44f04520cf4225845d090e06f2029c9ab00e6016449d8023128604a42278052824f26ac4e0807300b224ec01189430252020c22784c9004242c44218899113a319409388a482530f444d940fd9372030e1d6893080a710540038052810716ec34a857680e704a44d340539d5a0c9a011c129134e270402c8129135613240118439087e11044d789b300a632bc35085b30b760c040de845d1139014e4e080590252)) (q (ReplayFast.packedGroup 6 0x6cc017805e80070064150901506160a1c08981ef027e01a4306860306ce019404a8187000a1bbc34983810a3e3a4c0f2822b0182000c68e8c9f1e4e138c2cf8c611a6e01f40268a9115da2b9c577843d090623f429788fa809b013404b89e080fb2f245e383cf176d001600c82a1202a0a1c08981ef027e01a4306836700ca02541b2818700fa07446e28e9303d221e40178003800a02bc5758b9917922dfc0018b60815f02fc0578a9115c62b740588ade817f2aa45cf8b8516ce02c621e832110fd02be27a809715362abc0018a96812f03941cf400595da2f1c5e68b63173600145c0407d80320a8480a830b00d2180c04a83650d12066c0b5807b012e169c3f6807d1d32099a04bc09506ce0064301860d041e222c05840698032183430586030bf60d9c032809506ca012c0f78113050e3c546b181b9129e05d434d86930d12025c179830b017e02bc3698db520fe0d1c2088068817f00bc74c807c815f06f40dc894f1e2a02bc230820f0d4d02be0de9103069e0dc420f83fd0065025e08981ef1ac603346128bdf05860a6416b812b0379019600c836512960b0415b897d05ce0d9c301860d05562f7c3b5894f001a11e4349868919420a9c3db824f1711012e8458018800300046364033989e10445d2402f9e6a35243f6402da29a148410a887304cd006e7a7812f00520dca00cc01b005e0d9c019804b022607bc78a81b9011e2f7c1668c2502ea12e407f802d0a5a00641988ef1008e420a025c04b023e006c019900b08fd012e00d8033005e0d9c0dc80cd011e1fac25c80f900960194778847e80cb12e4032404b80561bbc1cb81df021211e42b6856f0d16428408581bd0b1a15f2019c01b005e0d9c019802b012e1bbc05781b9059a12e467084fd00960424006856d0b62340c0d140af8dde0d9c08f82ff058a042428c804b0b62078c6ac4097805e02541b28f350eba025a019c11317be3cbc166401b812a0d94019811f02260a7c00d8153015e09042d88383133e1772057c01b012a054c1b280af1e6a23d43f640af8066006c04a815302c2002405780bf0dde40740bf40bf812a200a057cae9143a08dc5e0401b806605840898367012a0d94776801b06c2077c79a88150fe2015c20a8a1c803700cc83a819703420d9c017811d0226047c086801b0096025e25080950829012e8ab847e803702541b2864f003500ce0178367012a0d940dc894f011e12e407f803300963fc4468818b0fc21fb41278cdf0fbd012e0198367005e06e400480950d16054c2b683770dde0d9c04781b901fe025433981870b8e169c2c58c4f015d00ce1b3808f005e06e407f8009012a0d9433981871e6a200c20a80ae805f0d9c04a8365006600a40178031011e0b34025809720ea03fc04a83651e6a2c1468988988163105402f40979e6a054c120908c8097012c019801106ce00bc047865f00620b3404a83650dde2e740a9856d06ee01f48a0403380960d9c04a8365012e00cc04780b1034a02fc0618153043a016450783731a120c7427282231d1604c463540c38dde0d9c04a8eed06623fc40ef81e3038a046450740bf86ce00cc05884b9012e0024025809506ca3d2479a84a3113102c61b38033011e025c004804b012a41d4058821d12ae283a058c6ef1d2a02fa057cae91546234c5e24033812e012c04a83650162044c0b08153063a00cc79a8124812f012c1b38095012e018c0d5810d023e044c162865f033a11fa04bc04b06ce025404782cd1ade41d4776900d033606942a1809706be31cc1c886ef0dda0a7431f8100812f0d9c1668d6f20ea02540ed837280970d9c04a809703aa07340ed80af0096030c1b981b4818701ec1b381ab0692229c0248da0809702bc04b807b039a07541b38095009606ac086829f1f9a229c49282dc80970c3418580af012e01ec0e681d506ce023c0da828d096e12e400c804b0db902be04b81db039a07541b38029005e00c433f8a35036a07f4833409786ce02bc04b802f0659025e04b80af06ce33fc05e80c30276031c0d584b901da023c23c820309fa0b9447940c782760d9c28f811f08ed030e1b3829b036241d40cf8ee0817b04bc0c140af861a0c2c1a2800906ce02541b2808f146a0b64127829b20ea054c0578803174902be3778d530b021f0a04bcd09012b02bc05e80cf012e02541b380c3018e032477086aa81930084301860b05ce244a063c09506ce07c40f280c3018e1f6c0bc8be7017a109405780c9000e0d9418e813d0196183415088d9228e11e2065c0bd06ca02bc04a80c306ce07c40f28425000e031c00480cf13f6036a063c0090dda180c18680be818702f41b380af032a0b3c0f88095019207ac08f80c2812b02bc05e84b9012e0254064829b0af6030e0038476817b07c4003802b142902be057821e816306a413240af818602c404b8dfb015e38c41489014815f030c05e80c7015e0d940658d2706722e82065c0c3015e02f406583a30a46038a065c0c3018e2902061c1f101b902f60f880b301b9020e1f581b0810302042d3858b0b621652040c56f0aa60c4c7cd82b50b8d01f62d38f35070205fa032c5771d5a034c23f405980ca0164013864d11c50196328802680b316cc01384ff049615444914053873a062a013c021006634242dc85b3004e054c74486f304fa0422027c33b06d1) (ReplayFast.packedGroup 6 0x161c88f406f8c8614dc29a8075037e32945ac89b705b5019e2c5806700dd02be0128a1681570ffc40183b1189d028e37682a8812f119c04ac009062e001c01083090dc600ac0128541147a39748434091804a2e92046c64d005e1502043c439165634ec21d408388c2116c22a860d09fe1be419f406980d201dc350838f074901a60b882430d161a540418007004201a483c4083804213e480f804c8103001c3db407f93363cf45f54077804a2e2203ac5b100f901c60038eac80d315dc31083230711008e011863f0be61b6202bcd070415013646b807e8087194c32180668077000c2bb4035993209aa012c025029e009401d86e32041009602188a10076342c40a803b004a228c01087f104e221a402b803b0dee317c41d8d0b005600840128035009a149c04f809100d100d601d86f70042169c1ff88bf0b8e00d46a3404d80ae0c1c01d8d0b00561bdc01285a7009a41842e38a31001227a4051404d80761bdc01080250b4e01341ac85a512ea19943e888dd016a0b8c133817f02a60a8403a404d914a00ec1f085a70dee0d5446e82050dc23842021c03b008620ec7ec88a08087010c0c3809f0076228468588150086228401d8d0b0056061c262804d108601a64ee823b0462275400489ce809b00ec68584c5005600943f8809108fa0134179822d05f61f4465082a3139d013601d802520a600ec685802b0b4e27541848009009a27444e7404d8a3201a439140438042228201dc60900423eba01ac40d189d00b65fb823d146100964e3802b004a00b4071803500760c5c89d403b98c21bd410d831720121f7a01ac02d138e00ac3a8831105060aac795402d862e00b40a084150a6a14dc01e8025138e00ac37a8043006a042469282130c42004c01d40358dea0e3429a8537004a050c01a8d28808714d429b89c70056010c0c08c61028615f2021c077021100b601681cd028200944e3802b0dea19641c6804312ce200c24784fd03f614f2021c537191a10a42a980810c860c5476181091a52007a016c6f50cb23322012c025005a1bd40c588be806b40ec0414025938e00ac37a83171ece0e340128f55098a313c2478a3104762394529402d938e00ac0c5802d0e9a0024200874f125e028a016c0210316271c01586f50b4e41844cf85c71992190c29a8c4f0396091c247831519c2003419540259ece104a005c2f30016009488b80250de6002c1798035229e010c0e382470aa215545ae802c8087009400582f3105e010c1a6862105e9010e005802505e6238c13b803580560bcc084402585e620bc40c400b85e620bc40c802b05e6042428c8643008614dc179802b0212002c1798021105e00ac0848519004a084c3f6800d19c201c2012c02b05e6042428c85370de626346528643004a000c02681e31dae01841468a03167e31cc00b8ee9054600d2026c2f30c8619a4379898d0a6e00ac0848519000632840778d8918e61f7c761818b167d002e4ed828f0015010e10881d90e4640ec46b86690f2500961a2802b05e6042428c802504220764391903b06960bfc46b81bb11fd009608e802b05e6042428c810d1aba1bcc29b80030c420bfc326804d0b1a010c4a681bd0116329403082c5035a3b0c01280f6809b0bcc010802b05fe1bcc67387ed0099020e81288d680fb1d7c46b404b807e360a023c555061e094a00bc04b008e005c0c5405987fa0bf43df4017802e16d41ce853700b202ac37988d70c863294033899907fa07540e6829706a20422038c04d1711014602c911680971964023c6f300b222aa021c2090fb100ee024820d00ce0ff201bc65b1d1218848a640258de616346b3911b18e5005e01086f3002e00dc01287ad033e065412a86cd007604246c4905b08c6020a01dc0590de619642e040258c3a01c401d8e54802f005c02c86f3004211b4239803d1b1206142e0401780b200840128017002a3a440218cc70de6005403881bd002233fc05580030b822b2c29b86591c5a329408480fb00c22692012c0470de600846638071037a009402585350a6e349c32c8e2b159604240b7838b1349012e3798047198e01642e04047808e0144084831900a2011c025847680e31b2c30f813280d343f4129401d8746412409c801c80cf06f46528346806f054401b8e5680cb0084001809e80bf0084552404d95ca08cc50d402f9e4a27f401782bd07e627f427d864d06523c946778d0b112100be3268e8b09f6017c02689fd065211141f8846f1e4a33bc010810f08a2113479782c30532380c4fe82c3065207dc0b48cef0a2a16248298e8b005e16f41318061052e1f8c034402f93fa33bc010810f05860a6428b8589005e1f742068067066a3bbc014837701ed00be4fe8cef0042043c161829903ee17240328029005e13bc046808700dd01a608882b8805f0754199802f057101960108c87189e01c202fc60d009b008432683f1021e057c28a8517031e2364841404b8176062a00dcd950055006632a8212800b0b8c2908215002a08fa001c04b00d2006430686030bf60d9c032809503de044c00182c3000a013400d8a0f1e9200a438f404d822607bc1b38dc50a3e3a4c4138d3d04560e440148e13008a0bba002c3670226000c0f780690032025434d851f020a34f2001c11300d200643018367012a0d94150901500061a6c0a9873b1d26))) (q (q (ReplayFast.packedGroup 6 0x940038f6b1f461e141d940038166000400180d119b60efc6fb80311a5213840ae831b0fe60e4200dc2cd0002004469681710006001c23f906f0242062c00d80d105c202844fb839c8037001c40c8022802b004400040098d56113c0474001804222840128003001207e470c86e3012a025c05d8355000100260e1800703ce00940fa83ff004215dc06f8009104601745114009804a1bac1c287670f6a16a2000c6df07fe0084450883b110221a445285830cba0db445187b307be00043d886150c2e1d4c44e8877050a0c92001c009004a02dc010803b0006037c5c8400980b600240fa80ac802307d400880090cb202b2008c1710c0607d401080150036038c0c088d70c8613f433280111ade01a41898f6b16361ac424a401189fa283446b80110fde07cc0be401191ae198c0198ce10022028a00dc46d0dda05c430180211b12356c00d88d70c860f6484986630cca00bc34780d91a4a007c14682a503b9006e37680370096063400d402f909e1c2a00ac6ed02e2180c00a80b5037a198c479800311320094003802112ce021c19380ea802b1bb40b88603000e0094017907d04f623cc744906b01c60aec30d82a7002a1dcc44c402f8042235c4b386630d1e021c44c402d805a08e411d8a52803b427400e816680472e240a588290aa6231c01f80210046258406a81f910d5008e00c8828803b19340a6864d00460acc00e85408047008c0208414804700bc1f885130c9a414c27283790082008c04f83c88083011400e402f87e2144c326905309ca0de402084fb005e011c001851f037218a4896810b08fa040c2fc8cc50a8202341eb8057015603042de81d2808f1144728402f87e2144c326905309ca0de40ed8c5304a23a4a00ec3f10a3200ba002c0050a32012403a8d46800b001400e807d0dde1714493801900d500760238021000603240108d8f008e001400e806b804a2e8200ec5b10b120fc44e5858b0042007482b402f805e0422023c0470182012601280050dde00846468458808f011c03a856f00320f5a023c0050dde17142c38c8d004204242e4911e800b0014023802f008a0422023c065000a016c010810900d605a40ac82df021e031c82985b5018616e40128f2f08460fb4442811b031500160108003013e009406389e909fa14641f885b5000616e437780cd01961c8c0238005037a198c1da82ed0cf228d2023c0c713d213f42dc80cb0922016c31c80250a320fc482980210592011c6c8801f17120124442881902460b2a065c5b90a320fc406580cd86ba3fc2065c0250b7234741d940c98bc20422063c5b500f9030e27284e709c209bc74540c1818600945d280c102a5030e06080451005030601080c1004a001c01580210249030606080c30292038a060c03b0181030e49781f5007e00944b0815a818300fc6fb8e730482038c0238212817f27a469286f30952276c4c640bd89be139c2a988c4816300940c940798afa01e2040c803016101fe00390c9017a01fc369800708fa189c73c818b0fa6154c14a850104f501fe36980bd0102001c647847d0c4e351c03f40bd8c1a2212040c007010211f205ac8a700d20cc2040c62b0d8602ec040409d89c6199a03dc2b101e1018e012908680a7008404f8009004a03040108031013a01ec6848cff016a02fc0f7822100c613943d2805280c700c40108d09013a01ec05e81ef19fe088466e8d6f19463d245ae8e951fb2002401280bf1f3a005c0318299171225f404781af1b16021c21b845505f103060058b88817f33746b785c2816b35bc66e81c8813313f400483d680b73d44022c02513fa011450d40479a52062a022c02100b61fc2002c6c3000900ce1608406804f0ca42a0401b8dda09fa00cc9fd004a2e2400c801b008e224200cc027003627f429680191d1200cc379860e8067009c00d89fd0a5a011426e8032808b27f40138019005614b40128163000e0b3404c804508121a842a9813710061292022c027003627f42968e75006734dc3a1402793fa14b400c802b02c613e401986430ca6091c0138045146d00ce27c8a5b0056058c00380250a82351c2db8515154a0ad412e82b8803700ac4fe8117003613e441b401b816a000c735802b000e27f401985c902c614b400c82c905163c3400d818b1a52181a00dc025174a21447f9801b1bba364a05ac02b02b2011c4fe8033145214b400c81630f360dbc1664033805627f42968019004a058c00385c90aee19f47398d93059a0d747868d290065011e2968025003227f40158d0b1c1e200400381630d2e1b0c73a86d90b9200cc05a801b1b26011c69440b58056001c08784ec808b0b1c52d81910c860c4a013c02700ce27e200cc08d01c600ac00380c1003216ec20a401989fe00ac02280c1017e05b405a80190aa209dc6be401989fe195400c895f1ef60a4c0c540c1805602fc1e3804509fe05b405a837b1cd6257c16d40b589ca02d410a40bf804a011469583c70d3a1a6c15c40b589ce175c6cc4085810a3aec45880b4810b00840428108816b009401085530ade23340f6858b04da22ec1ff80b5025902ee04a8f66816b342c20a403b804200ea058c415174901be86382ea80cf07d437985350a6e043c03582df0c9a190c32c80670b6a17b41c98117047d019e32181f500d611c42e485370a6a1bcc033806f0b8a) (ReplayFast.packedGroup 5 0xf401081090afa018a008c01103de0a7408440218b1a3c7c6858065006a32646a4806d0042014c16681670066027412940218b1a3c7c820401f8c260084721879a8003009401880010dee00a2000c04d000200e4685804c8003013400c858b0dee00bc685801f05c6078c011800108f9007e650828308f9000600083090e4e00ac00f88bd004e0f641bf402780021c9c00f88bd00560c240168030803f1bdc02b801900f22082000c30907c2013c31580010316007c01786f7105e06f40128037009211b402580271a0a3fa41f183b280970c24417803700561c9c025857d00b9012618480010dee00bc00f818b00b204ec41f87270c5611fc0308023837a41cc011866b00910186184802f105e0f042618c3c80b3149c18487270c560004015801f005e1bdc025882f037a00dc2be805d08fe038402c405d9d3e013c221830480b30f0426182d08037006c04c4057800625e202ac1131191013e001804d804a00c2025c00304e501262488c6100c201ba01ecdf71b21007e00f803c808f007c4bb4041803e101201fc01f098900ee00f809a806f007c04f403380ca013a018c01f0101006e797801a805f0d8c022909a8053000c4554023a0e6156c02c402186160046097801120d100060008414803f00840128001117a2e92008c021002210140484011802a20bc0118015105e007c35e88a3111a1ba401087f107fe000c02a8025002203140ac80a5014e2a942fc886918aa0fd42c2402391460c0c446401f8d7a00842e4801f022e02240f7811300be37cc01181e120a6094c6948018804700945c48ae5046a2eaa00fc82f0006343c88b802518c22244353401b8112038a00ac0190b16005400b802902e6321a00ac067002900667f9818b0121005600188b8802322343f880a91129002600185c4800f170c001c003000e0ffc7f980bd0022410c0044011800e0ffc0018ff30b160084055840f017a03042b786ef0cc600441bb81bd010a0a52008c0031bd602f42c5856f0cc621040ab4009800602c2003c019004a000c47b8ba48007030400180190b16001c06084f90b6e01344908551062a01bc6308108800f0304003857d0211001e2c580c1017237841cd8c61000e16ec10b85012275001e06080928007416c00c81088003000403980010022000c000802506c6002400380148013000c00481f500f5001e0038818802b00842a0825e801300040b880c100d20c4c038801100fd000e00380030002030435581f5002a41bc07840038036000469681f5000e0084008854108fa11fc0018069102e020c40c88668007000405a801b00221aac003847f08fa00240c5800303ea)) (q (ReplayFast.packedGroup 3 0x6428c80170016162c004800300020094007801d0026006c29b8011003e0ed200ec5190b16084c69487df0116157c516801d0021006e02183d6800f002c031801907c6001a00bc01900b6010404883e3004a002c843401580820242008c819007e02ba007c01b0a32338427e800f008500361798760801727f403b802b1a16223400a83031145002602f80450016005c37980090016003429b86cd0b1a02fc084400d80a2002e0058021008e22cc0068011006d00360058021008e32cc23780250b1a3c7c64580b9004600348438ff5020e00da011c0550075002e0128b8900161eb2010c47f0042086445980110212) (q (ReplayFast.packedGroup 1 0x941d940018016005c084801900020f8c00a4001800e006428c80170016162c0008d252076006c29b8019002e00943ef8b89001a2242000c007000a) (ReplayFast.packedGroup 0 0x4a00c400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28802 : (runProg 6 (evenMask 217) (s28802,get4 s28802 0) p28802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  intro h22 h34 h36 h48 h84 h86 h88 h90 h98 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u20 := (R (R (R (R (R Z5204 u22 22) u48 48) u84 84) u86 86) u112 112)
  have u38 := (R (R (R (R (R Z5386 u22 22) u48 48) u86 86) u102 102) u112 112)
  have good : Claims4 f s28802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4894 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R Z6765 u88 88),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 (R u36 Z2031 36) 38),(R (R Z7689 u34 34) u98 98),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,Z3003⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R (R Z6993 u34 34) u98 98),Z1202,Z1202⟩,Z2295,Z3201⟩,⟨⟨(R Z480 u26 26),(R (R Z5848 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u20 Z1411 20),(R (R Z7238 u34 34) u98 98),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u113 Z2574 113),Z3323⟩,⟨⟨(R u79 Z659 79),(R Z6400 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1628,(R Z7497 u88 88),Z1628,Z1628⟩,(R u63 Z2811 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z975 20),(R Z6803 u88 88),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z2109 u33 33),(R (R Z7740 u34 34) u98 98),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),(R Z7086 u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,Z2348,Z3223⟩,⟨⟨(R u90 Z505 90),(R (R Z5915 u34 34) u98 98),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,Z7280,Z1452,Z1452⟩,(R u113 Z2635 113),Z3452⟩,⟨⟨Z710,(R (R Z6534 u34 34) u98 98),Z710,Z710⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R (R Z7522 u34 34) u88 88) u98 98),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2872,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5091,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z994 20),(R (R Z6839 u34 34) u98 98),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2155,(R (R Z7765 u34 34) u98 98),Z2155,Z2155⟩,(R u108 Z3100 108)⟩,⟨⟨Z353,Z5660,Z353,Z353⟩,⟨(R u90 Z1334 90),(R (R Z7135 u34 34) u98 98),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R (R Z2398 u102 102) u112 112),(R u127 Z3248 127)⟩,⟨⟨Z567,(R Z6114 u88 88),Z567,Z567⟩,⟨Z1497,(R (R Z7343 u34 34) u98 98),Z1497,Z1497⟩,(R (R Z2698 u84 84) u100 100),Z3543⟩,⟨⟨(R u15 Z731 15),(R (R Z6567 u34 34) u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7549 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2907 u88 88),Z3848⟩⟩,⟨⟨⟨Z178,(R (R Z5316 u22 22) u86 86),Z178,Z178⟩,⟨Z1171,(R (R Z6891 u34 34) u98 98),Z1171,Z1171⟩,(R u108 Z2223 108),(R u127 Z3152 127)⟩,⟨⟨Z406,(R (R Z5747 u48 48) u112 112),Z406,Z406⟩,⟨Z1381,(R Z7203 u88 88),Z1381,Z1381⟩,(R u113 Z2527 113),(R u63 Z3265 63)⟩,⟨⟨Z605,Z6283,Z605,Z605⟩,⟨(R u90 Z1538 90),(R Z7405 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2753,Z3614⟩,⟨⟨(R u79 Z755 79),(R Z6734 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,(R (R Z7594 u34 34) u98 98),Z2002,Z2002⟩,(R u113 Z2958 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4917 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,Z6772,Z960,Z960⟩,⟨Z2066,(R (R Z7694 u34 34) u98 98),Z2066,Z2066⟩,Z3008⟩,⟨⟨(R u65 Z238 65),(R (R Z5366 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6998 u34 34) u98 98),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,Z2328,Z3209⟩,⟨⟨(R u90 Z488 90),(R (R Z5857 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1421 90),(R (R Z7248 u34 34) u98 98),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u49 Z2596 49),Z3372⟩,⟨⟨Z688,(R (R Z6454 u34 34) u98 98),Z688,Z688⟩,⟨Z1645,(R (R (R Z7502 u34 34) u88 88) u98 98),Z1645,Z1645⟩,(R u127 Z2837 127),Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z6812,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2115,(R (R Z7746 u34 34) u98 98),Z2115,Z2115⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5416 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),(R Z7093 u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u38 Z2365 38),Z3227⟩,⟨⟨(R u15 Z531 15),(R Z5974 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R Z7308 u88 88),Z1479,Z1479⟩,Z2652,Z3465⟩,⟨⟨Z714,(R (R Z6540 u34 34) u98 98),Z714,Z714⟩,⟨(R u36 Z1824 36),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2882,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z6844 u34 34) u98 98),Z1063,Z1063⟩,⟨Z2168,Z7812,Z2168,Z2168⟩,Z3108⟩,⟨⟨Z383,(R (R Z5694 u48 48) u112 112),Z383,Z383⟩,⟨(R u90 Z1338 90),Z7167,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3252 127)⟩,⟨⟨(R Z588 u44 44),Z6156,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1504,(R (R Z7355 u34 34) u98 98),Z1504,Z1504⟩,(R u49 Z2706 49),Z3560⟩,⟨⟨(R u79 Z742 79),Z6700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1926 38),(R Z7555 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R Z2911 u88 88),Z3859⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z6936 u34 34) u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2230,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z434 65),Z5752,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z7208 u88 88),Z1388,Z1388⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u63 Z3271 63)⟩,⟨⟨(R u108 Z609 108),(R Z6350 u88 88),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1550 u86 86),(R (R Z7413 u34 34) u98 98),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u38 Z2770 38),Z3618⟩,⟨⟨(R u15 Z761 15),Z6744,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R (R Z7644 u34 34) u98 98),Z2009,Z2009⟩,(R Z2987 u26 26),(R (R Z4752 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4941 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z6779 u88 88),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7717,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3012⟩,⟨⟨(R u38 Z262 38),(R (R Z5371 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1267 90),(R Z7039 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2338,Z3214⟩,⟨⟨Z496,(R (R Z5864 u48 48) u112 112),Z496,Z496⟩,⟨Z1427,(R (R Z7253 u34 34) u98 98),Z1427,Z1427⟩,(R u49 Z2610 49),Z3415⟩,⟨⟨Z694,Z6483,Z694,Z694⟩,⟨(R Z1656 u88 88),(R Z7510 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2847 127),Z3706⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5054,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z983 20),Z6822,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2131 u97 97),(R (R Z7752 u34 34) u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3086⟩,⟨⟨(R u79 Z334 79),Z5491,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1326 90),Z7121,(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R Z2371 u48 48),(R u63 Z3233 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5991 u34 34) u98 98),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1483,(R Z7313 u88 88),Z1483,Z1483⟩,(R u36 (R u20 Z2666 20) 36),Z3496⟩,⟨⟨Z718,(R (R Z6548 u34 34) u98 98),Z718,Z718⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),(R Z7535 u88 88),(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,Z2886,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5168 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6859,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u108 Z2178 108),(R u108 Z3113 108)⟩,⟨⟨Z394,Z5706,Z394,Z394⟩,⟨Z1343,Z7177,Z1343,Z1343⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3256 127)⟩,⟨⟨Z593,(R (R Z6194 u34 34) u98 98),Z593,Z593⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z7361 u34 34) u98 98),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2731 113),Z3579⟩,⟨⟨(R u79 Z746 79),Z6715,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1933 38),(R Z7564 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u113 Z2940 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5340 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1188 20),(R Z6952 u88 88),(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R u108 Z2278 108),Z3175⟩,⟨⟨(R u65 Z446 65),(R (R Z5832 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z7213 u88 88),Z1393,Z1393⟩,(R u49 Z2545 49),(R u127 Z3294 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7444 u34 34) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2800 u102 102),Z3644⟩,⟨⟨(R u79 Z786 79),Z6752,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,(R (R Z7649 u34 34) u98 98),Z2019,Z2019⟩,(R Z2991 u26 26),(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4950 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z971 20),(R Z6795 u88 88),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2104 u33 33),(R (R Z7735 u34 34) u98 98),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z5399 u22 22) u48 48) u86 86) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1287 u81 81),(R (R Z7072 u34 34) u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2343,Z3219⟩,⟨⟨Z500,Z5895,Z500,Z500⟩,⟨(R u90 Z1436 90),Z7265,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2624 113),Z3432⟩,⟨⟨Z705,(R (R Z6496 u34 34) u98 98),Z705,Z705⟩,⟨(R Z1791 u33 33),(R Z7516 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2855,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5081 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z987 20),(R (R Z6829 u34 34) u98 98),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2136,(R (R Z7757 u34 34) u98 98),Z2136,Z2136⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z343 79),(R (R Z5639 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),(R (R Z7130 u34 34) u98 98),(R u90 Z1330 90),(R u90 Z1330 90)⟩,Z2393,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z6062 u34 34) u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R (R Z7333 u34 34) u98 98),Z1493,Z1493⟩,(R Z2694 u100 100),Z3522⟩,⟨⟨Z722,(R (R Z6559 u34 34) u98 98),Z722,Z722⟩,⟨(R Z1897 u33 33),(R Z7543 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2897,Z3832⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5189 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1130,Z6878,Z1130,Z1130⟩,(R Z2214 u44 44),(R u108 Z3117 108)⟩,⟨⟨(R Z402 u88 88),Z5735,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1370,Z7185,Z1370,Z1370⟩,(R u49 Z2518 49),(R u127 Z3260 127)⟩,⟨⟨(R u108 Z600 108),(R (R Z6254 u34 34) u98 98),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1530,Z7381,Z1530,Z1530⟩,(R u113 Z2739 113),Z3601⟩,⟨⟨(R u79 Z750 79),(R (R Z6721 u34 34) u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1940 38),(R (R Z7589 u34 34) u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2952 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5349 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R (R Z6972 u34 34) u98 98),Z1192,Z1192⟩,(R (R u108 Z2291 108) u112 112),Z3196⟩,⟨⟨(R u65 Z452 65),(R (R Z5843 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z7231,Z1401,Z1401⟩,(R u113 Z2568 113),(R Z3316 u112 112)⟩,⟨⟨(R u79 Z648 79),(R Z6375 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7450 u34 34) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2804 u86 86) u102 102),Z3660⟩,⟨⟨(R u79 Z792 79),Z6760,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,Z7671,Z2027,Z2027⟩,Z2997,(R (R Z4855 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4898 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z6767,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R u38 (R u36 Z2042 36) 38),(R (R Z7690 u34 34) u98 98),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z232 65),(R (R Z5360 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1206 u22 22),(R (R Z6994 u34 34) u98 98),(R Z1206 u22 22),(R Z1206 u22 22)⟩,Z2300,Z3202⟩,⟨⟨(R Z483 u26 26),(R (R Z5849 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u20 Z1412 20),Z7241,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2576 113),Z3324⟩,⟨⟨(R u79 Z660 79),(R (R Z6411 u34 34) u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z7498 u88 88),Z1629,Z1629⟩,(R u63 Z2815 63),Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5008 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R Z6804 u88 88),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2110,(R (R Z7741 u34 34) u98 98),Z2110,Z2110⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1319 90),(R Z7088 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u38 Z2353 38),Z3224⟩,⟨⟨Z507,Z5962,Z507,Z507⟩,⟨Z1454,Z7287,Z1454,Z1454⟩,(R u113 Z2636 113),Z3454⟩,⟨⟨Z711,(R (R Z6535 u34 34) u98 98),Z711,Z711⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z7523 u34 34) u88 88) u98 98),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2875,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z6840 u34 34) u98 98),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u108 Z2163 108),(R (R Z7766 u34 34) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z365,Z5661,Z365,Z365⟩,⟨(R u90 Z1335 90),(R (R Z7136 u34 34) u98 98),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R (R Z2400 u102 102) u112 112),(R u127 Z3249 127)⟩,⟨⟨Z576,(R (R Z6131 u34 34) u98 98),Z576,Z576⟩,⟨Z1499,Z7344,Z1499,Z1499⟩,(R (R Z2699 u84 84) u100 100),Z3547⟩,⟨⟨(R u15 Z734 15),(R (R Z6568 u34 34) u98 98),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7550 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2908 u88 88),Z3849⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5319 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1174,Z6898,Z1174,Z1174⟩,(R u108 Z2224 108),(R u127 Z3153 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5749 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z7204 u88 88),Z1382,Z1382⟩,(R u113 Z2530 113),(R u63 Z3266 63)⟩,⟨⟨(R u108 Z606 108),(R (R Z6310 u34 34) u98 98),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 Z1539 90),(R Z7407 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u38 Z2756 38),Z3615⟩,⟨⟨(R u79 Z757 79),Z6735,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,(R (R Z7596 u34 34) u98 98),Z2004,Z2004⟩,Z2961,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4937 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z961,Z6776,Z961,Z961⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z7695 u34 34) u98 98),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u90 Z3009 90)⟩,⟨⟨(R u65 Z239 65),(R (R Z5368 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R (R Z6999 u34 34) u98 98),(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2329,Z3211⟩,⟨⟨Z489,(R (R Z5858 u48 48) u112 112),Z489,Z489⟩,⟨(R u90 Z1423 90),(R (R Z7249 u34 34) u98 98),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2597 49),Z3375⟩,⟨⟨Z689,(R (R Z6455 u34 34) u98 98),Z689,Z689⟩,⟨(R Z1653 u88 88),(R Z7504 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2840 127),Z3701⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5043 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z6815,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2116,(R (R Z7747 u34 34) u98 98),Z2116,Z2116⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5417 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),(R (R Z7097 u34 34) u98 98),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u38 Z2366 38),Z3228⟩,⟨⟨(R u79 Z539 79),(R Z5975 u88 88),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1480,(R Z7309 u88 88),Z1480,Z1480⟩,(R u20 Z2654 20),Z3488⟩,⟨⟨Z715,(R (R Z6543 u34 34) u98 98),Z715,Z715⟩,⟨(R u36 Z1825 36),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2883,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5144 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z6845 u34 34) u98 98),Z1064,Z1064⟩,Z2169,(R u108 Z3109 108)⟩,⟨⟨Z386,(R (R Z5698 u48 48) u112 112),Z386,Z386⟩,⟨(R u90 Z1339 90),Z7170,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3253 127)⟩,⟨⟨(R Z589 u44 44),Z6164,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R (R Z7356 u34 34) u98 98),Z1510,Z1510⟩,(R u49 Z2707 49),Z3561⟩,⟨⟨(R u79 Z743 79),Z6712,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1927 38),(R Z7561 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u49 Z2920 49),Z3860⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5324 u22 22) u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1180 u88 88),(R Z6948 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2241,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5819 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z7209 u88 88),Z1389,Z1389⟩,Z2541,(R u63 Z3273 63)⟩,⟨⟨(R u108 Z610 108),(R Z6354 u88 88),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7434 u34 34) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2775 u22 22),Z3619⟩,⟨⟨(R u15 Z764 15),Z6745,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2010,(R (R Z7645 u34 34) u98 98),Z2010,Z2010⟩,(R Z2988 u26 26),(R (R Z4764 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4945 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z6783 u34 34) u98 98),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7727,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3018⟩,⟨⟨(R Z268 u22 22),(R (R Z5372 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1268 90),(R (R Z7043 u34 34) u98 98),(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2339,Z3215⟩,⟨⟨(R u90 Z497 90),(R (R Z5865 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1430,(R (R Z7254 u34 34) u98 98),Z1430,Z1430⟩,(R u113 Z2621 113),Z3417⟩,⟨⟨Z695,Z6488,Z695,Z695⟩,⟨(R Z1657 u88 88),(R (R (R Z7512 u34 34) u88 88) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z2849 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5055,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z984 20),Z6825,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2133 u97 97),(R (R Z7753 u34 34) u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z335 79),Z5606,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1327 90),Z7125,(R u90 Z1327 90),(R u90 Z1327 90)⟩,Z2380,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5992 u34 34) u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z7316 u88 88),Z1490,Z1490⟩,(R u36 (R u20 Z2667 20) 36),Z3510⟩,⟨⟨Z719,(R (R Z6555 u34 34) u98 98),Z719,Z719⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7537 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z2888,Z3828⟩⟩,⟨⟨⟨Z139,(R (R Z5174 u48 48) u112 112),Z139,Z139⟩,⟨(R (R Z1074 u81 81) u86 86),Z6866,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2181,(R u108 Z3114 108)⟩,⟨⟨Z397,Z5707,Z397,Z397⟩,⟨Z1364,(R (R Z7178 u34 34) u98 98),Z1364,Z1364⟩,(R u49 Z2511 49),(R u127 Z3257 127)⟩,⟨⟨Z594,(R (R Z6195 u34 34) u98 98),Z594,Z594⟩,⟨(R (R Z1526 u22 22) u26 26),Z7370,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u113 Z2732 113),Z3589⟩,⟨⟨(R u79 Z747 79),(R Z6717 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1934 38),(R Z7565 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2943 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5341 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1189 20),(R Z6955 u88 88),(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u108 Z2284 108),Z3177⟩,⟨⟨(R u65 Z447 65),(R (R Z5833 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z7214 u88 88),Z1394,Z1394⟩,(R u49 Z2546 49),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7445 u34 34) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2801 u86 86),Z3649⟩,⟨⟨(R u79 Z787 79),Z6753,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,(R (R Z7650 u34 34) u98 98),Z2022,Z2022⟩,Z2992,(R (R Z4796 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4951 u22 22) u86 86),Z35,Z35⟩,⟨(R u20 Z972 20),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2105 u33 33),(R (R Z7737 u34 34) u98 98),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z5400 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1315 90),(R Z7082 u88 88),(R u90 Z1315 90),(R u90 Z1315 90)⟩,Z2344,Z3220⟩,⟨⟨(R u90 Z501 90),Z5903,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1439,Z7274,Z1439,Z1439⟩,(R u113 Z2632 113),Z3434⟩,⟨⟨Z706,Z6520,Z706,Z706⟩,⟨Z1808,(R Z7518 u88 88),Z1808,Z1808⟩,Z2859,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z988 20),Z6835,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2142,(R (R Z7758 u34 34) u98 98),Z2142,Z2142⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z344 79),(R (R Z5643 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1331 90),(R (R Z7131 u34 34) u98 98),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R (R Z2395 u102 102) u112 112),(R u63 Z3241 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z6063 u34 34) u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z7336,Z1494,Z1494⟩,(R Z2695 u84 84),Z3524⟩,⟨⟨Z723,(R (R Z6560 u34 34) u98 98),Z723,Z723⟩,⟨Z1911,(R Z7544 u88 88),Z1911,Z1911⟩,Z2899,Z3842⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z5191,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨Z1154,Z6881,Z1154,Z1154⟩,(R u108 Z2217 108),Z3119⟩,⟨⟨(R Z403 u88 88),Z5736,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1371,Z7186,Z1371,Z1371⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u127 Z3261 127)⟩,⟨⟨(R u108 Z601 108),(R (R Z6255 u34 34) u98 98),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u90 Z1532 90),Z7392,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2743 113),Z3602⟩,⟨⟨(R u79 Z751 79),Z6727,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R (R Z7590 u34 34) u98 98),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u113 Z2953 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5350 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1199 20),(R (R Z6982 u34 34) u98 98),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u108 (R Z2292 u100 100) 108),Z3197⟩,⟨⟨Z455,Z5844,Z455,Z455⟩,⟨(R u20 Z1402 20),Z7234,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2569 113),Z3317⟩,⟨⟨(R u79 Z656 79),(R Z6390 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z7451 u34 34) u98 98),Z1606,Z1606⟩,(R (R Z2805 u86 86) u102 102),Z3661⟩,⟨⟨(R Z810 u112 112),Z6761,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2028,Z7682,Z2028,Z2028⟩,(R u90 Z2998 90),(R (R Z4879 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4899 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z6768,Z917,Z917⟩,⟨(R u38 (R u36 Z2043 36) 38),(R (R Z7691 u34 34) u98 98),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z233 65),(R (R Z5361 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z6995 u34 34) u98 98),Z1235,Z1235⟩,Z2326,Z3203⟩,⟨⟨(R Z484 u26 26),Z5850,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,Z7245,Z1413,Z1413⟩,(R Z2593 u98 98),Z3325⟩,⟨⟨Z669,(R (R Z6412 u34 34) u98 98),Z669,Z669⟩,⟨Z1630,(R Z7499 u88 88),Z1630,Z1630⟩,(R u63 Z2826 63),Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R Z6805 u88 88),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2112,(R (R Z7744 u34 34) u98 98),Z2112,Z2112⟩,(R u127 Z3057 127)⟩,⟨⟨Z300,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112),Z300,Z300⟩,⟨(R u90 Z1320 90),(R Z7091 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u38 Z2356 38),Z3225⟩,⟨⟨(R u15 Z518 15),Z5967,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z7290,Z1470,Z1470⟩,Z2645,Z3456⟩,⟨⟨Z712,(R (R Z6536 u34 34) u98 98),Z712,Z712⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z7524 u34 34) u88 88) u98 98),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2878,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5134 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z6841 u34 34) u98 98),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 Z2165 108),(R (R Z7767 u34 34) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3106⟩,⟨⟨Z378,(R (R Z5683 u48 48) u112 112),Z378,Z378⟩,⟨(R u90 Z1336 90),Z7155,(R u90 Z1336 90),(R u90 Z1336 90)⟩,Z2401,(R u127 Z3250 127)⟩,⟨⟨Z579,(R (R Z6132 u34 34) u98 98),Z579,Z579⟩,⟨Z1500,Z7346,Z1500,Z1500⟩,Z2700,Z3553⟩,⟨⟨(R u15 Z737 15),Z6619,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7551 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R Z2909 u88 88),Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5320 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z6907 u34 34) u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u108 Z2225 108),(R u127 Z3154 127)⟩,⟨⟨(R u1 Z415 1),Z5750,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,(R (R (R Z7205 u34 34) u88 88) u98 98),Z1383,Z1383⟩,(R u113 Z2531 113),(R u63 Z3268 63)⟩,⟨⟨(R u108 Z607 108),(R (R Z6311 u34 34) u98 98),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1542,(R Z7408 u88 88),Z1542,Z1542⟩,(R u38 Z2761 38),Z3616⟩,⟨⟨Z758,Z6737,Z758,Z758⟩,⟨Z2006,(R (R Z7633 u34 34) u98 98),Z2006,Z2006⟩,Z2965,(R (R Z4735 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4939 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z963,Z6777,Z963,Z963⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z7696 u34 34) u98 98),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u90 Z3010 90)⟩,⟨⟨Z247,(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112),Z247,Z247⟩,⟨(R u90 Z1264 90),(R (R Z7000 u34 34) u98 98),(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2330,Z3212⟩,⟨⟨(R u90 Z491 90),(R (R Z5859 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R (R Z7250 u34 34) u98 98),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2598 49),Z3397⟩,⟨⟨Z690,(R (R Z6456 u34 34) u98 98),Z690,Z690⟩,⟨(R Z1654 u88 88),(R Z7505 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2841 127),Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5047 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z981 20),Z6817,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2121,(R (R Z7750 u34 34) u98 98),Z2121,Z2121⟩,Z3068⟩,⟨⟨(R u79 Z328 79),Z5457,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),(R (R Z7108 u34 34) u98 98),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2367,Z3229⟩,⟨⟨(R u79 Z543 79),Z5982,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1481,(R (R (R Z7310 u34 34) u88 88) u98 98),Z1481,Z1481⟩,(R u36 Z2664 36),Z3491⟩,⟨⟨Z716,(R (R Z6544 u34 34) u98 98),Z716,Z716⟩,⟨(R u36 Z1828 36),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2884,Z3814⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5145,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z6846 u34 34) u98 98),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u108 Z2174 108),(R u108 Z3111 108)⟩,⟨⟨Z390,(R (R Z5702 u48 48) u112 112),Z390,Z390⟩,⟨(R u90 Z1340 90),(R Z7174 u88 88),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3254 127)⟩,⟨⟨(R Z590 u44 44),(R Z6178 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,(R (R Z7359 u34 34) u98 98),Z1516,Z1516⟩,(R u49 Z2719 49),Z3572⟩,⟨⟨(R u79 Z744 79),Z6713,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1928 38),(R Z7562 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u49 Z2921 49),Z3861⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5325 u22 22) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1181,(R (R (R Z6949 u34 34) u88 88) u98 98),Z1181,Z1181⟩,(R u108 Z2271 108),(R u127 Z3165 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5824 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z7211 u88 88),Z1390,Z1390⟩,(R u49 Z2542 49),(R u127 Z3291 127)⟩,⟨⟨(R u108 Z611 108),(R Z6356 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7436,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2781,Z3620⟩,⟨⟨(R u15 Z766 15),Z6748,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R (R Z7646 u34 34) u98 98),Z2015,Z2015⟩,(R Z2989 u26 26),(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4948 u22 22) u48 48) u86 86) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z6793 u88 88),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z7733 u34 34) u98 98),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u63 Z3024 63)⟩,⟨⟨Z275,(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112),Z275,Z275⟩,⟨Z1273,(R (R Z7058 u34 34) u98 98),Z1273,Z1273⟩,Z2340,Z3217⟩,⟨⟨Z498,(R (R Z5869 u48 48) u112 112),Z498,Z498⟩,⟨(R u90 Z1432 90),(R (R Z7255 u34 34) u98 98),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u113 Z2622 113),Z3418⟩,⟨⟨Z702,(R (R Z6494 u34 34) u98 98),Z702,Z702⟩,⟨Z1765,(R Z7513 u88 88),Z1765,Z1765⟩,(R u127 Z2850 127),Z3742⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5073 u22 22) u86 86),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u20 Z985 20),Z6826,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2134 u97 97),(R (R Z7755 u34 34) u98 98),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3093⟩,⟨⟨(R u79 Z340 79),(R (R Z5628 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1328 90),(R (R Z7128 u34 34) u98 98),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2381,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z551 79),Z6032,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z7317 u88 88),Z1491,Z1491⟩,Z2678,Z3517⟩,⟨⟨Z720,(R (R Z6556 u34 34) u98 98),Z720,Z720⟩,⟨(R u38 Z1873 38),(R Z7539 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2891,Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z5179 u48 48) u112 112),Z141,Z141⟩,⟨(R Z1075 u81 81),Z6871,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R Z2187 u98 98),Z3115⟩,⟨⟨(R Z400 u88 88),(R (R Z5728 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,Z7181,Z1366,Z1366⟩,(R u49 Z2514 49),(R u127 Z3258 127)⟩,⟨⟨(R u108 Z595 108),(R (R Z6196 u34 34) u98 98),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1527 90),Z7374,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u113 Z2733 113),Z3595⟩,⟨⟨(R u79 Z748 79),Z6719,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1938 38),(R (R Z7568 u34 34) u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u113 Z2946 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5345 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R Z6956 u88 88),Z1190,Z1190⟩,(R (R u108 (R Z2289 u100 100) 108) u112 112),Z3194⟩,⟨⟨(R u65 Z449 65),(R (R Z5834 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1399 20),(R (R Z7217 u34 34) u98 98),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2548 49),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z6364 u34 34) u88 88) u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7447 u34 34) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2802 u86 86) u102 102),Z3654⟩,⟨⟨(R u79 Z789 79),(R (R Z6754 u34 34) u98 98),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2024,(R (R Z7651 u34 34) u98 98),Z2024,Z2024⟩,Z2994,(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R Z6799 u88 88),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2107 u33 33),(R (R Z7738 u34 34) u98 98),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1316 90),(R Z7084 u88 88),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2345,Z3221⟩,⟨⟨(R u90 Z502 90),Z5907,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1445 u84 84),Z7275,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2633 113),Z3437⟩,⟨⟨Z707,Z6528,Z707,Z707⟩,⟨Z1809,(R Z7519 u88 88),Z1809,Z1809⟩,Z2870,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5085 u22 22) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z989 20),Z6836,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2143,(R (R Z7763 u34 34) u98 98),Z2143,Z2143⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z346 79),(R (R Z5647 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1332 90),(R (R Z7133 u34 34) u98 98),(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R (R Z2396 u102 102) u112 112),(R u63 Z3242 63)⟩,⟨⟨Z562,(R (R Z6064 u34 34) u98 98),Z562,Z562⟩,⟨Z1495,Z7340,Z1495,Z1495⟩,(R (R Z2696 u84 84) u100 100),Z3525⟩,⟨⟨(R u15 Z727 15),(R (R Z6563 u34 34) u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,(R Z7546 u88 88),Z1912,Z1912⟩,Z2902,Z3845⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z5192,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1167,Z6882,Z1167,Z1167⟩,(R u108 Z2218 108),(R u63 Z3128 63)⟩,⟨⟨(R Z404 u88 88),(R (R Z5739 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1375,(R Z7188 u88 88),Z1375,Z1375⟩,(R u113 Z2525 113),(R u127 Z3263 127)⟩,⟨⟨Z602,(R (R Z6256 u34 34) u98 98),Z602,Z602⟩,⟨(R u90 Z1533 90),Z7396,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2744 113),Z3604⟩,⟨⟨(R u79 Z752 79),Z6728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z7591 u34 34) u98 98),Z1977,Z1977⟩,(R u113 Z2955 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5352 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1200 20),Z6989,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R (R u108 (R Z2293 u100 100) 108) u112 112),Z3199⟩,⟨⟨Z459,Z5845,Z459,Z459⟩,⟨(R u20 Z1403 20),Z7235,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2571 113),Z3318⟩,⟨⟨(R u79 Z657 79),(R Z6396 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,(R (R (R Z7491 u34 34) u88 88) u98 98),Z1617,Z1617⟩,Z2806,Z3665⟩,⟨⟨Z864,Z6762,Z864,Z864⟩,⟨Z2029,Z7685,Z2029,Z2029⟩,(R u90 Z3001 90),(R (R Z4885 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4900 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z922 20),(R (R Z6769 u34 34) u98 98),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u36 Z2049 36),(R (R Z7693 u34 34) u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u90 Z3007 90)⟩,⟨⟨(R u65 Z237 65),(R (R Z5365 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6997 u34 34) u98 98),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2327,Z3208⟩,⟨⟨Z486,(R (R Z5853 u48 48) u112 112),Z486,Z486⟩,⟨(R u20 Z1414 20),Z7246,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2594,Z3327⟩,⟨⟨Z671,Z6439,Z671,Z671⟩,⟨Z1631,(R Z7501 u88 88),Z1631,Z1631⟩,(R u127 Z2834 127),Z3697⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5032 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z978 20),(R (R Z6808 u34 34) u98 98),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2113,(R (R Z7745 u34 34) u98 98),Z2113,Z2113⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5415 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),(R Z7092 u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u38 Z2357 38),Z3226⟩,⟨⟨(R u15 Z519 15),Z5971,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,Z7291,Z1478,Z1478⟩,Z2647,Z3463⟩,⟨⟨Z713,(R (R Z6539 u34 34) u98 98),Z713,Z713⟩,⟨(R Z1817 u97 97),(R (R (R Z7525 u34 34) u88 88) u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2880,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5135,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z6842 u34 34) u98 98),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 Z2166 108),(R (R Z7768 u34 34) u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z380,(R (R Z5689 u48 48) u112 112),Z380,Z380⟩,⟨(R u90 Z1337 90),Z7156,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3251 127)⟩,⟨⟨(R Z587 u44 44),Z6140,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1503,Z7350,Z1503,Z1503⟩,(R u49 Z2701 49),Z3557⟩,⟨⟨(R u15 Z741 15),Z6696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u97 97),(R Z7553 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2910 u88 88),Z3858⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5322 u22 22) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z6922 u34 34) u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2229,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z426 1),Z5751,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,(R Z7207 u88 88),Z1387,Z1387⟩,(R u113 Z2534 113),(R u63 Z3269 63)⟩,⟨⟨Z608,(R (R Z6312 u34 34) u98 98),Z608,Z608⟩,⟨(R u90 Z1545 90),(R Z7409 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u38 Z2767 38),Z3617⟩,⟨⟨(R u15 Z759 15),(R (R Z6738 u34 34) u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,(R (R Z7643 u34 34) u98 98),Z2007,Z2007⟩,Z2977,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4940 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z6778,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7705,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u90 Z3011 90)⟩,⟨⟨(R u38 Z256 38),(R (R Z5370 u22 22) u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1265 90),Z7031,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2331,Z3213⟩,⟨⟨(R u90 Z495 90),(R (R Z5863 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1426,(R (R Z7251 u34 34) u98 98),Z1426,Z1426⟩,(R u49 Z2608 49),Z3412⟩,⟨⟨Z691,Z6479,Z691,Z691⟩,⟨Z1655,(R Z7509 u88 88),Z1655,Z1655⟩,(R u127 Z2846 127),Z3704⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5051 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z982 20),(R (R Z6819 u34 34) u98 98),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2130 u97 97),(R (R Z7751 u34 34) u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3071⟩,⟨⟨(R u79 Z331 79),(R (R Z5484 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1325 90),(R (R Z7118 u34 34) u98 98),(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u38 Z2368 38),(R u63 Z3232 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z5990 u34 34) u98 98),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1482,(R Z7312 u88 88),Z1482,Z1482⟩,(R u20 Z2665 20),Z3493⟩,⟨⟨Z717,(R (R Z6547 u34 34) u98 98),Z717,Z717⟩,⟨(R u36 Z1837 36),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2885,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5146,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z6847 u34 34) u98 98),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u108 Z2175 108),Z3112⟩,⟨⟨Z392,(R (R Z5704 u48 48) u112 112),Z392,Z392⟩,⟨Z1341,Z7176,Z1341,Z1341⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3255 127)⟩,⟨⟨(R Z591 u44 44),Z6186,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z7360 u34 34) u98 98),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u113 Z2727 113),Z3575⟩,⟨⟨(R u79 Z745 79),Z6714,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),(R Z7563 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2932 49),Z3862⟩⟩,⟨⟨⟨Z194,(R (R Z5326 u22 22) u86 86),Z194,Z194⟩,⟨(R u20 Z1187 20),(R Z6951 u88 88),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u108 Z2272 108),(R u127 Z3166 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5828 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z7212 u88 88),Z1392,Z1392⟩,(R u49 Z2543 49),(R u127 Z3292 127)⟩,⟨⟨Z612,(R Z6358 u88 88),Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7437,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2790,Z3642⟩,⟨⟨(R u79 Z785 79),(R Z6750 u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,(R (R Z7648 u34 34) u98 98),Z2016,Z2016⟩,(R Z2990 u26 26),(R (R Z4788 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4949 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),(R Z6794 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R (R Z7734 u34 34) u98 98),Z2083,Z2083⟩,(R u63 Z3025 63)⟩,⟨⟨Z284,(R (R Z5394 u22 22) u86 86),Z284,Z284⟩,⟨Z1274,(R Z7068 u88 88),Z1274,Z1274⟩,Z2342,Z3218⟩,⟨⟨(R u90 Z499 90),(R (R Z5870 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1433 90),(R (R Z7256 u34 34) u98 98),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2623 113),Z3420⟩,⟨⟨Z704,(R (R Z6495 u34 34) u98 98),Z704,Z704⟩,⟨(R u36 Z1770 36),(R Z7515 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2852 127),Z3747⟩⟩,⟨⟨⟨Z88,(R (R Z5077 u22 22) u86 86),Z88,Z88⟩,⟨(R u20 Z986 20),Z6827,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2135 u97 97),(R (R Z7756 u34 34) u98 98),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z341 79),(R (R Z5634 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1329 90),(R (R Z7129 u34 34) u98 98),(R u90 Z1329 90),(R u90 Z1329 90)⟩,Z2384,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z6061 u34 34) u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R (R Z7322 u34 34) u98 98),Z1492,Z1492⟩,Z2684,Z3521⟩,⟨⟨Z721,(R (R Z6558 u34 34) u98 98),Z721,Z721⟩,⟨(R u38 Z1880 38),(R Z7540 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z2896,Z3830⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5183 u48 48) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1129,Z6873,Z1129,Z1129⟩,Z2189,(R u108 Z3116 108)⟩,⟨⟨Z401,(R (R Z5734 u48 48) u112 112),Z401,Z401⟩,⟨Z1369,Z7184,Z1369,Z1369⟩,(R u49 Z2515 49),(R u127 Z3259 127)⟩,⟨⟨Z599,Z6228,Z599,Z599⟩,⟨Z1529,Z7379,Z1529,Z1529⟩,(R u113 Z2738 113),Z3598⟩,⟨⟨(R u79 Z749 79),Z6720,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1939 38),(R (R Z7588 u34 34) u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u113 Z2947 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1191,(R Z6957 u88 88),Z1191,Z1191⟩,(R (R u108 (R Z2290 u100 100) 108) u112 112),Z3195⟩,⟨⟨(R u65 Z450 65),(R (R Z5839 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,(R (R Z7228 u34 34) u98 98),Z1400,Z1400⟩,(R u49 Z2550 49),(R u127 Z3299 127)⟩,⟨⟨(R u79 Z647 79),(R Z6372 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7449 u34 34) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2803 u86 86) u102 102),Z3656⟩,⟨⟨(R u79 Z790 79),Z6757,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2025,Z7670,Z2025,Z2025⟩,(R u90 Z2995 90),(R (R Z4834 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z974 20),(R Z6802 u88 88),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2108 u33 33),(R (R Z7739 u34 34) u98 98),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2347,Z3222⟩,⟨⟨(R u90 Z504 90),Z5911,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,Z7276,Z1447,Z1447⟩,(R u113 Z2634 113),Z3451⟩,⟨⟨Z708,Z6532,Z708,Z708⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7520 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2871,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5086 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z990 20),Z6837,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2146,(R (R Z7764 u34 34) u98 98),Z2146,Z2146⟩,Z3099⟩,⟨⟨Z349,(R (R Z5659 u48 48) u112 112),Z349,Z349⟩,⟨(R u90 Z1333 90),(R (R Z7134 u34 34) u98 98),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R Z2397 u112 112),(R u63 Z3247 63)⟩,⟨⟨Z565,Z6091,Z565,Z565⟩,⟨Z1496,Z7341,Z1496,Z1496⟩,(R (R Z2697 u84 84) u100 100),Z3542⟩,⟨⟨(R u15 Z730 15),(R (R Z6564 u34 34) u98 98),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7548 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2906,Z3847⟩⟩,⟨⟨⟨Z172,(R (R Z5314 u22 22) u86 86),Z172,Z172⟩,⟨Z1168,(R Z6887 u88 88),Z1168,Z1168⟩,(R u108 Z2219 108),(R u127 Z3151 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5743 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1376,(R Z7202 u88 88),Z1376,Z1376⟩,(R u113 Z2526 113),Z3264⟩,⟨⟨(R u108 Z604 108),Z6279,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1536,(R (R (R Z7401 u34 34) u88 88) u98 98),Z1536,Z1536⟩,(R u113 Z2745 113),Z3613⟩,⟨⟨(R u79 Z754 79),Z6733,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,(R (R Z7593 u34 34) u98 98),Z2001,Z2001⟩,(R u113 Z2956 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5356 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1201 20),(R (R Z6992 u34 34) u98 98),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R (R u108 (R Z2294 u100 100) 108) u112 112),Z3200⟩,⟨⟨Z472,(R (R Z5847 u48 48) u112 112),Z472,Z472⟩,⟨Z1404,Z7236,Z1404,Z1404⟩,(R u113 Z2572 113),Z3320⟩,⟨⟨(R u79 Z658 79),(R Z6398 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1627,(R Z7495 u88 88),Z1627,Z1627⟩,(R u63 Z2808 63),Z3666⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6763,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2030,(R (R Z7688 u34 34) u98 98),Z2030,Z2030⟩,Z3002,(R (R Z4890 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28802 ok28802)
