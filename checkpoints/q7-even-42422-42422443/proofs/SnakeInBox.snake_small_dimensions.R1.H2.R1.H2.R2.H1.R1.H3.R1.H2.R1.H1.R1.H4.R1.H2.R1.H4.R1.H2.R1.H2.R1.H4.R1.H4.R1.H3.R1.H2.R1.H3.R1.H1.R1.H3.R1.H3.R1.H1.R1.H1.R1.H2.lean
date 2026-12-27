import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 123157785346106) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 7248314404) (lf 135804250415303) (lf 135804250415303)) (lf 66528306077785)) (node (node (lf 2885902347) (lf 1008913530995081268) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1044936275599589432) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 83418980840614172431630340) (lf 100065222246416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516143) (lf 1044936275599810616) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 134148204101700) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 990879889489084564) (lf 117658213859356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874296258696) (lf 9932455956) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040911055) (lf 3391835))) (node (node (node (lf 1597575) (lf 878297595318222876) (lf 1597575) (lf 1597575)) (node (lf 131954281660560) (lf 119860189937736) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 120953527566372) (lf 66526963769431) (lf 66526963769431)) (lf 16980599019)) (node (node (lf 3154255887) (lf 1008913531397734458) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 8265105225299742343240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160135155868) (lf 8560262128882793775160) (lf 123160135155868) (lf 123160135155868)) (lf 17248952513)) (node (node (lf 12282159251) (lf 1134986279256752144) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1564780) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8117513259410799607882) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 1269903) (lf 837755298235498524) (lf 1269903) (lf 1269903)) (node (lf 182525104832580) (lf 945837291111743508) (lf 182525104832580) (lf 182525104832580)) (lf 8255332403) (lf 3342691))) (node (node (node (lf 1220741) (lf 12885450816) (lf 1220741) (lf 1220741)) (node (lf 8929061901273685835922) (lf 119861129461846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509769) (lf 134151559610406) (lf 123709622509769) (lf 123709622509769)) (lf 114852675792889672658419804)) (node (node (lf 1224996691971784712) (lf 1080977171206242382) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 106115288719541) (lf 105012487602184) (lf 106115288719541) (lf 106115288719541)) (node (lf 106390194929471084095537184) (lf 14093533244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3490065)) (node (node (lf 84628054252200188107194376) (lf 15033171992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127007486189767) (lf 101164197019656) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 16375513196) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509)) (node (node (lf 6510092321) (lf 105564793733166) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 945837292856688660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727597867061) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 1335416) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325255864341) (lf 9298167915131978907694) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 118759201898546) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 14161207443) (lf 1080983770423492698) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 12818350116) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 14093533252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 8043618171440365453450) (lf 123151745450008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 115457848393736) (lf 57730333745223) (lf 57730333745223)) (lf 137454927306954) (lf 3162451)) (node (node (lf 10773348927598900822020) (lf 123157382692916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734814781461) (lf 12348489764) (lf 46734814781461) (lf 46734814781461)) (lf 2023543) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 109964249595928) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 990902974870536228) (lf 135804116066455) (lf 135804116066455)) (lf 113643749955258445950943288)) (node (node (lf 1663115) (lf 878307492667850806) (lf 1663115) (lf 1663115)) (node (lf 93694038668630720082395158) (lf 900822185693216826) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 8560181064089500958776) (lf 8389402717) (lf 8389402717)) (lf 8658067553)) (node (node (lf 99516339626117) (lf 9664364560) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564847) (lf 778308) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 127556637229126) (lf 7315693637) (lf 7315693637)) (lf 3227955)) (node (node (lf 221207) (lf 10469965852) (lf 221207) (lf 221207)) (node (lf 6107521035) (lf 7969795161945964691476) (lf 6107521035) (lf 6107521035)) (lf 1974385) (lf 3539291))) (node (node (node (lf 1335443) (lf 927848736091652124) (lf 1335443) (lf 1335443)) (node (lf 92487031319406406334308386) (lf 138551887888456) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882073) (lf 101166210285606) (lf 66526426882073) (lf 66526426882073)) (lf 16846315707)) (node (node (lf 9731956871) (lf 1135014320964337722) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 9298167932724164952142) (lf 1515577) (lf 1515577)) (node (lf 138553499295900) (lf 9003002001051137835064) (lf 138553499295900) (lf 138553499295900)) (lf 3219847)) (node (node (lf 14429905047) (lf 864776894657298456) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 990907373118521426) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1098989367538319434) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 1564815) (lf 8265006121918684200988) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 1098959680724041748) (lf 131405532717255) (lf 131405532717255)) (lf 16846332147) (lf 3342697))) (node (node (node (lf 4765048839) (lf 688163) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159866687688) (lf 14764703786) (lf 123159866687688) (lf 123159866687688)) (lf 114852565098911132447113276)) (node (node (lf 1319057) (lf 119859854393428) (lf 1319057) (lf 1319057)) (node (lf 12886417590) (lf 891817738707189768) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961569) (lf 884796) (lf 123709890961569) (lf 123709890961569)) (lf 3277077)) (node (node (lf 3959644179) (lf 900818886352863256) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 1098953083654209544) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 990907373990936658) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260743)) (node (node (lf 15101075617) (lf 117659421818926) (lf 15101075617) (lf 15101075617)) (node (lf 981902380672499858) (lf 11140382756) (lf 981902380672499858) (lf 981902380672499858)) (lf 112434676557187077582389300) (lf 3424633))) (node (node (node (lf 9740205138888510980100) (lf 878300895061114926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 864790090139303988) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 134152364916786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 127556167467044) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 884804) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 10478164982626875818004) (lf 1008923970718318616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166948361) (lf 9127690248) (lf 48933166948361) (lf 48933166948361)) (lf 1957999) (lf 3342675)) (node (node (lf 10847144912192639614982) (lf 102266795671606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51133264076821) (lf 1098979471933243428) (lf 51133264076821) (lf 51133264076821)) (lf 8121147447) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 119859653066816) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 14764703780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113643749955257345633878072)) (node (node (lf 1286283) (lf 1008913531129298998) (lf 1286283) (lf 1286283)) (node (lf 101717107957927) (lf 1080969471202066496) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 118759604551736) (lf 6241820701) (lf 6241820701)) (lf 8658034753)) (node (node (lf 98966046916740) (lf 131951059927056) (lf 98966046916740) (lf 98966046916740)) (node (lf 96718788228421268288241696) (lf 13556768842) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 9003056051943247773766) (lf 6778560549) (lf 6778560549)) (lf 3408183)) (node (node (lf 188431) (lf 7379508363183486566428) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 7748461254658811691028) (lf 981897982089117834) (lf 981897982089117834)) (lf 1657395039200723052) (lf 3440993))) (node (node (node (lf 1409359877) (lf 1135014318951071772) (lf 1409359877) (lf 1409359877)) (node (lf 100617462112403) (lf 13825409102) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526426865737) (lf 909818389160558630) (lf 66526426865737) (lf 66526426865737)) (lf 2072701)) (node (node (lf 11745222791) (lf 109964249694280) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 1080987063388209236) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 115454224400444) (lf 778319) (lf 778319)) (lf 3482023)) (node (node (lf 31338296188949) (lf 12080021528) (lf 31338296188949) (lf 31338296188949)) (node (lf 97926681115941660810297348) (lf 74771354386440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 120960775323736) (lf 16577781927) (lf 16577781927)) (lf 3473729)) (node (node (lf 2214830097) (lf 1008892084881096732) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 115458653700116) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880243) (lf 3408241))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299827) (lf 138553095848026) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 828760191998033970) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975708)) (node (node (lf 3422724115) (lf 138551552344148) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 945830694914506760) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 1098997064119550012) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408153)) (node (node (lf 10537361547) (lf 963875879145439256) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 1044909887320522760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131957033582792) (lf 3162443)) (node (node (lf 319523) (lf 11677925422) (lf 319523) (lf 319523)) (node (lf 51133264076883) (lf 828760191729549348) (lf 51133264076883) (lf 51133264076883)) (lf 112434676557187076642734132) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 107214061338670) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025331) (lf 963869282075836468) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321755) (lf 972878680487854136) (lf 6510321755) (lf 6510321755)) (lf 2056439)) (node (node (lf 29139004497941) (lf 702640708586242064) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810909) (lf 1044926379995160614) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 115455969345604) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 10478164998020239958036) (lf 131949449314328) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128107668906183) (lf 9003056017858387312648) (lf 128107668906183) (lf 128107668906183)) (lf 7584210991) (lf 3408215)) (node (node (lf 1035927981531652258) (lf 117659958689846) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327672045637) (lf 134148203708452) (lf 64327672045637) (lf 64327672045637)) (lf 16577880247) (lf 878300893047848976)))) (node (node (node (node (lf 1335429) (lf 13087211544) (lf 1335429) (lf 1335429)) (node (lf 1974447) (lf 138551351017536) (lf 1974447) (lf 1974447)) (node (lf 48934106603593) (lf 972892974139195428) (lf 48934106603593) (lf 48934106603593)) (lf 8255332443)) (node (node (lf 85771571773572) (lf 900827140340645946) (lf 85771571773572) (lf 85771571773572)) (node (lf 135802102669479) (lf 8855446067257749012544) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 134152767569976) (lf 123709890977949) (lf 123709890977949)) (lf 17249050865)) (node (node (lf 3691192343) (lf 810727103401459728) (lf 3691192343) (lf 3691192343)) (node (lf 17248559289) (lf 14967046232) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 127556905664586) (lf 7449944167) (lf 7449944167)) (lf 3277113)) (node (node (lf 1319063) (lf 8855247889082935050268) (lf 1319063) (lf 1319063)) (node (lf 6241738821) (lf 9932603412) (lf 6241738821) (lf 6241738821)) (lf 140753663541480) (lf 3539297))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 6863008549520194945170) (lf 15033172052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287234073) (lf 115459861659686) (lf 53332287234073) (lf 53332287234073)) (lf 68727329366109)) (node (node (lf 1187857) (lf 113262784577614) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 1008923972329013334) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 134148203774012) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 48932092846089) (lf 13422362648) (lf 48932092846089) (lf 48932092846089)) (node (lf 98531217785703672605851654) (lf 9127149576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 127558113624156) (lf 66528037642343) (lf 66528037642343)) (lf 3178821)) (node (node (lf 4362346521) (lf 8265123215508996046876) (lf 4362346521) (lf 4362346521)) (node (lf 50033618231379) (lf 9932996628) (lf 50033618231379) (lf 50033618231379)) (lf 9224480056519836713138) (lf 3506545))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286629) (lf 16107110512) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 972875381952970802) (lf 138003542139083) (lf 138003542139083)) (lf 139105000128732)) (node (node (lf 10403094675) (lf 1080981571400237142) (lf 10403094675) (lf 10403094675)) (node (lf 137451705688242) (lf 747678908379611156) (lf 137451705688242) (lf 137451705688242)) (node (lf 942181) (lf 1044943972181000260) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 14698111123) (lf 963880277192015896) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 8560181037701221892104) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3440975)) (node (node (lf 1466531) (lf 109963242962996) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 97863783039012) (lf 51132995625029) (lf 51132995625029)) (lf 138554908754100) (lf 3416479))) (node (node (node (lf 109960827576454) (lf 1080971124630487086) (lf 109960827576454) (lf 109960827576454)) (node (lf 134152768102578) (lf 1135006070466052148) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605909) (lf 891813885987291192) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 46732801187861) (lf 85771570872336) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658900736126696718364) (lf 105015306715186) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1990851) (lf 118754504278084) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 10805813397) (lf 105563585773596) (lf 10805813397) (lf 10805813397)) (node (lf 127557845983430) (lf 945837291111481364) (lf 127557845983430) (lf 127557845983430)) (lf 16175194319) (lf 3178841)) (node (node (lf 10994736881380318601250) (lf 138550679928886) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 103367511432038939215151126) (lf 115454224400420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398) (lf 981891930814890000))))) (node (node (node (node (node (lf 90117) (lf 107214597963800) (lf 90117) (lf 90117)) (node (lf 61026049810471) (lf 131953878499386) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 13288128548) (lf 119311441649815) (lf 119311441649815)) (lf 66528306077753)) (node (node (lf 5033517067) (lf 1080971125033140276) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 9298239976024551850036) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 101162318069816) (lf 6510321749) (lf 6510321749)) (lf 2105473)) (node (node (lf 83418980840616371454885892) (lf 102264245534736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581247) (lf 778300) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 115462009143366) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 270363) (lf 119857237147676) (lf 270363) (lf 270363)) (node (lf 127557845983368) (lf 6789203541226405904404) (lf 127557845983368) (lf 127557845983368)) (lf 16040911023) (lf 3440987))) (node (node (node (lf 1204363) (lf 878301993364799516) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 127550597431332) (lf 53332287348761) (lf 53332287348761)) (lf 16980599003)) (node (node (lf 5301739535) (lf 1080966176089964602) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 963880279473832008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 972878681830260792) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17248821441)) (node (node (lf 14429642899) (lf 1008885489422041104) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 884831) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8117540281008563880010) (lf 16040927463) (lf 16040927463)) (lf 3178813)) (node (node (lf 1564827) (lf 9297996768450533867548) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 972858889278619668) (lf 1695823) (lf 1695823)) (lf 7718199347) (lf 3178857))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 111055641018410) (lf 123159866687688) (lf 123159866687688)) (lf 114852675792889672658419772)) (node (node (lf 149535729000456) (lf 1080977173353726030) (lf 149535729000456) (lf 149535729000456)) (node (lf 105565532897460) (lf 860285394489851912) (lf 105565532897460) (lf 105565532897460)) (node (lf 12987084341976450695200) (lf 14496235580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 1269787) (lf 16107044888) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 7969822176946659196936) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 8117540285406610391122) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342661)) (node (node (lf 12953329821) (lf 109962840309806) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222074355730) (lf 9002956945263654748180) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 66528305913909) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 1597560) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538661720085) (lf 7379535397975390371892) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 120958225186866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007727)) (node (node (lf 12013756563) (lf 1135026965952036954) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 1564708) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 14496235588) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 1286173) (lf 131948912214040) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 118756383326216) (lf 48933166964745) (lf 48933166964745)) (lf 7584194661) (lf 3195219)) (node (node (lf 10773348927598900822020) (lf 131953475846196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327135158293) (lf 945857082320945188) (lf 64327135158293) (lf 64327135158293)) (lf 8121147507) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 113262784528408) (lf 155659) (lf 155659)) (node (lf 11745419407) (lf 113262583201856) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571270) (lf 111057922768932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 113643749955258445950812216)) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 102262635135034) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 111063023042616) (lf 6510321693) (lf 6510321693)) (lf 8658067521)) (node (node (lf 810733704834072708) (lf 117657408552976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 127556167467076) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 13288439878) (lf 7315693605) (lf 7315693605)) (lf 3326259)) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 828743699323617300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856946281) (lf 3318163))) (node (node (node (lf 1597587) (lf 963877533110681628) (lf 1597587) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 13825114190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 7969822193439333613606) (lf 53332287332425) (lf 53332287332425)) (lf 16846250203)) (node (node (lf 13892722831) (lf 1080969474624847936) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136309) (lf 117655797940308) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 1098979471933669432) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 13745439023113) (lf 900805692213133336) (lf 13745439023113) (lf 13745439023113)) (node (lf 5704851525) (lf 1044950569250971730) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 118761349382226) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 9298023790048298139676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 108861583835156) (lf 131405532684431) (lf 131405532684431)) (lf 16443662547) (lf 3244397))) (node (node (node (lf 9597689991) (lf 1335380) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 123159932829786) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034163400) (lf 15570108458) (lf 15034163400) (lf 15034163400)) (lf 114852675792886373586534460)) (node (node (lf 1204243) (lf 123158389325908) (lf 1204243) (lf 1204243)) (node (lf 12886417588) (lf 909832137216704520) (lf 12886417588) (lf 12886417588)) (node (lf 1153045214564942040) (lf 16375513148) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293461)) (node (node (lf 6107127819) (lf 98961684070424) (lf 6107127819) (lf 6107127819)) (node (lf 118211393151111) (lf 891787497708224520) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582820) (lf 990910672525819992) (lf 131957033582820) (lf 131957033582820)) (lf 3293511)) (node (node (lf 1008911880453062800) (lf 119858445107246) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1089988771729391762) (lf 91266713174052) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 112434676557187077582258228) (lf 3449251))) (node (node (node (lf 9740205143286557491204) (lf 878301994572759086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593337380) (lf 8855301945472603127860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 8117540267814424346674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 1220629) (lf 131954482544752) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 127550328922148) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 16375513156) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 117655797940248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 134149546344456) (lf 57729259970569) (lf 57729259970569)) (lf 7584211051) (lf 3391829)) (node (node (lf 100617059360903) (lf 105565330604086) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327403610181) (lf 491556) (lf 64327403610181) (lf 64327403610181)) (lf 7986896951) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 119859854393368) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 15570108452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615731)) (node (node (lf 1187973) (lf 1080971125167358006) (lf 1187973) (lf 1187973)) (node (lf 101717107957911) (lf 105561170018368) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 120958627840056) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249)) (node (node (lf 810733704834072708) (lf 9664659472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705601568) (lf 1044946177043005514) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 115462277578826) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 778263) (lf 7600869292068403839004) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 7969822183543728963604) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657395039200723048) (lf 3473761))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 133602945179827) (lf 138552290541646) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972287513) (lf 11140628518) (lf 48933972287513) (lf 48933972287513)) (lf 68727732084797)) (node (node (lf 13892706439) (lf 1080973874818842696) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 123153356161108) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 118753161936956) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 31337759285257) (lf 12214255640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 891787497707962376) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 127557845188696) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 4362346525) (lf 1080949679992766492) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 118757188632596) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315731) (lf 3441009))) (node (node (node (lf 11208351879) (lf 14631329882) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 101167015591986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140754468946164)) (node (node (lf 5570207763) (lf 981902377450422358) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 990896930509520904) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564909216) (lf 13288128580) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424537)) (node (node (lf 12550643867) (lf 1008911876090232856) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 1098953083654275080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131957033566408) (lf 3391821)) (node (node (lf 352291) (lf 138550143057966) (lf 352291) (lf 352291)) (node (lf 48933972369477) (lf 97860561813540) (lf 48933972369477) (lf 48933972369477)) (lf 139104664576181) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 963877534318641198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573461) (lf 981883680853753908) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 990893079265771576) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 46731190542357) (lf 9663873040) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658630518499585720348) (lf 105015306387506) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892515) (lf 1098993765584617540) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 10537361557) (lf 95667980976156) (lf 10537361557) (lf 10537361557)) (node (lf 119310502125705) (lf 828743699055018004) (lf 119310502125705) (lf 119310502125705)) (lf 7449731119) (lf 3424599)) (node (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 108856349327396) (lf 51132995510293) (lf 51132995510293)) (lf 16577781975) (lf 878301992559493136)))) (node (node (node (node (lf 1597573) (lf 138551552344088) (lf 1597573) (lf 1597573)) (node (lf 1581201) (lf 113263120072776) (lf 1581201) (lf 1581201)) (node (lf 66526426882133) (lf 115455969345572) (lf 66526426882133) (lf 66526426882133)) (lf 8255266907)) (node (node (lf 1171471) (lf 927848738104918074) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 963880277192114248) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 7969939296925250109496) (lf 139103053766813) (lf 139103053766813)) (lf 17249050849)) (node (node (lf 5838675991) (lf 8264979093723850162192) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231119008) (lf 14764728412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 13556875338) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 1319055) (lf 9297969746852769595420) (lf 1319055) (lf 1319055)) (node (lf 7315480645) (lf 972858889278554132) (lf 7315480645) (lf 7315480645)) (lf 1990771) (lf 3162467))) (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273753084066) (lf 16107044948) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769369) (lf 118758396592166) (lf 66526963769369) (lf 66526963769369)) (lf 68727329366077)) (node (node (lf 1224996691971784712) (lf 963883583041880142) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11511056563710617616408) (lf 1080987063925211232) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 13288128572) (lf 1843297) (lf 1843297)) (lf 3408145)) (node (node (lf 84628054252200188107210772) (lf 688152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217821732469624815622) (lf 97865662087176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 14764834908) (lf 66527500755017) (lf 66527500755017)) (lf 3195205)) (node (node (lf 6509830169) (lf 98967723868206) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222141603906) (lf 134150351650836) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2007157) (lf 3539313))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (node (lf 64325524332597) (lf 138554572243056) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 1098976173398392882) (lf 121510733373595) (lf 121510733373595)) (lf 140754468896988)) (node (node (lf 12013707411) (lf 117660831383638) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 9932890132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 1098987168514752580) (lf 876647) (lf 876647)) (lf 3473693)) (node (node (lf 12550627467) (lf 1008916274136809496) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 9002902895471056437256) (lf 48933166964805) (lf 48933166964805)) (lf 7181262891) (lf 3457359)) (node (node (lf 1315079680977813508) (lf 113261777895476) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 64327672045651) (lf 1098976173398310948) (lf 64327672045651) (lf 64327672045651)) (lf 134706416615604) (lf 3441021))) (node (node (node (lf 109960827576452) (lf 927848737702264884) (lf 109960827576452) (lf 109960827576452)) (node (lf 1098979476296319124) (lf 8855401024664405458996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 12348588088) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 83417800140907063963435012) (lf 7084252365015470014480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532543) (lf 12819300408) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1098997064119550020) (lf 1990819) (lf 1990819)) (lf 3162411)) (node (node (lf 121506840682645) (lf 109961632350236) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760746303624) (lf 972858889278357524) (lf 118760746303624) (lf 118760746303624)) (lf 16175194287) (lf 3211609)) (node (node (lf 10994736874783047434250) (lf 105565599039546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 103367511432038939215052822) (lf 118753161936932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 66528440393785) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155653) (lf 107214866432024) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 12483231802) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 1044943972181000228) (lf 135804116164807) (lf 135804116164807)) (lf 66527500640313)) (node (node (lf 1171595) (lf 1135014320561684532) (lf 1171595) (lf 1171595)) (node (lf 65424767508531) (lf 7379562422871689527354) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057749) (lf 1098979471933341752) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 83418980840616371656237060) (lf 105562780467216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564859) (lf 557119) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 118760544075846) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 270359) (lf 123155772080156) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 801722101559345172) (lf 1663051) (lf 1663051)) (lf 16040714415) (lf 3473755))) (node (node (node (lf 1335435) (lf 837759151358033948) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 131954818023496) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 91264028852262) (lf 66526426882121) (lf 66526426882121)) (lf 16980598971)) (node (node (lf 3154239499) (lf 1080971125435793466) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 1008916275747618888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 9002983986652628320312) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3187075)) (node (node (lf 12282159239) (lf 10469212184) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 16375513183) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9002983996548232970314) (lf 16577798375) (lf 16577798375)) (lf 3244349)) (node (node (lf 1826971) (lf 7379562406379015110684) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 990873288056537108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 111830139851395719213236274) (lf 3211625))) (node (node (node (lf 2617319431) (lf 13423370312) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286643) (lf 131955757547606) (lf 33538930286643) (lf 33538930286643)) (node (lf 15034163414) (lf 557098) (lf 15034163414) (lf 15034163414)) (lf 114852675792889672658288700)) (node (node (lf 1187983) (lf 1135020368882270286) (lf 1187983) (lf 1187983)) (node (lf 105565532897460) (lf 801715506838388744) (lf 105565532897460) (lf 105565532897460)) (node (lf 12987084341976450662432) (lf 14764703804) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3178773)) (node (node (lf 3959660571) (lf 983064) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 8560117987306438590472) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 972892975481421906) (lf 132506789404873) (lf 132506789404873)) (lf 3162439)) (node (node (lf 15100813469) (lf 113261375242286) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 972858890620960788) (lf 120410953375891) (lf 120410953375891)) (lf 68727329169461) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299813) (lf 9297996781644673400884) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 127555295051826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974959)) (node (node (lf 14161240211) (lf 1080987068958376032) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 778276) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 14764703812) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 33537051025429) (lf 8053751832) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259986953) (lf 120955406614536) (lf 57729259986953) (lf 57729259986953)) (lf 8389533805) (lf 3277139)) (node (node (lf 1368103) (lf 12080578612) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 972878680487821348) (lf 51133264076869) (lf 51133264076869)) (lf 8121147495) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 13086916632) (lf 548875) (lf 548875)) (node (lf 16040452263) (lf 12885590080) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 14093533220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 113643491687329514818043960)) (node (node (lf 13624369291) (lf 107214598209590) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1135009369000935482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 8117477220718175928376) (lf 68725987057693) (lf 68725987057693)) (lf 8658034801)) (node (node (lf 85771907383428) (lf 119856431841296) (lf 85771907383428) (lf 85771907383428)) (node (lf 70922862567481) (lf 13289119814) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852564549) (lf 134153707094086) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 516123) (lf 6862999529118679597084) (lf 516123) (lf 516123)) (node (lf 129207314800843) (lf 828743699860488212) (lf 129207314800843) (lf 129207314800843)) (lf 70926084186217) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 1080971123422527516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319405306755432466) (lf 123159127523406) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769429) (lf 91264028999718) (lf 66526963769429) (lf 66526963769429)) (lf 16846250171)) (node (node (lf 11745222795) (lf 107215269593152) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 1135024762163740756) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 111055641018428) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 31337759301653) (lf 1008892084880637976) (lf 31337759301653) (lf 31337759301653)) (node (lf 6778691653) (lf 127556167499880) (lf 6778691653) (lf 6778691653)) (node (lf 16040911015) (lf 14093746258) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 1318945) (lf 900805693018800156) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 111060607123476) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16443662515) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1597524) (lf 10134560903) (lf 10134560903)) (node (lf 33538661834789) (lf 131956025983066) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 884778) (lf 1794139) (lf 1794139)) (lf 139105067245789)) (node (node (lf 1543675923) (lf 131954482479188) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9127583752) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 1098993765584617532) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326229)) (node (node (lf 6107389979) (lf 1080962874132037656) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044231) (lf 9127362568) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461640) (lf 9003002018643323879512) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663)) (node (node (lf 1335331) (lf 123156980039726) (lf 1335331) (lf 1335331)) (node (lf 1089990970752647314) (lf 344100) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 112434528969722038816768052) (lf 3506553))) (node (node (node (lf 9740205143287027277830) (lf 878304193596047406) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93091568025198314593337364) (lf 900818887158333492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 9002983983354093436978) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 15944596496403) (lf 1135039058432458864) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311925) (lf 12819152934) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 972892974139195460) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 10478164998020239958042) (lf 1080987063388209176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57730333745161) (lf 8560262102494514708488) (lf 57730333745161) (lf 57730333745161)) (lf 7584211047) (lf 3424597)) (node (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 118753161871396) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 123158389325848) (lf 1138821) (lf 1138821)) (node (lf 1581231) (lf 131954281152576) (lf 1581231) (lf 1581231)) (node (lf 1777753) (lf 884772) (lf 1777753) (lf 1777753)) (lf 8389615707)) (node (node (lf 1286289) (lf 107214598504502) (lf 1286289) (lf 1286289)) (node (lf 135802102669491) (lf 1135012667535818816) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 127555697705016) (lf 8389369885) (lf 8389369885)) (lf 8657969217)) (node (node (lf 98966516703364) (lf 138548129792016) (lf 98966516703364) (lf 98966516703364)) (node (lf 11806492703664705568800) (lf 14093639762) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16376463589) (lf 118760812511306) (lf 16376463589) (lf 16376463589)) (lf 3506487)) (node (node (lf 86441664369572614215221262) (lf 810733700471226396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 828743702544842772) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16175194345) (lf 3490145))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (node (lf 102816485367955) (lf 14362001492) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426865689) (lf 108862791794726) (lf 66526426865689) (lf 66526426865689)) (lf 68727732019261)) (node (node (lf 13892968591) (lf 109964249989192) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 131949449314388) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 120952453627964) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 48929945329673) (lf 12482723864) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768226848834) (lf 9127100424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 14496399448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881)) (node (node (lf 6509830173) (lf 85769960718364) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 120956211920916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315699) (lf 3457393))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 15033368672) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 9002839868166017318962) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975708)) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 1044909887320743944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 945864778902454340) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 14698127515) (lf 105561169854488) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 108860778528776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925227) (lf 3359055)) (node (node (lf 417827) (lf 102266661453876) (lf 417827) (lf 417827)) (node (lf 64327403610195) (lf 11945787428) (lf 64327403610195) (lf 64327403610195)) (lf 139104664461493) (lf 3375485))) (node (node (node (lf 900799099506311300) (lf 981891932828155950) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025301) (lf 1008905279020630068) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 101162318004280) (lf 53332555816989) (lf 53332555816989)) (lf 2056415)) (node (node (lf 46730922074117) (lf 864770297587499024) (lf 46730922074117) (lf 46730922074117)) (node (lf 11658900736126696767540) (lf 891817741525762098) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990891) (lf 990910671452045380) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 121506572230805) (lf 98966515908636) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147913) (lf 81368424153108) (lf 128106595147913) (lf 128106595147913)) (lf 16175194347) (lf 3490135)) (node (node (lf 1035927981061849222) (lf 131953610063926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135043605) (lf 111055641018404) (lf 64327135043605) (lf 64327135043605)) (lf 16577781943) (lf 878304191582781456)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 1974465) (lf 13422461000) (lf 1974465) (lf 1974465)) (node (lf 48934106603545) (lf 990910671452045348) (lf 48934106603545) (lf 48934106603545)) (lf 8255135803)) (node (node (lf 1140973579) (lf 963877535123947578) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418983) (lf 1008916274136907848) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 945857084065988664) (lf 139103322218653) (lf 139103322218653)) (lf 17249050817)) (node (node (lf 3691175955) (lf 8265006115321614434320) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 15570821224) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 134153975529546) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 1564833) (lf 7084387479601361141788) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 1098959680723976212) (lf 7315628107) (lf 7315628107)) (lf 7852679251) (lf 3195235))) (node (node (node (lf 1122437) (lf 12885426211) (lf 1122437) (lf 1122437)) (node (lf 8929043885775664726162) (lf 983124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426767385) (lf 120957419880486) (lf 66526426767385) (lf 66526426767385)) (lf 68727329235005)) (node (node (lf 149534722342920) (lf 981897981551394894) (lf 149534722342920) (lf 149534722342920)) (node (lf 11511308769138242404404) (lf 1135039055815180400) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12987084341976450695256) (lf 13556596796) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3440913)) (node (node (lf 84628054252196339615170568) (lf 14362001432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 98531217821735768159698950) (lf 828737102790721544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 134155183489116) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)) (node (node (lf 4362346513) (lf 100067235512366) (lf 4362346513) (lf 4362346513)) (node (lf 102157552558725185994768402) (lf 7969939277134040809492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727597867123) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 16912449656) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 11945934898) (lf 138003407855819) (lf 138003407855819)) (lf 1056891)) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 137451705688218) (lf 105015306240036) (lf 137451705688218) (lf 137451705688218)) (node (lf 942183) (lf 13556596804) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 14698111115) (lf 109959216431128) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 111059801817096) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 3490127)) (node (node (lf 1315106070263537698) (lf 12080283700) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 51132995624981) (lf 101159096746020) (lf 51132995624981) (lf 51132995624981)) (lf 1135041812513980596) (lf 3506557))) (node (node (node (lf 1138699) (lf 107214463991860) (lf 1138699) (lf 1138699)) (node (lf 134152566751380) (lf 9298122882434240004148) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369947) (lf 945857082321043512) (lf 8389369947) (lf 8389369947)) (lf 1958111)) (node (node (lf 83418980732527781374738436) (lf 95667175669776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 12348809272) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 127550597431364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 14832378013) (lf 113260167282716) (lf 14832378013) (lf 14832378013)) (node (lf 127556839325832) (lf 81371108507668) (lf 127556839325832) (lf 127556839325832)) (lf 16040943823) (lf 3277145)) (node (node (lf 10994736881380117200906) (lf 109963645616186) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748167) (lf 120952453627940) (lf 119311441748167) (lf 119311441748167)) (lf 66528440295481) (lf 1080953530431176720))))) (node (node (node (node (node (lf 90119) (lf 107215269134360) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 138550948364346) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 13556596772) (lf 118211661586583) (lf 118211661586583)) (lf 113643749955258445950943320)) (node (node (lf 1269899) (lf 878304194132918326) (lf 1269899) (lf 1269899)) (node (lf 31339772698647) (lf 864793388674187322) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767837) (lf 7969885253729721565240) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 99516339626131) (lf 109960827043856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564855) (lf 1564740) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 120959567364166) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 270351) (lf 131951865233436) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 97866467393556) (lf 6107553867) (lf 6107553867)) (lf 8855513644349823500462) (lf 3490139))) (node (node (node (lf 1597579) (lf 864780749122306076) (lf 1597579) (lf 1597579)) (node (lf 92484965266054652776169490) (lf 13422755912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106505241) (lf 801731997700866086) (lf 48934106505241) (lf 48934106505241)) (lf 16846315739)) (node (node (lf 5301985295) (lf 1135009371618508858) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1135020364117213262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 990893080339775544) (lf 138553297944732) (lf 138553297944732)) (lf 3195139)) (node (node (lf 14429642887) (lf 810733698323546136) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 972892974609006674) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 990902975944425546) (lf 15638257863) (lf 15638257863)) (lf 3277117)) (node (node (lf 1237135) (lf 864776895999770652) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 81371108769812) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577896691) (lf 3309929))) (node (node (node (lf 4764803079) (lf 13825761358) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 14362280022) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564376776) (lf 14496235562) (lf 14564376776) (lf 14564376776)) (lf 114852675792889672121417788)) (node (node (lf 1187977) (lf 117660831105108) (lf 1187977) (lf 1187977)) (node (lf 12416630964) (lf 105012487815176) (lf 12416630964) (lf 12416630964)) (node (lf 141302345474265) (lf 15570108476) (lf 141302345474265) (lf 141302345474265)) (lf 3195157)) (node (node (lf 6107144219) (lf 16912449560) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 9127297032) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 9002984000946279481426) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)) (node (node (lf 15100813457) (lf 11677630510) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970954113218) (lf 9002983966861419020308) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 112434676557187077582389332) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 16913031292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325524299797) (lf 7379562419573154644020) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 11946262578) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138689183988937637950)) (node (node (lf 14161436819) (lf 123158389522528) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860085) (lf 115455096930340) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 15570108484) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 33537319477269) (lf 138546787287064) (lf 33537319477269) (lf 33537319477269)) (node (lf 57730333745221) (lf 127552476479496) (lf 57730333745221) (lf 57730333745221)) (lf 13429788193594314408036) (lf 3293523)) (node (node (lf 10847144907794593103878) (lf 138550545711156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327672078421) (lf 1044936275599491108) (lf 64327672078421) (lf 64327672078421)) (lf 8121147479) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 117658683621400) (lf 548883) (lf 548883)) (node (lf 16040452239) (lf 117660629778496) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061571222) (lf 14496235556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 113643749955258445145505848)) (node (node (lf 1187979) (lf 981891933365026870) (lf 1187979) (lf 1187979)) (node (lf 93696104730989123407757334) (lf 963875879145603136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 115461069619256) (lf 8389369941) (lf 8389369941)) (lf 8658034785)) (node (node (lf 98966516703378) (lf 123154966773776) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806492703664705601592) (lf 13288333382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 8560262136579375169606) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 778267) (lf 7084360458003596869660) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 101165002326036) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577380161132323242088) (lf 3408225))) (node (node (node (lf 1089541) (lf 1134996726765027356) (lf 1089541) (lf 1089541)) (node (lf 102816619602099) (lf 131955220676686) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287332377) (lf 11140562982) (lf 53332287332377) (lf 53332287332377)) (lf 16846119099)) (node (node (lf 13892706443) (lf 1135012670153392192) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 1008926169741606996) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 557116) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 31337759301641) (lf 11677319192) (lf 31337759301641) (lf 31337759301641)) (node (lf 5704818693) (lf 81372987424776) (lf 5704818693) (lf 5704818693)) (node (lf 16577781959) (lf 134154512400466) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 2214830105) (lf 981870486714220572) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 7969903248337021779988) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880275) (lf 3375473))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834773) (lf 14630715482) (lf 33538661834773) (lf 33538661834773)) (node (lf 104575551798932480008470554) (lf 990910671452045354) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141304224719069)) (node (node (lf 1812111379) (lf 13087211604) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 945860934235734024) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 990910671452045372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375385)) (node (node (lf 10537361555) (lf 1135006070465789976) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 972852292208853000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108541542600) (lf 1098999263142969436) (lf 128108541542600) (lf 128108541542600)) (lf 3424585)) (node (node (lf 303139) (lf 131953073193006) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 7248101412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 112434676543674628493180980) (lf 3539321))) (node (node (node (lf 9740205143287027277828) (lf 927848737299611694) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101716973740181) (lf 8265042163909842763828) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817045) (lf 12348522552) (lf 53332555817045) (lf 53332555817045)) (lf 2105535)) (node (node (lf 46730922074131) (lf 1135039060579942512) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723839311901) (lf 11140849702) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 990907372917112900) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 123153356161048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12101532535098123534344) (lf 972852293551194120) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 7584211023) (lf 3359063)) (node (node (lf 819750800901554310) (lf 12214501430) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327403610133) (lf 7248248868) (lf 64327403610133) (lf 64327403610133)) (lf 16577880279) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 131954482479128) (lf 1204357) (lf 1204357)) (node (lf 1433745) (lf 12885884992) (lf 1433745) (lf 1433745)) (node (lf 53332287348821) (lf 16375513124) (lf 53332287348821) (lf 53332287348821)) (lf 8389615675)) (node (node (lf 1286277) (lf 864793393975787578) (lf 1286277) (lf 1286277)) (node (lf 101717107859607) (lf 963875881427320896) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 12348915768) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 14496292952) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 120959835799626) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 1319067) (lf 7896017197248293535772) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 9002839851673342902292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248952553) (lf 3514795))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 133603213615283) (lf 14630469716) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526963769417) (lf 111061815083046) (lf 66526963769417) (lf 66526963769417)) (lf 70926889492541)) (node (node (lf 7600842263877932630150) (lf 1135017070347386952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 138546787582036) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 7248314428) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 48932092846101) (lf 12885426200) (lf 48932092846101) (lf 48932092846101)) (node (lf 98530627489893313900199942) (lf 1044909887320260616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 134154915053656) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 2214797329) (lf 1134992876326518812) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 127553281785876) (lf 1728595) (lf 1728595)) (lf 16309182643) (lf 3482023))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 138553498501216) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 11945869362) (lf 138003542139091) (lf 138003542139091)) (lf 140754468946140)) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454618) (lf 105012488142856) (lf 104466155454618) (lf 104466155454618)) (node (lf 876645) (lf 972886377069330500) (lf 876645) (lf 876645)) (lf 3375389)) (node (node (lf 12550627475) (lf 109956800512024) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 7969885227341442498568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315742795) (lf 3408207)) (node (node (lf 1368227) (lf 105565196386356) (lf 1368227) (lf 1368227)) (node (lf 48933972369429) (lf 972875381952888868) (lf 48933972369429) (lf 48933972369429)) (lf 138554908754148) (lf 3391869))) (node (node (node (lf 109960357789828) (lf 1008913530592428078) (lf 109960357789828) (lf 109960357789828)) (node (lf 101167217918100) (lf 1080962874132299828) (lf 101167217918100) (lf 101167217918100)) (node (lf 6241869909) (lf 1098979471933276216) (lf 6241869909) (lf 6241869909)) (lf 2056383)) (node (node (lf 46732801155093) (lf 1008885487810838544) (lf 46732801155093) (lf 46732801155093)) (node (lf 11658900734477227950108) (lf 11946156082) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 1044953867785797700) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 14832345243) (lf 102265050841116) (lf 14832345243) (lf 14832345243)) (node (lf 128107668906121) (lf 9932406804) (lf 128107668906121) (lf 128107668906121)) (lf 16175194343) (lf 3539287)) (node (node (lf 8486322024707295297670) (lf 12214796342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400632852) (lf 557092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 1974417) (lf 117661166649416) (lf 1974417) (lf 1974417)) (node (lf 53332287348809) (lf 1098997064119549988) (lf 53332287348809) (lf 53332287348809)) (lf 16980599027)) (node (node (lf 1140973575) (lf 981891933633462330) (lf 1140973575) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 109959216529480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553499295962) (lf 9002956965054864048184) (lf 138553499295962) (lf 138553499295962)) (lf 17248952545)) (node (node (lf 5838921751) (lf 1008885487811330064) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 15570108511) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 7969939306820854759498) (lf 7449927719) (lf 7449927719)) (lf 3440955)) (node (node (lf 1269911) (lf 7379535384781250838556) (lf 1269911) (lf 1269911)) (node (lf 7315628101) (lf 9932668948) (lf 7315628101) (lf 7315628101)) (lf 7852679219) (lf 3309923))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (node (lf 8929061900174174208146) (lf 16912449620) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103971162662587912732344344) (lf 11140956198) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68726792364093)) (node (node (lf 149535729000462) (lf 1008919579315667022) (lf 149535729000462) (lf 149535729000462)) (node (lf 11511308765289750364184) (lf 666607518017028104) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12986944728738600517664) (lf 990902974870536252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457297)) (node (node (lf 84628054252200188107210760) (lf 14630469656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393167559) (lf 7305739390291907379208) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 15570141288) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 6509830161) (lf 102266258800686) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 8117513229723985657876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727597867093) (lf 3277173))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 7379508373079091216430) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 111062620389426) (lf 120410684874907) (lf 120410684874907)) (lf 1056887)) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026805) (lf 101161445556260) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 972888576092618820) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 14698373275) (lf 117653516222488) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 7969903241739952013320) (lf 40136939708425) (lf 40136939708425)) (lf 16846250187) (lf 3539279)) (node (node (lf 1315106069256880132) (lf 117659824472116) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135158341) (lf 101159633616932) (lf 64327135158341) (lf 64327135158341)) (lf 138554908639412) (lf 3539325))) (node (node (node (lf 2885804043) (lf 981891933230809140) (lf 2885804043) (lf 2885804043)) (node (lf 134152768102548) (lf 8265123228703135580212) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241869853) (lf 972878680487919672) (lf 6241869853) (lf 6241869853)) (lf 1958079)) (node (node (lf 83418980840616371656237074) (lf 98965710602256) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516151) (lf 945857083193573432) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1099005860212703300) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 14832345237) (lf 10469670940) (lf 14832345237) (lf 14832345237)) (node (lf 1044953874296258696) (lf 91269397528596) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943791) (lf 3359067)) (node (node (lf 1433647) (lf 12482936890) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 127550328700964) (lf 135804250415315) (lf 135804250415315)) (lf 70926621122617) (lf 1135014318145765392))))))
set_option maxRecDepth 524288 in
private def p23288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed625c83b488c712d42314397864e0e5a1c8c32707210e3e193838e875f12e41d743ad89720eb21d9c4b907650a8618382a0854b0c1c15242a7860e0a9a1e3c329078d38de18282d885af0c1416b41f583ae07d20f8c1d703e107de0eb81f68473076411c423d83b208f21e7c329079d0f2619483c883df075c0f74355864a0d52209c4b70825104625b8410881f12dc207429f860e0a7a151c307054509060ec82408477076411d423f83b208fa1abc32506ad0d4e1928352869f0c941a74351864a0d421c9c32707250e561938394879b0ca41e6440b896e102a206c4b70819133e25984ce88d712d42354467896a119a232c4b508c911a625a846897a70c9c5e944cd89661332265c4b30995134625984d09c070ca47014d79896e35e26cbc1d91b2d36061838d809adb075c6b64e35827638ce3c886d38f961b4a718cbf103ea14a41bf41f38a6607ca717c0390661379e0818de706611dd63cb87748e271f2c3894e2d86621f063a087c09c571b2c3e042118d0208440d54e2983b2189430f8240815b02c4056802c86630c741984bd189561a5c2604bbd82b62f425d0c697085e121c0798e171b7a38921eacbbd07aa0fbc1f58ba09c4f0b847134bbd977a0f8c1ef8ba2977b2ef41fa8cec8cab188c24d865487970ca41e54e27890e383a712c1b305c205140b54e238d1e12bc71083b90efe1e043f187d90f1a1dc46f1818507f11b7e39b86de9c1f07047074e21829a18741dc84509c3f189416c44c58956131270ec5290a9d386e21a842d083625a22bac5770aea13f270cc7910f931f2c3e44e17895606d424384c0907720ec49b82af126520ee15c82b113d5207e40f884310b220ec1708e0e9c2b14a42a54e13809e384601f807097532ea467d83d719e50f2e2db83ca9c1b38344a24ccd8d32194a65ccb9d199a0f8465c43cb81ce0f2a707c4ab0d2e13046cf831285b70c1416d4e0d942e0ab44fb4e0b81ba0f32704c03f021a381e00f80709c0b12dc25984449c0712d425b83c6951714c429686808457075411549b5936a2a2c1708a929c030ca406e83ca9bff189416d4d998d32366218dc69d063537f619483ca8f4f146c023854300d61e9c35ac78b0d6937ee0eb852903e10b7618282dc9bf30c1431282dc9bef1a142e086449beb140c2a14d0f8b0615fc27e44d38d3e134a66bcd0f19ee0d9466b4d0f86d60d7c6874aa1887a2a826f9c4290846109c5524df186d6140c1984def8d0e19126f6c1d3010607f23a0c78b0e8137ae069803704d20f8c6bd8d7302011b2e3c586ca9bd3165c2ca86809bcf1d0c366c7290d992fc62998bf08ceb19cc33a833f0759379633b86730ce207b415381a70425378e21684c09bc30c0c35181c90635377e35184d09bbb1a7432b4ddb837e02842ef4dd98d160c426ebc4ab0d26130a6eac5650a81196e04a80910cb6014c0164dcf8d46373a6e9c13507de04026e8c08303f51c163e887049b9f12cc0e484d29b9b3734674850d1a813736283850919d50a3617f828c9b971acc39d4d9d85f636726e4c32500aa02d41ab41f383ae016c10681f29b8f338c1cf8d309b8b02241c84dc382aa05441c84dc1896e356c016814f03551bfe3f186fe9b7f12ac26181691b7b1e3c36cc7d90db136ee310861f09f936e62ae85869b6f075c0f94db581120e4a5f8c1d717e136ce5a68db196d20e6c5ae4daf86060c6a6d6c5130a9536ae0c580be9b53188c24d86569b4f051c22943b1897202d41d84da581120e526d1c49b0cb1368625581c11b3a130c6cfc7330f2b1e5c3ca4d9d83820c526cdc3050c5a36662ba86809b2f16dc073823c9b2b095c1fa80d10205078628281e09b271484024833a9b23077c6c7c0691b1b1bb4359c7d30d65362e31286809b131a9439c41dd839e07726c3c1cf03c709940f1473d8e7a1eae3e187aa9b0b09946c1c63b0b9d36062fb8129054535fe0e781e29afb0f8c06981029af7143c13481e29af317dc094840e9aef06d40ca84c10dc21f8c3c64d75820635ce37886c98f5a1b226b8c6d50f2e1f3208ac37700f1043e311846680f7045400b810e80f301ec00980789adf12cc2694d6d8a520a5c02b81f4821703640854c438c5a0b6226dc4db0a81036606c80d703551bde2a18c430ded0ec62c283b09aab12e42c283b48cb705cc0bc80910356035c6aa46598cb219a432d4d5583ae0264016817302f235526b5c05900592f6e0ec827317b535a625c83b08e971e2c3a547518cce164c3f087e30f5d1d163e887508d4b1a943a24d6781b60442621c7d10f451bee3e886fa8ecb15642ab8c428d5b1ab43b247a58a360ce2354c6a90f491d1e35487468df31f4c37c4d6581b6044a6b1c68d0c151c263e886f68dfb1c243e186fc9ac303740894d5f818635763c986bf8f6e1afa6adc123024e00b26acc125024200b26abc62302aa119a5f8c05b03e90c4e17d83128d631a4c25680a1037e130c2efc7930d621afc05f45d98bbe139c2ec4be9885e10b420b896a97bb0e7c5b24bdb81b616b411e4bd382a205541ca4b5786ba0dac1b38b5683bf073c0ef4245848a2f745e98bf1048e316a5e8c66f0cd20b72122cbd104b6091412c8bda97a7092c12f8bd297bb2f745e8cbe904a209945e84be997d2093462a4bdd97ba314412a8c769aab015c0d54d538082044a6a8c1c10621) (q (ReplayFast.packedGroup 6 0x10dc20f896a9e13179c3054f0782323a32070c0e501c206aa782c439085e2a7a781c437085a255a746c68f037610ec7464def8c2a11e46f74f0183720bb434582b306213bfe182815303553b5e05985791dad3bf60a982dc9d87019476147c18b0a02d41d945c78f82171a2f6c11f0bd939360e08e4c9cdb18747364efb82a637fa77cc5ad0bb53afe0d88ea38d0e3a8a2a9c79d1d7d15462a884e30aa536ae0d886c10dba36aa74dc1b10bbe3a6a372c6e5017d3bde02281e89deb019409f4ef38c2a191a778c6710be217dc70084669ddf00fc0394eed8eb61e4a6efc4850376377a775c1290821377e21784c11bbe1912232c329064e11922f6c5ed05193ba611f82a29dcf1f7c0b64e6f828a185c737816c8cef19dc32b4ee5838a3a62316c62d05b93b8e01f8dd100593b8601f8edf9ba201c276ec6d30e5e0c52368c6d102d13b6e06c81109db3139427a85da9c47388c1d24ed786860eca76ac5130bb53b4e07981689da31e043c74ecf862605b4766c6dd0e653b2e05180be9d933a241984ea38aca3a8a71fc69b1c7d3b1e1c283b09d8b1dbc3c684c482a3053c0a8802c9d87046409f46558caa06042d58e008dcb1afc3724ec183ca0a923abc7810ead3afe3d785909d7b054c6fc4ebb8cd619c432b4eb98d36189432b4eb78d160b8c73b4eb58bde1a02759c3871d6315cc1d245b18b621a02757c573040d3ab62a18eab8d521bb2754c7330f2a1312753c05100e53a9631184970cad3a8e05085711b4d3a860a282e102d9398e1778e629c47388c05f4e9f814202fa74ec67904253a6e246868909853a6634f84d09d2f0cac66e4e958d160c4c3238e938f7e1cb2748c06501813a3e0e08e4a9d1b1314719813e9ce71a547394e8b831639da744c6f50e853a1e6ae84c49d0b18741c384529d0735641524e818c5e11aa73fc093011e00b273ec5ed023e0fea724c56f1c9139ee0508e769cf3010404c4e77862639d672780be9ce73954738c7bb0b2139be32387df8dbe1f7a736c14d08a539ae2948e69809e36da38ac6dd0e2936ae6d5816c9ccf14a46db4e65823604fa731c68b062539860aa84689cbf15bc1d24e5d87c6338272dc61508a536f60da8dbc9cb303cc0b54e57867e0ecc33c84109cab06cc729c6950625394624c84d09c9f1b043994e3f893a38fa726c697062536f66f68dbd02d9392e34b83131b3e130a724c0a30749391e35f80c09c8b144c2a74e438f6a164a3ddc7350f7539060e384d08da31b643684e3f838a134271ec6d50e6501d66e880749c770ee42284e39898638c63ca87b89c471d5435c4e21843601e2706c6bf0db537c6356873e9bd718542284de38f221dcc1fc4ddf8f7e1e3a6eccded1bab35740604dd3838a35ba6e8c04b009a06aa6afcd5f1bd936fe0ca87a09b4f02fc2c886c30f7536862bc83b29b3315e42cc4d95867e10426c8c0e70b6e08fa089c013003e044a6c3c7bf0c95361627f8dd48cb7010432d4211861208426bbc4ab1aed1ac623886b09af7075c7184d518bce388a3d3c3650f4d2ea60da8dbe907700cc6c847ed87aa2ea23f5c0311ba51fa63478de28fcf143c6c247e585f636823f1c4ad1c411f6601a8df08faf18846cc42d986120b623e9c83b1c191f462598dde8f970bec6ec47c3839e37aa3dbc55b1ba11e962568da68f2f0c7c3d2478b806e35ea3c3c50f1b0d07860e781e0871700e46ca422783aa089a0edc1cf03b50c5617d8314840f0c0410341f983a607e20fec1d303f907ee0e981fa86430c841c544c38956130a19ac31f06690cee18f833a851f0bfc14741e983a207a20f3c1d103cd0826180820885170bfc145428985fe0a22102c301040908b60ea822c84530754114473785f63542188c2fb06210c3e17d830e877f0c8c1df4337863e0cda19cc31f06710cf618f833c87770c8c1dd43c386460f0a1dec3230779113e256844e88a712b422943a589620e92371c7370dc51cd639b87348e431cdc39047178e6e1c5a381c7370e051b0e39b86c2832b1e5c0ca46dd8f2e1b723aec7970eb91ca63cb87868d831e5c36046d58f2e1b5237ac7290de91ade39486b68e171ca438540118f1600423b3c78b0ecd1ed63db87b48eb71edc3ad45a58f9616923b6c7cb0ed91dce3e587728e9f1f2c3a747bf8fb21f5a3c0c7d90f011dae3ec876a8ea71f643a9471d8fb21c723cec7e30f391abe3f186ae8eff1f8c3bf476f8fc61dba3aac7e30ea91c6e3f1871a8e1f1f8c38747ad8f5a1efa3bec7ad0ef91c9e3d687268e331eb438c47258f861c923bdc7d30ef51e6e3e8879a8ec31f443b046678fd2199a3f0c7ed0ccd1ef63f286668f431fac333479f8fce199a3cec7e10ccd16963de85a489c31e74270479b8f361382374c7a109c11b9e3cf84e0832b1b9c0ca46e58dca0652371c6e903291b8637181948d5f1b840ca40118d5e0042355c6ab00211a9e353801083c7073c28381e285ab0bf416a4451895a11421fcc4af07f10fee25783fa874f12c41d343c186460f02260c4ab098112f625584bc897f12ac25f4bd183822f4270fc3051c3d043e25a810e89a712cc269431b86060c6a6ffc3051bfd382e1948e0a9bdb06fc6eb4d9d8d2e36726e2c55b1bd9370e1938dc29b6b0c9c6e24da5864e36926c9c3271b69355e18f8d9298870c1462144b98936355a109c3090425) (ReplayFast.packedGroup 6 0x3baa7e4c51306ee38727e3c5230a4a1a027e2c5ad04e2176a7bac42d1ee93f0e2f4828c9f8312647724fbf838a13327dec4f109d215221a8c05906a13eee29583529f7301540d54b899f722e241268b7a9f73098c1278bd69f6f3eec7db8fb906ca339a7dbcfb716993eee7dd8fb716953eee7dc8cd29edb0d746014c699eda094c1348c689edb3db45dd4fb986d60d7c6844fb796ce0d745aa4fb584de06027d9c5b1047d32fe0dc813a9023075c19285331b75203e407881109f932b60d981bd037223c25f4cbe9073e0e6c65f4be9996a0e746564bbf877211ec5df4ab997d225bc5f4841d157109b6112826c9f6315f427e4faf8142177c6f647e58d2e1f921d3c0a30ade0e9a0e4c1c90d46133a7d6c5ad0bad3eae046845b07293ea6312822f05b6067c14f4fa7838636ba0b6c147036a05b2750c1b31d4108ae2cf822a9d8b1a3c0dd8ec51e1538be1ae8e2e9edf00dc7b745b58b6a0cc27d2c76f0f893e8e12e8d7e9f3f00f47cf4fa180020cc27c6c0331f192b8606983d715c117361f185cc9f3f013c7ca4101806e04027cec27502fe01ea7cdc26f1acd3d4e7a9806a9f3309bc06d8f97808204427cac0c700e13e4e148823a9abf06fc6af4f5783a613fc7ab46e98b461ba27c8c04510753e3e01f8e0702213e3628281de9f17070434b83151b3e2f427c4c0db047d3e1e1678dc49f0b16b406d8273047d3e0e3e4879e9f0316747158d7c9eff06ec34784c11c32183a1e7c4f5079d3df62d6823e9c5738ac2e74eaf814e3aba3bdc1b51c62130a39dc43f0ef61cea721ce43062938c671885929ef71a541874e439c861cc2701c5ab1c053de606e83c89d9f1a6c24e8f129d1712540d8868705de3a2c7674f778c5e057c16e4f75895612142df87e91c32182a6c5c6991b153dce30285428ecf03846fe43bf8d961d9c0808429077d1c7638e82d48d8b149c1a943c182060f043b086c49ee319e42cc44638c46118a7b7cd751afd1e2e0e7878a9edb09545c34f6b8a360d9402383389ed30a440fa4f678c4a194a7b2c51d1ded3d8e28d83650a851be637c86a69ec317543294f0d8bee3c327afcd7f05ee1c943774f5d82b60b5a79ec0d5049a08b479e8d7e9df309cc77c4f5b8a2200ec0ef4f598df21bb27a8c4551c153d36288803b1afd3d26385860a9e7b1c143754f2d83663b3a790cf510f413c6e09a806a9d6f002c116470b8e6a1f3a374c22d0e161ba26e5c6910c161f3c39a83149b071a4418a4b2d88aa2c2c1e64b2189ca13d42eb4b1d837a3ada543c2e9150d2c4e27784e70a9d2c3601e8f489617005c0118098960f3d5479e8afa95f30f8c2ce8d8295eb0fec19983b295e715946d34aed807a2ba6063807295c70c24181822095c304dc0804a65859e299256ec51b0a812b5e6c68f2095a716ac6fe41d595da3d2c0ea4069806a0cc46e580688e971d2c37341d583aa2b4c282850315c12b4e585851115d107560ea8aec959f036c1204acb82363c24564cd7102752b1e22a83c6958700dc0998f1a9583004c00f811083ef0c141838309158607ba0eac305060e0c240ea8b1d03ee2b04561c01f048213bc0f84ac1860e0c240f741f79e9a0c1c1848af315ea2b7457c81ef0076013c7118ac283ab07545858b2d03ee0e6c58941f79e9a19fc0d48307061207c427683b31b25075657181d51e5a2b1a0eac1d51e5a2b5a0eac1d50ab22b020eac39b159207542d181f695933cb456541f7860e0c240f781f11e5a00742768acf072a11541cf8ad283ab0e6c18e81f703aa13843a38f4d060e0c240f781f11e5a010c00e84ed15922b2c1c9835d07461e5a0fbcf4d060e0c2428b851b03ee013c5644ac19e5a2b02571cae31e9a2c32571cae3160e00cc5908e238736077c28d8365008e1bac37986ed0d4a1ad4354879700d601a42a081b70146162c7114f578ab21e6a7aac30706061f4a3f5ce2b0fd53d4e6c681de9ea312c405381949e9f1d9c3794f4d860e0c24299805b03ed3d2e18383091bf5078601b825d026607827a4c0731e8f007404c4f458a0a00ec1e983671d9235fa7a1c51b06693d0622a8da4951b0b841778a8c8b931bc43d685c89e7f16ac2eb4f3d860e0c0c1644f3b81ce16dc1204f398f56159a532c003000a07f437e822c8f5f1ebc2c9499b85c229924c7c17f1aa526364c7898d05c6266a0f0c1011ae6078219dc3650a36011c19d46c9806e1b226fac35d0a3637d279bc3fd1c013cd601f8f3381ba0442364c1010d921bc46bf4f318dea35fa797c5ab1c15378e1f983e11bc62f42796c3070612013c0f74f2b8ae21642785c4291e153ca617687ca9e4f1c3c3954e898d2a39de0de8e768b6b3a240ef45b18b6a16c2792c6170c8d3c8e5c78c9904d22f82790c03703b53c7e34f8e409d63029c7584f1d8f2a1ca4261818308a53c6e0358d8d1afd35ae0d580e11ad53c660af862f08cd393e72783149e2f051430b82d48fa307243e84f1588e20e1c68b4f13838a133a0e3c1c71add3c460df8eca9e1f06fc2624f0b8236179c1fc4e6f892a39ba783c2230b7609f2781c511066139be1748e6e9be73564016823105452a861588f06851f0ac408c85e9051d25a6550896f12b610944b44aa19be62a8455c442b9e062594215895c883f3c2c21c841e9e1b04a42094f0b9e162a8c21d89589e171084211895c883f))) (q (ReplayFast.packedGroup 6 0x5c2834c4770f793ca62e08685037a0ad47948f098e163c22833c263177523ee0dc81af11f541960e084c4a0c71efc32050539fc600b21fbc0f70b8a0fda7edc673209e05042ba4f4781ce0f32328c4970ca1392e1178e4b05b52a967ed8d6e867b012419e4073807a01ca54ec6730cda194a012c42b154a10f421a8a9c80330064012809896c7004c7a348ad96c6414c6484803900e0abc4014895915a0ab444a4a8585ca2a127f1c67f0cfa037c7f150618896324282fc03b006e2e8a82ec6910621161e1928586a0b70374086428982320a226a7c5651a9d41661fe837c955714ac1ab4a9b867e11122c3c3270b0e2a6605583ae92d71a3c3488a98815302a402e495d808e20ea4acc1c1036a06ec4944427886a10a454d442592ae256420d895c88331064213843d08662aaa20cc42512ca10644b5505796c6338c1af8d04a0ab2d8c671836b1a65414e0998bb2a0a33bac20f4c558152049402e4c51849e31525c5cc771716095c6284d15975a2ee41cd8b9e92d334d468a839b19c5107e20f8968a09f174c66649a385be0bac17689a29353254c0d789a8a07f345467183991a6105c6175903f1d9a05c22c3c4f10b0d41362ae8392a09719fc33e9049810e02140d5504780aa0d4a725c19f05452ace2ae8d92954b392c559843315494116011810ca05f0ac48175039857240e281dd03b0d9d40e621a90389c6b10bc2438e34a033170434790189e330ca478c88e29eeb3dd430650438eea1cca812c11b0bce10d415b9024a05f1a140d7843501e616fc5644fa381e6277211bc2371f452226243902e900f201c1588888a083036c4c7503f83660bac188503d9eee128281dc1470d5d3d2624e86569bef06e434884351e52123c1768f490e5a19843df8df6984303c41758c208f7b12c4457861d0f7930860d78c21062140e607981b905de124c3e58c218e5e1ccc36986dd18412b2608c85e9159140de15989e498170a8c15081251b6d1b8660586e09e930ae478085c11e9140d6079832b173d161e27b8586a067054c11782daa063075c0ec82a0a05f06bc26087910f1e1b4c36c8c21984204ea80cd01909811dae21a8f0b07ee1dac3b847bd8f021ef2816c5230a953ec62c08fb0a05708dc16d50298d0a16fc3054bc197820f4c5d350278cfe19f406c810ca04b03dc2e18ac8a0470104086440b86520c942054e6384660a8a602c267183d197e217811b1cc63c241f18c0888a318740a684508c2330141af8bfe8c1b184432f860ca04305541e6501f85c6185c2df8644a03b02dc0d5501b8b86170451f50198f221e3c3e487bf0c1619846fb41238822048c20550178376120c1fa8e34a02b34cc671835d1a09404e45787571869404607b897ea01f06ec08c8e34a01b16fc2e0894a8fbf1f7c0b5500b8b8a2792804c5c10b7e27726c3c6851e020bb42e08d86a00f034c7b7416f81e605ba730c49b1cc140163e3860a95932b2430550038882134a71ace35097d400609482a69367047c1fc4999a00226cc4cc500181e203cc53b49b381ee26ca7ffc1bb036e243a7fec68f14b131a66348c1716ee095c5ea4ffb8d1212142604ff9845e09f27fbc3b907f13fd61c38d129fe711047754f818d1a3e02091c12307993fc61178dfe9fdf08bc6ff819f054d3fb608c8fc28d4f1acc35343fb8bce0fea3e3c7bf0f8d3fae34984c49fd3046409d4cd78d2612f25d2c32b092203cc5d24b5799ae2d5a5f9c36b06ca2fca7f3cb3517ee0dac6094fe58bd20ac43074fe381c606aa6c3cd870e5932a631f863b19510cf6290833c9fc3057c0ab83cc9ae300cc7c68365008e363a09fc13f1ae2182a7efc12905493f7600f80729e733ce43774fdb833210427d7c1991add3bce07083cc9dcf051c7738ef282df05bc0c181709ec300dc0ef41418ce619b47b0413d8282061409e4c21831205aa605c7131f85257e4a18a15055a27d2212c4250862257a55ac04d082525c61dc8e6292c7258c4b88ab5085e2aea5facbf5181630041cc8c209d8b016c6db4ab180ae3eba4b1cab112da10b44b14ab1887610d45584b5b8bd23b125abcb6d16ae2d3a5a9cb5b16e20d745a94fd980b2100c1aa442b9c9610aa7ebc1bb087617a408c868f098a1e4436987130f923f0c09d82570c153f5634285c10c153f4e08c8dbe9fa3013c02682a69f9b1a3c0dd843b09893ebe14b81f49ccb10a47324c099c6a13125fec0f7027512e65e88d9f09712fd66048bfd073a2fd2604c39b073e30227d1c15305b53e0e7c1860e9f03163c3078f758f921eca79ec59f01a208b2115c0d104553c5e3e2860a9e0b139c27182911ed2007c120465b83ae196a701c3e31f01378e2d18f3c8ecf380c3b34417882e378a565c42915952be61338af89d8b1a147ba4ac384ba2b0a6efc6891bbd3b0e0db8ec29d6706f473d4d518842354270dc3eb1f992ae670d8ab89d0b06fc7d7416d88ea05b2731c4211d89394601b8fa29c5f140c7174d8b860a362a725c43b1e0930d60538eb2915f053474248a7837a3a7a44bc1bf1c951fa625587e8905f0ba478b47d9838a39423dbc1b31cc51cde18e87d883a7074c3db44b98d2e1cda25ac4b50971209e28d851d186920964138825114e0b84417482585c60bbc4124827912e22bc17488269f9f0da41f683309f9b14341b483309f9711541ca4eeb8bee) (q (ReplayFast.packedGroup 6 0x429600f810ca147005403850a180822c2c086509f895a12bc2ce83baa13b031c586509b80a22bb284cc0890059425e06380989e8712c42578f42a12b1df421f4df19be2424e25684af01a60ef2848c6a50675423e34f84ca8deb1a7c6cc46e1808e0cda283c6f51f190c3e31d85070acd033e053830e819b033c06680d10dc12fce24b87d09667016c5994b318d3e15e4268819b076518465988bf30c212cce299835296632cdc598835d166510462f98410a11b13b4272854ea01716fc805508b8b6616bc34045ef8bde1a042d984129edf09a47b750898a5207d2843c5a90b4e1a02784c1bd0d223c2418a507f8c2a11e43204ea98d2e07047548314a0fb0c540c8872f0da63bd2761c1bd055a3b7476140c1837a0302727c5e70852183a6cac33f1b2a069c1d940c19c9e030283ac11b0bce1a4418a872f0da61dcc3e48cbf1e160f8c30543fb823610a41fd4ef5836e3bd271ece3d100d3c3e3498f0ea0a70cfc3e0504f8d1a3c3c3c887930f921ed43038e2b8cca164a037c2b91b3901b6203805906a90006037800100d90e2e286838b0b3e38aa825c52f0d01406e80d89e5147a171452e50278a7e278a7f7c1d704253dd629f8f75084d3a7674e82a69fdb15c42134feb837a0c4a213c68d084d0c3e2b98eb1061e08227f1ce4f017d35ce01b8d7f1ae603ea388c1bd12c106162af838e830706140c187109fbf1cbc39587130e3641d41464fcf8ce619a42cc4f878a8a151c6dd495b8d1a256a738c2cb1b011c0634881c11b3a10dc754430f8eba1c02082c6951ce20c3a07fc105000a03fa3bdc6930ef5163e1c3856f0d0e159423e86150b1e1ee4394875d08a63d260c583a49de70b8c4bb4ec993fa25ec1708a089d8b25e450c82e913f5398e1fa81f29cc300c47e74af98a0e2be26a8c46f1aa1389e2888e268e2b05fc38a48fb836e23ea4b5c68d12d5396630f904e9ca717c47314e3985623fb270dc0351c3508de31482369c6b188c7304d8f8bee3f7a6b5c5331d8934461928d6a877f034c1df4ab580a22ad2684c5d50a9d30c67798fea985b1a3c2604029818e00a2613c8d911c20ee44664c2587c207ca611cc2319a60d846734c2386ce0d6c6844c1b867e3baa5e1c7ed07aa0fb41e98bc2955f11fc2458aae97b300e401d8b768a5b14b40f84bcf8d2638e42c84bcb9412289c15c893887530ea44034b7d845e387a55ccab9127628f421d8a3895473c34222485994121f9451147bb84e20a9a374c1b501e638d22c3c3a91ca5156e52c8a150572250a201c36b06be34421d4c7bb20fd0c761678de283e73d34288803b1d91073672c82c88053087c0144141971a2e5c1ef8b90805305048168029070607cc0a08a9d205a024c04a808f043600a41ac80b9018a032410b837d0b0e174c1218679204e073413b81d920a63d2402c904d054a1f4c5f08cfd154636ca0e6c2430cfe19e413882c9054e01642018d5915561d9c0e683a910b22fdc7138c07063a0e6c5e78bef1846306c5be8bcb17b2156c069851d059e1ba242cccfd1b6600cc7c88d7f0dd61bcc37d87411b1e30946168c271f0e30c240fc81f10b2070442141f3828240b40f980289fb309fc83e82789f7709fc72cc29104f907ce0f9837c9c4f14242818c2299fb1414285851119f9363e1988b7f07c230e264fc52d1b6d321660a839b180d30a661483f507c2327a614cc8507c631f2551cd8f1851225620984448e2b010482d454d8b3a173a014c21f0052086c0478095042e2a8c2c3854d1e92413438a480385c2396238ac44b004a25a22a6c84b10aa2184216884b10aa20fc40e8e27107100a610b80290cda03242688497038e2254062858704360504049808f0a9919f62be8da515311536339866d0ca6174c401846d0cfe19f433c9027088e153413b81d904463f8c6ad81ab0826050c0b081f31fde1f4c38a454d8cf23f141648f0d025207cc1534029842e00a429181410a9900a610d867f018a19f4064866d038e3edc2958fd90356412c0f9858709a2125c44a86730cf2050432985d300523ec47dd801f02c23fbc16487d3210b31ec5a0836b192900a601481d91c3e058238ac97b127227b451387151439420e5a38cc706d632ba6c7c0451b1d33de27f850919ed363e0198d8f1afd36e61d48db8a0a707648294f478b6e3d1a4acc2af0fc910962ea85148833106421247df8fbe25627a4c6730cda194c0a08f48a10319cc33686569e93174c7d84ef38d2638c272cc1451e592a8e339866d1eee2a7e250865693530ac4564496f83720ae4403495992b226a24b0c6911cb20c523b5c3b90ed5256e7f5853f1c61109e29f8592884b10942138a9f083a2a8a44ac6730cda3d22401c67f0cfa3bca215c80311290096215802512b62584218896e900f1a5418a480390060ae4403476b81e61daa83fc6950b2141f606d810c9da706bc76947159fda06bc38a8ed2a0f7070434b84c51b3e393254dc37d15360e0a496c32506f51f7e4ac81b9036624b2323c617028a1f7c32350798ce619b432981410ba6343a44ac89510311c463888fc28e430bf42f482ab044a1f8438b872120ef3f0c83ac18905a941ce2e08f011cb31c2c3064049809207a238ec4931cb11c4638e8710a0e31594792506f867e104a836c5d304f926ae17282e713551b3636687a8a0d700f404c417181e2) (ReplayFast.packedGroup 6 0x2032407c435101d21ee467841d103121a6793828c8fff43a440647f1885e43a237ec42d1019177620a840b0cd60c941948faf081901de1548076878706cc0a3816a834b0694340422d81aa0b3c11686fd1b8907260a982d6814f12bc25683c280ef36bc2154021814e0d644968021003601da053cb6f181e3a2443d8d31012a1194053847109062322053c465014e1fec3fc8ecf08fa1ffa053c0a708ca177487687f103923c4c421866b0816233c4688f29118d1fc6474847d11bd17762328ecf11be11dc42640a788ca21fc04a87f1014e11f423888851d9e2202053c0a7125a017c27c84e919ea21a40f9888121e23b3c2ee487b9d122dbc496805f08da05fc5d780950fe2029c43488811d9e425c43e4869837e375425f40a78146029c43d90f510d12ebe744817f181e0c9c661826317462ebc1cd8bc4a12f13e427485dd22212f1e1328263178d3a2649680270036425a4cdc21d108526364c6899a9a3f373c25140a78142029c3f8910910f52dbe6718243181e07cc68f8b6f1d1205fc6984e898056006c0864b6f865234ac1f08bb2925b0c9482b892c96bf08bc150829f0ce23a22496c92d10892d3e5a78b5f07362dba68fc32706520e641ec8d1e99bf0c9c1948cdf07be347a290cd89066101262908048a2230ca41ea8cfb221f2f1c1f08d46a21b19c4329510b88e2404a884c325064e2a62740ce8107692f0e20a8bc2a20f0284882c1bf017d177e0df85df0985440e10f8098a1d70c9419390ea91af125c2314891853207d2409c8130c5620123fbc8911e1a235a3f9c7f31e1a1fda880c1971b5d23ae88088e70d2623aa880c68d0d1e239287fc327118a238c78a88e8a1fb070c18d4d178736345a72fc2151085208e4118f0d1055118e193832908c51d5e72f87570f4943ee7728098a1f316fc83f50f7893211924adc43712b543d62c28325064e02d41da50f3833e06640c050f1865235366a18cf507be3532877c48308ee237a232c15508c943b6247847711c543ae2bc83aca1d310ec4674d55816a3552446c88d1e1a231a5ebc26517ad439e0a78107030143962d983c6959316fc21a8ac89f4b179c15c8f0b1f4a182a4d1c565179d2636177898c933726344d1899aa1c7053422950e19932305c12c8cca88bb1a0422e8ee6a1bf338c69b83f51765437667590db97760f846974f2585c63c924d7c4710916120c4d750d98912120c51f50d79096120c42a501da092407286ac2b713ad16d628885b4a1a7285c868ca0505c62972867c9e1085a277284ac42d2129428e13a82caa12b24ec21d8a3ca0ef05fc7df4e279fbe322e0738d7898330e6c6454bfb97f630641f08b7a980316ac1e64bff99fa389c60084ff17fd16d601d85b4a0e3296415b89e29c5b17dc16345cf9c5a173a815c59f0459406e1cd8d34a003024482243bf87ae0efa75bc2cf1d6e07f27efc5f720013f0e22a8f469ee70cfc8574f638a3a3dca22cc55f08b20e52773d08b07991d2684a87489dbb16ac75ac45507993956121901a93570bc42e0864a933b0b8472a448189023b9a4c6c98d134626ac4ce4a8189062a02715c4b71d692bce2d882408f0b1a1c5794187870e18740a688af08a61e140c3875b07490f061058db6818713641e040bd817a061c061460f8d1a1cbc39887c90f6a38ac3074ed185fe04643714e89833e0b6a718c68b028e12047964d4581463a2267cc471070e114a641c5f1054a0a9c11982ca88a7130c7688452985318a48154be988da1f425e0c68720e12e56281836b00d103f617380fc93330b046c748f78ae21a4c7188f0e905f115c1e347d5972a0f84641414198520502390d00913cd1c7e7a38f0c8e3709bc165470d827a1be60dc8edc8d9b2fa466446a18a0a07722a4c1b920e9146663f8c9b07c22e4a246c4ed09ca152a1f4c4f109d2152a184c4ed09ca152216ac2e313f90aae7758d6b1b1d0a2e184869f0af61a02136c231053d079e37c81e684d714742a04225844a2f1467c83e11a8908965e083ed07ae33c20c9c1b9037a23da0c7c01d214505262828f8d1d563d8a08ec999128503f615582250bd2185c34285c10e361c343e287d504da09ac7ea86090c8a190c1f484ff023a1c7c41782d5031e0524390858b0a3203f20c1c1c3030103f601b81df0de61bb436586a901fa10f42a0411d8b82185c342822505561c6c3ea86430c8a11b42f487c50c1213fc29b870d04da3f5420a826b006e3f7c0c187cb0e260a2c71c8fc30a3a064c08e87210ad2162c24686a1039224da246c3e9091a10dc07e86cd0a811a865298a130d4216620c1c2ab044a060a38dc70f0e3641da866cd6b016a2cca6cfcf0f1b3e201a865c155038a12640c050c981421b9281dd03b0275160e18485830d01431e34d84970995133624b810e82bb35bc266864f0bad05660ae8158a13300f484c50c59b023d1c6bc50c38c8a3a4c82e50c18582378285fd0bb0bad42f60af862f8c5e0b6a0b8c2b302e142ee289859889d713ac27d85d6a173144c2eb43498b020d241d94d958cda19ac6ca415982b200b285bcecd06210d061a08581076542d61d683af0cf23a060d384128c57057c74046278c4e18ac27e50b38af235a2858c50f07b618f4132854ca15f02ac1d95045802a4112856c3fd08aa3f2c27a83c6a157085c6b550a98d36071a853c69b0995)))) (q (q (ReplayFast.packedGroup 6 0xac00d8441021a205c81a88b28ac74424013801b013110ae1928327065242d21f4c07706520c9c0c388a50c562384416884d10c6102c013801b09761a3c70b84a10f1a1d541f48879186a230c884809887d30ca4193862b11c243d478a88c280ef158c03b846d109a061c431840b004e006c192842b0b760fa404c849d1d7a1fd44508d5f209e15cc02f853706fa22621f4c32507d110ae0c380770ac62134192842b07d3031c1f4858f06fa2112215c46d004e006c19380991c6a127475e817f1142227c3fa842b1d0a226c87a886c8ac7213443184f909d2175c2b185bf0aca35022b1c4f909d2175c03b884d030e0c941938329115218ac25388e302fe10ac46283ad0ce63bf2215c32706520e1c68e8bad07c6344a03bc84d10c613e4274842b0bae119436f8325065221342328563030e22a478c83b911ba3c3427c802b064e18040a98efd05ae19c4334887f047a104c4628199070e01dc7da8c8c8c030ca41938187115218ac4268465004e006c192883101321a9c54c90fe88cb18042478465106110ae21586250cae1a6c205802700360c94010844b1d7a026406383e906f910ae231884d030e227c23b8563085619622b1c32706523484677839b1a9110ae2dd8327109a061c231889f08ee218c346840b064a0ca41dc889d0f4217a43de856308563aec2098bf5022e2014158860b0f9a1f1436a870f051a378c07a803302791ef61938d27064a0c9c1948387216a226a3d0c3250652227478688868dbf16fc6a74187909a218c0c386df09f213a42eb85bf19d60c9c68e87898736350237ec44500411b7e0c3886688cb11b423290ec8bbb12c42ee46a789f213a42eb840b11a243c447181630056006c194810d10362e9407988b7177e110446e4601892a1244468442b864e1b320c3c42b030e118c2368329096a235c166840b0436207a2b9c86306b20cac7de853f19cd13c6353806a8857009c0c3801b065212d404c43118372201a0c3c1870d36009c00d8e3f0622390404c43118ae613c423681871c7e214c1938329085643d472f830b0c0220b44618311070e309c6894601843210ae278846d030e38fc429842b10f22084875886f115e1e2436f86011d42210a215c4f108da061c71f8853085620b48759013105110ae236818710a6218c30086fc8623210c17081b310c61a440a6832506523c3421583110e661b74394816b115e03cc40546fd90860b84348814d1e5a210a300ce3f101915ce278846d10a6233487588b90432404c43844f188da061c71f885310c60c94193868d09e218042b985690ade0eb445c460190c60c9419486fc8ae70bf4013801b064a0c9c3de88b915320262278c8630d1a11b40c38e3f10a6187425682fd064a0c9c19484f10c0215cc3d087bd0e5220a43f190b5105515ce19283270ad215bc1d6882889e3061c71f84f1101a210a278c1871c7e009c00d8099064a0c9c54c82e1036611b442988631d421b5c36c877f0e5a22bc3f1905d055e1ffa0c3c853030e13c44cd847108162f443c6877f115e43ac431840b117235443f9418789e21fe4431869121d622fc0c38573043221da3fcc8cb08ee397c43b90eb202622fa3fbc3b913651fce3ff82af1f151bf62f385e9111913c62788863064a0c9c1948875110a1bf446688e511c2354485a88d88dfb21d444290f511d60bf443187f9095a187437e87f710ee20243fd866701421afc05f81b710291bf630e84ad21ea23ac17e886308160c941938471097a1e5437e88190f411bf62f385e90dfa1ac43f9487591d6222c72f88b10ade061c3fcc8c911be21d43fc84831d09222e475840b1116061c46488df0ff2120c25e87930d7e3c42458c8e511c2442c43c44f1a212221410b84f10ade15cc43c44f1896223ac17e88630816061c46488df11c221d42418cd70f1a1e5437f84f10f42086c4218e0f05a63aba278c3250652179c2f484f0830f22c4238818691630bf443187f720d2232a445c6630ade239447081c1029a33e2442c8eb05fa218c20588b9117e230c45e84ab1aa211bc30e87ff097a17a43ca87a10ae221bc4ac8e5e910304345dd487f864a0c9c19486710ce63a0243ec1bb181121ee7198c2c90e708bc13b486b8ae2256a3fbc3250652179c2f487f690471d7439483871e92396a409c3270652204a406c027003621ea3ffc3250652222c78688ba8fe70c9419487f28fe317a471c902b0c151bf6192832910d63c344394601864a0ca42f385e9104517762b98f2089e32354786888e88d7418c3c7440b88161ffc406840b882a0c9419484f1081a0664235840b0cd6133c40a87f111cd163e19284f7818e3eda235c46b09e31bf4278446b882a13e4274832908d605fc3008ecf09ee175c5e1858f119d11ae20a840b0ce20c9c1948325081a067c23585dd094121ee10d8098845b168c116480d885e203240cc5690759203e34580c0901315bc2b888bf21ea21da37ec87d10f5180630087f10dfa20523f8c4351011180647387f11031163e1928415081619e41938329081a069c1da819f0ce211ac27c84e9119222e446688d10bae0e1c2c785650c0234a2406c42d10312026467843b119513de20a8325065210340cc900309ee22c4467843d101913de27b8435086622d227bc81908622022278c8c709f213a427b84f1101e236a43ec4290836) (q (ReplayFast.packedGroup 6 0x189e00d862682b3006c0ac4151803605423fdc01b1d051fe600d8f868fef006c7ed47f580363ec23f9c01b1be51fc600d8d0e8fdf006c77147ed803639fa2bac01b0ae9196e00d865a8fc7006c6e047bd803636ea3d0c01b1ab11e0e00d8d5a805b006c01644fd803613f2320c47d0ade1594343861510461f743204777885e2ff23b3cfdf059106960d181a48ebf1a2c79247578616263238ec1c11b3d1c5e34b90648e0f16cc417465f8a0a39420c9c1c103250a2e259828a84db048413640ad803607fc0e480ac8c8f06ec32f42e985d2191a33ec67d215d1bf60d7871c82e306e40b846e5856e37da36ac2b318411a9e345901e89d716ac3b343e989222aba0ecc671054d057e0558d688033006404a81c906021a9c3f780a109d606f40af84ad029a1b9440081d903ae046408d88371fbe213a0afc15f07d21a6400c8da910a113ae41f821d07d10fe610e82c887d31a9c0af801907d21a746d483f909f2217441b81c90ae20c043f7886110a22004050868d0bd21b540a6861d036e3f4a1fcc85d0fde00640af83e921fa1a746d48861058e1a340e480a10ae20c040ec81d71fbe0fe440081b710a2213c0a6861d09d51b56256885082d710ec7e682b109821e4200cc81d0daa1fbc10f821b003207640af8e1f0dfa20e441f885d0366267439986dd028a1a6c720846d109605ac07988008dfb086c0af81d91c3e20e4170883e8dbf1a6c75243e9839207fc110401987d2086c00c46d581720062361c6231bb90fa641f86a707d20b8440e43e990aa0fa440e46a783b2057c70f883889d7179c08d8dbe87f312bc25688d282bf13ac41f815f09d607240ff86a70442025441283f919911a9e0af821f10ca1a9c34587ef1d660722353c86505c620e2300c42f1f15057e43281d905ae054c275860102bd192e2d18a651bc5180641f82ef1039057e27581d905ae054c0af883f10a238c440e44eb90ca0874430884b09d60fe42df8d408b1f3f7c22241c99066072410b87ee839307244198215107d0726419858f0d4e07246a28846839320cc32580a30c0220cc0e486a705c20b8c2b78865103a1b541d2875f0d863c4236ac3851c6a0e1c42846a784322172300c6011065192e2c788468c03180441c41c983922152324c42d1ff518be5ea8be104922dda315c1bd100d182e7ef84468c03076416b8e37034219cc7f741c99066086410a82170b1e00640e48e3f0c021ff446088ab114623b40518b1c8c03163c43286010ade211a300c5650d0e211c3f7883f014606f46d3458f816a16147f74573870e1d5a0e4c1d903910fa62458e8e82bf057c1f444c5837610bc26245638c96197432445438876406227cc2c11f4d13a6338866b22020b6a260c5e902321b4c38987c9027638e430580eb1e0d11962c2904c845307a426e822888c705fc215c0891cf1105e34f8e3f217d102e28e85050a850fe642e856510c90f561ea87ed1786443a1f3d05707f20f9c1ad8b5487f32d341f3c36306d2334a1e8c3e707ca0f4467943e983b218ba197c32f05da0bac4db432f94f20bbc4ca432d8d2a390a194c1b91c7a32fa193c50d06610c961b28c78851b120c3f24187967e0d745a240ef86be0dac6444077833236ba015c6890981009e25680f3207500861dc83f9031237aa00dc01b109a061c2748327065233746898021065a0cbc1f08d1d175a3be462f8c071bc632f2010c327065233741ef8d12803721340c3886309f200ac274801b064e0ca403b80210c56235c87b85d7115216fc6758d2f07c22202010c077004243ac426886309f213a414685d7064a16fc013801b01de0ca4253817f21b90c96471838711890a3603b828d093a0084013801b22050a36013801b004203be78f90fa80ef213403b846d21de118c2324077830e0c9c19480770c562284077889b06520c9c315818710c61a3c20584bd0f261afc010821f1e221fd208fc625199903be875802080ef00840c390eb00ee202c1c3881280ef218c01090eb01de213403b811f070e25c43ff411f88160c94194888f1e1a1bf2077c8df070e22fa03bc863056217a40108589109a061c205832506521a3c25e8aa11fae403c3c8805f01de1c4c3e4892d0fe23f94305844b0e0e14041f183f506b21aa456e8cd4804321340c38863064e0ca403b88a50c5623841f488eb11ca0084613847708160c941938329216a230c1c38cdd097a386408f402180ee0ca41938187114a18ac47083250042236485a8ff51185047e19283291e1a224c2f4840b102e046415890170c1500861948ce110c6213403b8187114a0ca4193862b11c211dc01083e911ca0a342f3815309f213a421585db0bae37fc7f88fc51df2224c87e811f1086105c1578b90851b179c19483270c56238420585bf0b8623bc44186251df640cc1118893023e1fdc3bb876f0e2e1e341468bd10fd20aa442181ad063510ae1948d2e87d300841948327030e01dc452862b109a218c27c84e907d2309c71f85d711de16fc69743e980ee0fa421588c287d3008403b8329064e061c452862b11c2213420584f909d20e1c1f48c270ac63b3c66f85d71a49158e1c3832708823a5c45943e986520c9c6894021909a01dc1948327030e229431588e108ee218c205882d028e0fa4472856311860e1c0108573184e236422787830ee63c2c40b4573905a) (ReplayFast.packedGroup 6 0x306464b4b8d97222e341eb8c7c92b300644ac48b199c6406c5fa81f31162348a5c8c3d307da2e4245fc8bf1e4534466658caf07ea2e62687cc7b171e0fd464c4cf9857225e267aca3d141a0ae449d4cf39426295415c8940896f12dc4ec4cef8d0a430a3fdd0310ff5337e15b8a9292cb0ad415989648e7b1cf42b34cd7992e31ec1cf8c9299ab038c0d54cb199ca2ed41fa8d3c991b27fc51b8a2b138e442c51c4c8b92f628a41778a0881fb285c4f589fb143203f44eb4a0799163b1417782e1140d322e4c58ef312f132264f98a5713c2295407e8a0097132e245cd8bed04a6316263cc6590e9a12824cacb07132929263c1840e92b315d44ac475793020bbc52444c38eae3b12235c68908d6130a244c48909062a5262fc5750d01237646e8680980f2f546068c07179a08b45f54c539d563d6a613c6990cad308e0468390984322946db4c098b5609f25fec54709f92f4e31d8b6a97a306cc18a4bc390fe3b525dfc6230d012ebe083810900592e961fa83e319612dbe5a38cc306c632ea5aacf391afd219e0ea8866968b3f7c6b58f0c967f007c446482390463f7a58ec3fb141d2c661e583d482af0b740ab84611c6d13a64ff8a39141a13a451f4af39282284c15689f2955f03640864aa98916120c4bf4aa194262954500898515331a44401454994ba251c50c8a3f14920ae42a445f390fe175a1a2c5f306892a2e2df8a0c94ff19ac7b84a6581b2408a530c7a10591290627184ef0bad263e13a898e944310ec7bf4a1b98660e6c61b49b3803200b22d8c30709fa17d42d88c0a934712843a684a8933b24c449b82b51289266e29285f8932b21fc2d8827c918f2aa47588a60917f231c45f825f177526366758e5d173d25c64898065144d256e2fa82a692b3158427e492d8a522294467490b99163602432c527082118a6182868110ca18a2477cd3516d20da467448eb8ce223aa476cc7b0c0633aa475c5610be90b6e0ab81ab01be0b6a474c8811bf9150e0dd85428fc702dc3f148e789660d52472c8a503dd238e20a905091c3219c0fa429985321a0246fc1cb05920a5c0d540e981d200b2314c62909f9237671585f309f90d161a2853491b706ec47a48d990020d4a2fac5f50be213f22afc55f0d01235e21a902891ab10d407b813c91a70064468c69911231fe432945318a622242467c1f502a21e840d548cd8342232e0cd81808843285c2108a0e919305f40bb81aa918f22fc5bb41cd839a0b2a364c25d0d9123160698f6e917322e466548c399762d1c1af8cae9183320c1644467819203140d5415982b2119a45fc25d04c2305a45ec63f0c7a35023ddc54f05960b2429287ba91771e0c20648b984d22e6245bc26919a111862d8823c834b11840d248b5987e30bc31f8c3c88d3189c23448b3916609741238b8691672e3c1298c5282b7056c0ab802c91630e641f88d1c915f308c80a48ab824203a2037c06f1f99222621780f705661a5c175888880ef08bc03b46338d0a19843198608915302b410948a580ae014c0d548a38342370c5e9857d076522861b581f2913f363c1e5422b84ae08aa088c023022122760b981aa913709a4731489987260e442af84669027142c0ee44b38966204a449c4b31dbd20a62598828900312cc400488f8966407222ec4b308b922362598ee6911712cc76d488789662bca2c1c4b30b0517be25985ee910b12cc7d9488389664122440c4b3211521fe259908680eb12cc03a410b8966042a43ec4b31f8d21e62598de890ef12cc6c545b1896616c243ac4b31a2121c62598efe81c312cc07047ef89661fba437c4b31dc121b62598dd0842312cc10847d789661f5a433c4b31515196e259865a90cb12cc6cd40d989660362340c4b30d0106ae25981aa90c703cc21a89a890bb06cc17090b71c49215601e8f9490a7286c4e18a2313fa442c5104851896605cc085484f8966204c1a945af89de16bc73482a68b9f16742e744b39c0a12cc58c484d8dda1aa456e484b86f6149c2a5484789ce152a422c59d1ead210e70a82a6907f399c10c8e14907308742a8483789de176a3d4c5070f51192e2938356896f24e41598a08879f0b3c3254397879e0e5a1c5c257071512ce25984b7157120ce3c986bf220920c608d887c905f0c14259869b0c4a2002416c4890fc920ae15b90728cd3125c72040218fba1ca43ed8773004113a617184b880ef0b042748e4b054619a403b4829807a3b7a412c825212a28f42178944904b250452a84351471208e6b58eea8b9f144401d83df0b9d20867bb8240903f122423e8a7e8d6f15c435b481d86aa3eda40dc6870aca3caa40cc48b1d09205e2b881bf0d6d20562448e8e902701647dc46438d0e170415a86431d263dea0ecd033045e1e840ec4655872a157c32b449d8caa283c24e8a43102624f415c8a4680df1e6439a806e8cab19545208817102919560e1869d02aa12d424d8654902f20640df8816903320643478a46903311c4261821b1216376c10a89c8816702cc01648178436242a40ace3f1485204e23687e4901b025c048878288a7051c0da8452901706fc6ec474b8e960ce2404c4f30a52149c02e802c8e9b188c32946b78912268a19dc0350676011c3a686a50d6e1e8c03584351be920160188f1a900314ac82547ff886a0ee47d2401b803641e23fec01b2131))) (q (ReplayFast.packedGroup 6 0x31fc28e8cf706d615043d48be490cb025c04887fa89873ddc261486391060262197cdb512b106764db893680b3016434f8dd3033a411410f8e78853f28d449d84291479067610e8219033a0a7c6b5837b054b0f9c5e5429f843a01640ce8cf504321f4c155869f1ade066414f8b1900b208740ce899d0fa61a7c6b78199054a14947298219055609b46fe82430032162428990b909fa18c42aa8cf5044a0cbc5fd84a78a163ce4409432f927a10d420e8a46833b08640ce81f11ad60dec20c8c90833b016434f8d6f033a065c6e984cb0b2a087419790c710ca396425383c704fe144c326887d185232446378b8d10c626d2432c059065e1a7c2658d6f033a16545e187079722022422c8ccc894f09fc19780590d3e35bc0cc8865218e066c6848e571b6a2e42197c0590d3e35bc0ce81991ba6132c2ca821d1a9a129c13f832f07aa2c644408707053e266c43c432f99220cbc4a844a780b21a7c2658dd3094e16546b7819d1a9a06640cb821d1bd211545c84de98282103c3388c6f05ba15d26a6c87f217130a600c8c290c522d7c2fc4acf84f22b3c13f48ef820e196a39ec05b0ff5189e284873d066110ae215817f19ad10ae2158b9080b3016410e8219043e189a475cd290725189e0128c910fa62f2c4ce82ab11de0f9c2938dc70a9e0d542898b6302fe09fa2aec63b1c0501662a2854706b216542cb821d043200641bd8d6b1bd233cc3e9899d060e0aac2d8824304da13d455c80590aba23ac75d8627090617cc6fe8d4c91d7087c00c85950a8e0dec10c8d6b043a37a43e982ab133a165c2a285b1157201642aa826d060e1624231827f1dba33d42f9822517f618c4285905f0c973ce40ef405991d60a940d380590c9537a64128c9097232e4463d4a8d803e2a326d3cb41026a2e3a6cdca1d127210d45134d8b9b1610cc21889449b17362c49d4b3383ce30821a8cb3306a1362e21e8a3c865f0cbc637493d99ea24f420d894496970db45a5464b9ad2192a658c4fd1336157262bc34700b9306629388e6957721f427e43519b1e0d3c1a8852f05492a5e2c280b504252a4e479891305722412547c681100217e2546c01d02c22292543c013214926c66058dfa913f227c79d484b909615422e8cd6b06f5172e2e884d90b9526861328c6e931b433c4f24411914a399a0f8c2ab03de35ac0f881270821248e6c58a26923f335411f491b9eee3692468c807062a25ac55d407180e2231e18382c880e301c445cc0c700f115d646889a1150e2a5216ac32b1319074651482d5141101c60e88575059609c4164821f031e006401e8f9f00e229847e88c830cd619c453f8de90cae42e2313cce303e6303a2bac0c70ae916be62b8253173115d60e88019031e1c6c11082cb04e20b2401e8f9f14c226c229acc0d07c22dda0e8c1d1059513a61329066891322e45f541d1818e3744154862705923bac7f985f70252369c20a8115151a3f3c28a81d10e36063c00c805f04323fe466685af079a15d42cc8683007a3e7c03885351dae25641c28de908be02640c081ad118e284c658848909d1231e18a8ea90e661cb4360875d0f7e02f446389231236247c24786a6951b0b247758115152522c601e8f9f1151189e063818f00320b2454b8a8f06ee15142a38597007a3e7c3d08c8309fa22c43138dd30131234654689a09163366c70446278b2e151c2a2824306b2234413e829510f215743138ab9093e22c2547ca97018e37440c7803d013230647728a8e9bd300f40c78c190131379e2cc8d9920992a5e12180c70e36063c6e8835904421f0454b8377091a00f47cf80ad042619b41c980991832374c55c88b0952f031c1648a938a2a3e7c110871b031e006401e87a1015a320c3f88212951f11141bc49b1815a3a723fbc7f70b31255666e839d19d10fa61f489b092a325444aa841b085224ea4aac955083a2a4a4a8ca9712a210d45474dd9886a24f26eacc0d07be305a119c23320d937460638051007a01c26e1c3af215e15f47d54dc184c63d326dfc67911d536ee38f8444807300e46f34cd581be33526d3cd7906e63c326cfc3450f79366e01e817302f2224a6c5c9d9056e24e26acc5051d5a077a5dfc55d071d2ac64f2902713b1255e2ae83948b07255c53680f11359157e34e8bbe8abb15742af413d81e204f21e4c455079108462c18ab1042126764ce8d591ab70ae481b4d59a1aa285a693cd27142935463318e949a9f048c55c4cb1890632c26a4c4590d01351e42390b88b7319e433985b90fe9211e27788469a8b0f646a34d2f85c628024dbc93505c6251a4d3c9ff141a0b8c51f49a1934226dc17189a69a531fd41d94d278a7e285a174c1af01e6124c17448239af23d1c4114863927610a451a471b802e381a0e8ce130e35034606881d08e37063c01f80710ff61c6c7e84831835e218a211c4231061114e23a84528fff1a443ff402188f200823bbc1bb0eed2b263428ac89a4706e469148d5856e23522d7c5b70b5d20862d688209a431a44690401b8032006a1c5c3f5071519a634d86689a4b00ec7814867803213f20f3c1e510cd009e0d7802683a307440f345dd86021772564c2b11591348e20d9074819b0bfc06646478d1e191a690c4291f4931f6245877a93571a144d547f3a0621fca60cc17d02ee20a2413c8270a812fd605b81aa9723) (q (ReplayFast.packedGroup 6 0xc7c3a54851832e214232ac0890ca9190e176864286770d8419d43cf849a0f3a53ac56b0ada1e6a40fc81f14e92fd6527847514a92cf659e84e71c0123c64788c2c881310240d54137826e04e459742c59ce20b125f8cf47078e0f347ef820b01c123c60dd88f0934308f411d80e31bf117c627785f1181515361ef854c8cb707940ea865a8b6319ac2d8425b9342438412d825f17d52f8662482cf18c52f1e49789d1057227025c5c48b1abd268687089a117c123b64768ce6849309245c54b7b994a31c41338b92916f22dc5e38c0516f5106e20d8a47083a251220dc41b1bb12fb67ff88f097af14fc5b341058cc604125e7c3651a0d2e6e77e903c916f2e6c45b8bec8b0335a41d7858106a92cf67bc815516790f461e88d30973b005c7ee413f8bd2046409f4239860a08e2305c60b181d17262e481dc970f066c6b747fd80322c2c3fe4b8584ca173a546ca8d1b6d2e0e5cf8bb706d62cba465c3b31146232a2d7c5af04c609345c348338cc62f3a0b5c1bb02d512f641984bc96bf1a342c84b5384de42f25a1c2c914c20a9a533c4c71a91298e52b8a1914ba01bc4a349af82222a1a4bbc091012e00b2477c1e503aa23ba3b5ca6314ce0b844c843e9935e1dac1f442df85be25da59ece011ef213bc2344297914a0a5c5fa4afb9eee3d741ca499fa0aa267c1b3836d1699267e673836916cd0e9e19983a6849f093c5bb40b3973e16d45bb40af815e02ca305c5b519c5171e16f899e8a1b17a46e543278c160b1a0bdc5710ade27120bac3270a1a171a088c17b02ea06aa00ac015022126e64dc8c070b6a08b254fc50f0b9235fa540cd1906d62d7253fc60b059129ce4a58a6900de29d21f8cd311a6e0fc46714a21995e16d45f549d58f420a9a188c60f062126e65f581f3195d266e3398d9e932b2204700484fa0860fea421c491091e262a2fac5f51085207e53c847314e50f6e03d8c6887a30f441f883da87a30f446a28cfa9007084c11043e9935e0fa23eacd7915711e1652b8d2f142516ce7bb8f471c6e0b5c2d98fe08ed711dc24889b88b1f163c164472194723aa45064711903e2a02383c301219109562b78784845b311462e8cdd045a3382128c2550e0e09445eb470798da093460f425599a2316412a8bec8b6319c433c867b11b915563e08bf1152d13a61608070894f388403843db87b633b2244cf4718120f32215c48909d2305c1338b76880705f40bb888e86a327544ba82e113ad09865a9840319b60d9467f424b9caa1c844f24249849209841258b8484932e741248c5a861b028474d426d8f7a194a0f8c4b30356213c057802c830f149c72241579cfa283a0a0c0db110903f62238d6e80b3061c1ac80fd0282016434f8d991f6e0d440ab41878282016434f85990aee29fc6cc818701fa08745e5418781fa050402c838308820df41ab8013003a1fec0abc21d0fa503f602c81410d3e2e440448de681df03f40778186828308740a087d31b1e26741368059043e1c440ab900120460c94772415783e2111c2a2869f0a8e1f4c00c8595043216c427a8cf5133a09fc2dd85d7082e1fe436f865708da055c21584a7142e2624502830d1005129e15c8979141e1dac508442b968e04cc5cc4157926e25144928a991269050610e80590d3e087c5c88cd7085631bc0448459160e21f40ab908d1c8a0e547a087070fb23ddc0a0857482af087c2158b071722022466b845910f2016434f887d03e213246378595082a08742a38441094e2f0c38381570be22b1c0a08549147a402454f41578d3e2f0c4cd8a2102ae22041ca81410fb215d2253c21f0856335c5c881f1082a00642c4824304fe26542dd85d709fa2b1c3188555153e1f542538be0953f28f44848a0d1e1228d222ec3ff08b9288634f801909da13d48469003196126de6fe8140936b284c1768a5692a328647548a568c7b32a4655863d194d1fde48a890505c6240a3d4c065126d18a66578cbd07363322192c17f1cf103f664083251679016607e821d00b21f4c6c7844903e1016602c80fd12a2162422587a880b303f42258058898726dc15c90d081fb0874314899d01fa254410e8fcf14fe335c5c88c6f08da02246f386990986219477e89b51f163222314c1f1043a03f410f837d0fee18a42158b9104fe09dc7d6844509ca0cfc6c947f780321a643fb4185999a1d340c248919dfa3ddc0c247118fa62d7c4ce46298fa6363c22245ef84a2099c5c140fd912208740f884451b1e1f4c1b885470a8a165c2ca853712a2087c00c880d0c522bec2f784fd01fa1f5c3fc86570bc2333423685bb1442243c52a8711142528867c58a2081fb17bc6c78d4d153e08ec1228c8901fa0a344ee4a9f9a9a17bc5674891843a07c42228d8f0fa62a7c10e85970b2a00645838bc31122130a54fc1f1088a363c2a385970b2a087c00c8b0b204609fc58382770be620843fc8a9e944324dc5108a16936b275c4fd82e7143118a600c86290ce23bf2261ccd718de130c25248f1837e06d447847c58f8a181a3eac7d51939254620a81f183e201644da41f192a208646b5805903e232845a18ca318fe321c01a8cf71c462f920f8c951043207c449e8418963308646b5495180b216241c18951136b0e0c10e82190fa62f2c155841920a925463d490851b3524f602c83828f5332845a18ca31856) (ReplayFast.packedGroup 6 0x337a1dac9e5057229a200dc577003609da0fbc9fb1d52280200dc557093615dc03a90fd1c7e109413f85d30c9e19341da844507ae07dc583801b012a025c0bb817d11260164110401b8032006c46e8561152e36d20fbc1f711c2007c75e824087af11141838608876b155c2bb83d704fe16ec03a8cfd09363d1c12190fd1c7e058c28c87d319ea35e455c849d065638fc24d8f470fa635e41da449da0be35fc3788727093618c40b18cb3174633b417c80d3093a35cc1dc8771149d14664128519172631c463f8c9b20be37040698d7487af155c24d8f470aee01d41218e3f02c60f5c5ff8b7317be2f8c5f3857901a600e41ac836708962f92337c01910190f5e2ab849b0aee43f471f87d31eaa33d47a3827f07ae193c3268bfb088a18266dd8d8f0bee35ac00d86808af32dcc5ef83e117c5155e8408075108a024404b8ebb21fa15e400f87f30aad15e62bb86590ba6233404a908121fa09dc04b8019012200b440182211d7a07ac1204577a1fa05fc75d88ef10ca155e3e98cd688c3267c5e5432f817e4414230419383260c5203ac55700ea025404b832f012205fc84085770a2638542468ebb171a09d487e87fb0af2364c3044579803202bc4014577820e2e322abc55700ea02541978ae30a2600642468847205a152c0c285250a4e15dc4658d928aef38fc71a8d4f207d155e03a8095012e0cbc5718513012200642468551205a152c70a818506ee43cc2bb81810336070c40144038cd64432197cda300ea12346d280750af2211c1ac865902ee05f404a8ae3105205fc6d18a9d0122025c00c8e3f065e1a7410a86530ce2100c1d6867506e2155a201c17d02ee024404b809508060dec29384b30fc60d5a201c09506e211144068413167e100a197c84715c6088419788a9042618243378bf1115636ec1bd466f86e2149c7138dc88c131f4c1648b908af301d42a8432f8416233a136c64f0c9a21f42a541858c9e193443f8aba80eb006403a87f90d3215142a3826d09ea06146d4832e84db006427e8e5904d906a610c8e66830b38fc34c821d1b5201d400c87f9199a061410c81a91dae399c2bc854706b201647e288c710fe0b247ef858f0aaf0f1c1dacab90c1506a610f83751b4206840cd81a910510e463488608830b1a6400c80750ff205fc32b407580ea19bc34c85890c620ed45cf8ce90722061466e855717ee00dc32543b59c7e01d410c86991b520e4408f8853065632321c8c0750d32144c1c88b070c9a21f42a740758d322c1c03a8ccd10fa391203ac66f0cfe2c1c0be81770122025c2bc821d003238fc22c807503560ed44068c1880eb087c03a8579003202d4057841100b20eb460c844b1c4e0b2233fc5790d3236a400c86590cae144c3de86550a4e23341da466f843e20240bf866f012e05e40b980750cfd20260bf86588cff144c2a78e1d106e09d402c439180321a6432b86590a261fe470e8391043a016485190f30e9515de0d0814f10110e4610f86991b5209b400c8e5900f2063c3fc85450a8e0e444ac426d84da0874165426d84da19fc2bd90810aee087c0be8177184220a402c426d843a38fc4228b7516f215141364b79843e387403c805896eb151c4ce802520c109b634c801904da2a965838bc2908b1a642cc464b8a16192a1ebc3d707da2de21ebcbf907ae2dd2191c32310890c7e030831e87672a941d9471788721c5a640c1471c752e1e10f80788f03183c31546a3870e39222fcc7930322391a181c6a3060621fc3e890bb0b3217cc2ed85450c9a1a0486085f88ee306e421485e70572372a1d9c441067e36545c383b286230ae418840c1836e019421e8691057241f4060418d8bce18541dc8f0b0ee21dcc3c0879f031a37aa637c0a3036e39d44b74aa5867e19b433c8441154921ee43d86931ff921ee529868d14a910ee21d81bb10f604ea636cf331af20b1a2e4c50f0b9131ae6748cdd073a3392631c39f1a2d316e6e38d3498b3038476e4c4f80663d4a12bc2571e792d661b4835b16b11a3e5118939144e27b40b5c68f02d527ae0d8816882af055c4f54c49914a14c25b6c44b16d930b62b88f74985736fc1534c299a5a0e6c689482f905e308e1a9844106ad14ae2958db8983f111482c844a981714740f44b8d908e3b5228ccb8d0a313026312876b8d36194a33bc80106a9171e3b5867705d6171a603c0190a2a09b25facc8517ed2f565fa8988950b14fc306471f8e3e36024d2c1d700b600b241bc4e3106d0a661068298934316c420948b38b5a268233bca85134919be33786768c5f22cc317426181de184412f826088bf116c611439781ca023422f8396923b313c6678c6b1a9630746a183cf8ab20f3a307c53f0c1d16be51285651451093e2d78bd5049e2faa230c19308c206dc48e4c0594a6159452b4bed9222159448a4ab797da3ffc4a045d19cd617424a9c52f06ad11860c9846112a52ab60db870692cf117c1c846c78e8e1b1a46dcab712ce0fec5564461837e236a11cc23908c12ece3e882ca9253021405b441b995a24a214fc41b053d2de61e98b7881d30544074460b9766182c67183e11a5526d64da89e090a34004192481f811634a2388c711103d068e0d188508a870adc2a147fd96c61ff2496c2b91a45157e181855e919f075c49647bb83ae233a260c2b109811d2e28987ba863f))))) (q (q (q (ReplayFast.packedGroup 6 0x148419b40d590fa153a055cf4301562b52053c5a301aa029a1e7c3ff0c9e255a1c5c35d172e38ba1b1c4af095604d41b18749015712c425786e080db2c94440806d01562c5458483f50e2a2b6a055c3df161101b65848881164a2c8c57283cf162a0e6c58884551e8213d47058adb11361e2c1ac86f30e8201b41c5839b16223d0427a8b2c80db0e6c5888f4109da11546da867d01560f240368b171192386c5d18acc879f00ec84f83cf04ca2c0a1c5c16302fe2b6c581863b07162bdc7e1839b16212e8e1cd8b11173b031c3fe488196462c6c1cf8b08867b12c4257833c88af22044ca8e0b07fe115c3404b979b123d0a287c28315990efe28783be96b30d747a14283896212bc023835f066d08a6141824704512d5e6e78dd30d3e0882552caa50bb12d462a48d3e969706f47f1436196ae0d841b38b5886c32d2c1b1836116a12d2e5a58cd8878b1aec36c89ea82b300b41e28158972707ac62b4b7b8d0e39ba5bcc441038d2a965c686991549277e4f2893113ae1dc44ef44cf8a52256c7ef8199088e133a5baca171d522952583c1a108be3eac27a8d288da3067c449413d81e204f40d786d0900b2c1c4024409960e1022557cb07155d18265838608809b2c1c0264185960e0612124cb07049109b6583826c8cef2c1c33b4b73960e3162532cb0714c90a665838298967f2c1c6104863960e218a546cb07151926565838994935f2c1c4d74a67960e299a088cb0702211176583845c82832c1c0a04b33960e3532464cb07119107c658381f095f72c1c5994a8f960e2a3a474cb0711d1247e583891e92af2c1c4ab4ae3960e335255dcb07177d17ce58385f291cf2c1c47348df960e237a46ccb0711b1238658388e091cb2c1c47248a5960e22923ddcb070f75119e583846689672c1c2594893960e224a400cb071001223e583888e911b2c1c446488b960e222a443cb07110d2216583888491072c1c4414881960e220243fcb0710fd042e583810a90fb2c1c43e4879960e21e243acb0710e9038658380e090df2c1c437486d960e21b23ebcb070fad036658380d88d032c1c34041ab960e06aa54acb0702e62ebc0bc84b2952306dc7484a73837a028c73a862a94d33afc74589c0826f04dc4564a499a4e28224d8c18f20d525d60d78fe892cf2fbc2da8cb689d7174c2ea84fc89af2c1c1fe84ea87d70fac1f68bba83bb1c8c39386fb0de207740ed84d7000607f24b2c263006e3d7a40ec35910390e76121862917ea098c4b28ce919ba2e7c1ce904119c925961cc9041175a0e6c5dc439998c6346c1cc8d3a8f5f3dac3d7495d86be257247dc1b71c7a3bd247aca950aca2a422b9c47f0ae519d628e86748df324ec49280f9126114be37c8cbe883714bc47d841a91bb16ac79b44119e961042468c5291361233e1fe8ad291971a545e848c7809e22ae0638e10875f02bc1d7480580e20c5c449436d86da201244ec2ff0bd23e0a429c21f12850f261fe83c9004642b2422cba519711fae1ac84a68b3f1bec382859f1d6d1da60c4878f0db23b4a33dc84516ee00c459a45ef8ae208222cec7bd0cad0f3e2858f310ed10e4e28583ce8117022c05783928a9334641cd8ce684cf034c13387eb15f10efe37887ad0de600dc134859d077e15e223dc0190bdd044e5838112860b11ec64042db860a0b6a1e0c67b1891068e0d081a2874b1a6c1d2402b890a00aa11cc6790471014e02983c087af0aa41eb408d811a259a0eac01903ca075434c8c5e860f0a7c2a44297860e0a5a426cd9d11a1207e20a8d4e88bb117447447a598862bea328c1a11b8517e63c686ff0f320c043718209022e3b021d2c6230ca100ae0dd842f00550e1e0518147070e27ac36b87550efe0e9433187a4872b17e4746438f872a207c1c7452f835e06c40d988f484b7096c50c89e705d6262a206c40f081a14bc1a94845806600dc597432f837e3a1c19747a78a062fda0a4c60502721e9a039c0470066313c0ef883b02920d940db86eb0d1a2b2c848404d80e62c34025804d119120a60f281d516c6014c02b88c88ff738fc2ec457f97c2331224ec57f09391fce67c89888fdf031c0bc81730fc72c1c41446f7960e1fba31ec63d18ee31cc31c8c748cff1a1c34a82f48ceb1bdc7b24609973a01cc2259023009a012c0e2889c87c733c468083e3174d102620486808947128c2208d1e8bdf056c6fc45cd8b9a40444ba45cd81e23e8a11cc66b052a08e22bcc59d0b9915de7fc82c8808702e43f680431075000632f81331b1a00022abc0c706ea3a9a1b2c5051f1a0d9442645198a0a21347b04115818e0452089c1130096004c0d1817910d9096e12d82f105de275a12dc97505da25e2124c513030a42e20baced91b49006e0ba83d70036335c24d8ed91b4a2e420bac3d7003638fc32c8da3080605d420a8ab9131a146400c8097012205fc5248d97049105d632c83d7003643f471f817518fe32940bf8b7b172627941fa8a7282eb096c71f80750806111422583d7003643f431881750aad092612485ef18a22e5a2abc37d0cde104c6cb824513ca29cc79a8d0e82eb0d641b983fd02e9096e71f844b06b211146d183d7003643f43188d810e3e3d1c1b98175991e31ec5a08c990b3a00d41ef817504b629ca28cc415218a2ae224ec6210ac10f5e00d90fd13390ed649d83b512ca) (q (ReplayFast.packedGroup 6 0x912017c02f10c5141e55885511a6513f6348868b1579136601b8ad700d5135606387e2896329dc535894d125a29ea257cb65179e34e2072c0e5204112b62158c1716ee30545f5855d181912ae13f827d15c60a4c120446988ce2c2a22ed0d914ae123c51c443fa05a200a1f9ccc90c7233121edc9470aca250a065c70301950f4e12185d91caa01ec5dd43d184860f6a07cc3d301f224aa02dc53300b61eea1bacd3b0c7634f20d2c94705722862088c2a902220694152c11500b106962cb82a907e63e9c6e981110fa6363c1408243034a22e41ba8ab91876338c6828c0f00923d647a641a585520164088c59705523e9c10c8b191cd60694152859705520fcc7d381a51ba608643e982ab0a5236dc09280530b2a0f5c2a3843f022226542f98cf515720f4221fc2a904fe0f5c2f941a58b2e0aa41f98fa70fa614a410c8db7024a007c58c80530b2a0f5c21f8547034a17cc154827e834b006408881a51dca2a8a21fc5291c8a23bc13f43f3843a26721f2c11b1fed0f66326864f0d01052e0a5818681f303cc07c894887a703cc07b8990879f007439e43bd93b228a41768a088777173437c43538d222d2a093c88704f900261a99047024e00221d5c16103550e2e1cf8c10834b1174474888d08d20ffc0d24367853a1a021b1c39918d50d7e0a8888e86a30d4410e89e286a338fc4f3821b11fe24c40db82151d4626ea0e3c415038d0b7e1a882df12f20b944fd42df85d60b7a1aec21b04e20b2a19bc401151d079e0f38db6816f02dc00d414f882a1f5205bc3370a26175475e82cb0b5a08ec11f814f003e008c00b8d91096a3e1471f81c30d3a36bc0c0891f052a20143268681041e02dc1d58fb7103e36ec305435b882a306c012433d9aba3c3a19dcb831fce098c84143378b5a176c138801a839307fc0e487f0866b034c6b94001800217e2198c00111390636000818c85070004556425380021c1a123c0010aa5078600087508347000476840cd800203320cac0010f3d061e000819482930004357413980021b8a089c0010ccd032e00087e0815700043ce40a78ba617543fa40858bb201b671f844a806b15ec2f8852d00b100264648b62800b144c43f84fc8003002458b8001006a0dc40c3806c80030014587808502722b9458f8afd16120dac00080a7162a0f6405540a780122c5c584806d11ba233c56d80cb07e60782000cb1f010a002458b8b0906d62b94282813915fa01b40538b1507fa237446783cb15b6032c3178133000235cc05c81631615029e0898adb06ba091c7a68f4f014d04e6584808500122c5c5728b1f06d604e456d8113162a0ff41e58af704a607cc1f98b1b07922c441cd8b228273021458f836b15ca002458b806d11ba02ac7ce8b1507b22c6a042c0851599044e1f08df10e6d00265728085159a002458483ed06d204d408940859ba200d2004c009161100d60028b0e8013002456d8041010a00d40bc905a810b006406e8041000a02140168055161d00d6020803502e6416a01ac06d0b56380400c8041035640043c1400995b60a0c1b48ae50292349439c876100da002428980350272010400284ad095e006458a8b0f15fa0eec053852704ea166c57b81a309fa18b47c24149806a0a0c09c806d07a60cf2004c035050604e41b48ae5001201b425684af16562c041e982751a4a1ce43b0814907790a0e0048b1f159a0cc40028b0f06ea0a0a198c0c715990a0e56680051dde014458740358082001401a835906d22c3c566805115d100d6572803b006a2c52089c4af09561cec6924035895e12ac1e9843f095a12bc3bc877d0ec21cfc1dd84d906610026572800904863d1458a40098012044c4554009959a0d9c28184af095600d400483310e721cfc3b0877d087e04e4055806d095a12bc5738adf077a09d40a4c0cb1f2d02ae28180350662141c3a1400987a62c52002c4af06660014004828316120cd41b080ab0d4a1ce40a48b2715a22cac19d873682930a0c19a800906660d8405586a50e722c240368b17163e2b3419b8503006a1cdc0a48adb07ca2bf406e898f16350cde19a8b0905060fb41b1838b15a90cd61418b1f16120cdc1ad8335000a01b42818b590d4a1e8c58a8adb06be2bf47b188c715dd0d7e13a8f34867b0f9457f8f9d16510cde0048b16866b002458b8b0905060fb41c58aeb16120fb41c5835b0506349439c86a5067a3e7c57842839646001458a828300da16ac584839b1622031c3fe8075217201b2141c009000a01b45848b17162a2b34284839b0b560a0c58886a50e7239841cf8adb1ea22c6a086c0dd0cb639e2004c00516122c5400484e516460e6c588839f1e822c6a004c06d000a2c542d58b091e7e2c8c1cd8b11073e022458d8455079e2b1a002cb09096212b4257810d07a60d6c19a83bd077600140044335896212bc3b186ad0e8e1cfc19a833709aa3e82086cb17021a0f641f0835f014e1d8c3a3850e86bf2b6c1aec06d15ee2c6c139c2732081043608687390d4a1d8484985a2821b01b425684af0a42424c05383bd0776001406584d90b360cc41ae835f021a2afc5628ad504e63b52086cadb007a1fbc08645218ec61d1c29085a3962e143e5ac833d00da143c58f83771f92031c3048ad88a431d8c3a38283162e2b341c587630e8e0cf40368aef1f922c7a004c00909b2) (ReplayFast.packedGroup 6 0x436045844b01223e6404a810d011605fc116c7d114fd022e0208f9b011601047cd82cb020e196c3b3408b812a081c404817302f221bc10a821d003220340d5809102fe01040458b45058e090c08380af11321b341cc822c811711040bc8173003220340d5817f008203741fe837d091a022c1cc845d19c90dbe30280bc86cf1a746d441a38782068a189c41d07c90c360cc86d085131a5427e423780260f3a108c0c7031d081e13a807b0bb238fc2228e2d0596086c05b82c702520a9c34e8da91e5e3c3410a8d6a8403100c54e865908ae111420983710ca61454408418d88f206320f2c30b1099068e1088afa830b11fc1c341438a26061205ec0bd028629744a2821d14b2086c10a891313a206dc75141438052295471f8989147a080405e802914aa38fc4c4821b122606c410a89d1014202fc35d86d9147a124436f89eb028e293a05ec143142e079405e82368287079405e8a170b46296452e856521a60bb44f2855305921f4c64b40bd817a285c0f28a590d2a00a452a869b1c7e26240a182e1140a068c8548b790be2251451e8415148e03cc08d852e834700a452a8e3f1312285c0a182e1140a189417589e50d36079452c886112261b7c6048a4f03461b5c36d86d90eaa1afc39686a3114e18ac51889d1014e2a5c16c83670fa5068e0148a551c7e26240a18a170dbe293c0a38a3d05c2281475c846d0345050e50b802914aa38fc4c481b303ca296434a83130e661b740a189131b56124451e41438052295471f8989128a28f433480f309220f0c52740bd942e079452c8695005229541448e3f131206cc05e83130e661b740a18a3d08da125c52782010785050e05e802914aa0a2471f8989144e28f4248832b196902f60148a55051238fc4c48a1705c2281475c82890052295471f898908da125c51e8a4f028e050c4a280bd1c1a3b4a0a1ca3d005229541448e3f1312285c1708a0505d627940d98a2703ca296434a82170be225144e888cb01e610cc2b8872b028614bc37f8191040d0a2651381e514b2285c0148a5514ba168c4a28a3d0866166404a8912846f25140dc8a5d14b208dc2b28204846f29742478a3c840b35442c340bd922625c405e41e583ca26240148a551c7e285c10c89d1040a434c52e82ed13ca08dc34f81530c5a071443087d9147a293c14490030a1e291c1e386f5077228c44488ff48513087c4a28a3d144e01e44b8832b1699081610f8913037a00a452a8e3f14ba1a2c73d41e583ca297424a821f142e0bbc34589131fd61ccc36e8a3d02de2512100c0f31289079650b81e51462087c489802914aa08644e888a70d721d5461a86df149d079610f89130052295434f86f5043214dc4e888a70d7a1aec3a786d903ca2cc42658169128a0ccc20a8a2712e20dba0f2c02914aa11b424b8a3d149e051c0d1ced3128905a65988371211d00a60d1802902d20794489821f0436168a0f2c9d1005229740b4830d1311068e0148169042a08642d1402982d2262425d81a30052285c7bb8bd50fca3a3c17585b913c900a601489130bc629640b48989042a20644e840298436285c4a28169131200a44f28889147900a64a2821b142e178c52c8169131206d425d81a30be2213439987950e2e289c39586ff0e5e1dcc10b89d10ae2050c0148b7d0591050e10b89d10e5e1c4c39985f10436285c17d89451bf2387c5be8143044627dc1448119040100a601482051d5e07945188fa9215e3dcc4fb8333148e2ae473e45f1843616e44ce41a382d2262451e8487140a178c52c85f1122637b43cc87350346285c1708e4c834705a44c481b5147a121c50285e314b217c44898ded0f261ed435f878d0dfe1e6425d814510f62514412821513a2028447b85ef1e56202c54881a309fe19d22f8ca3d140a05a44c4821b128a2e8450b45e3843e05a44c484bb128a087450b8a3d104a2e844448a0513ca07042dccb7d0fa5070634b8e170f321cd425d8192831304a45c9416982d229742f18a590312086c10a8913102e27420c4c16914ba285c0c489e505da3a3c2428a3c831307044898a1702d2297451e8485112e1f940c490d28383285c0e085e314b205a452e82170b71178e0b48a5d043a285c416881521a60bb44f281898aa61f4a0b4c4bb104a12ec1eb801b16ea05a410d869d042a29644898da913a21ac452741698552087450b828d147904ee3c8878f0da61b6409d818902d1173624386e90ed212fa2d1ca5914ba285c4c482ef0366168a2dcc6b713a1168e24a85651aa239ca2ccc695017201e40328ec313ee16646ad85531c7e434c5a3459980ca203c0c888fa8b07250c4888065144915ee3db82ef1d9a1bf22aec86d1f29154e0a9822f05ad151e2b28b7a8a5b031c4d8452184ba09645cc40499866012466943c5817e05141e2450f8a8a2ff2002c595000911267338c9f0b310ebe20f844919210eb62ea859c84f713bc2738db712b5083634290050c890806100818683af0eb41d780db0b7106a628d8d58826f22b409b8da681f303e42c1410b8bc6184c2de868501563c5a06bc05721120a6c09081290352042c06b820d1ada211c4db827b13b906a602b81a88217144c02b883e81af14a402b8e67043236b402b852903ae06640d38d6d01ae07d414d804112ee09e4085420d8486015c733820d154a14a40fa829b1ada))) (q (ReplayFast.packedGroup 6 0x250c0db8a3b017a10d40668a0305fa03d400089f502320ac42f490290f9a08542088186800303d408e82fd128628ec0138987017a10d40eb8911036e13e416090c10cd6085452989cf005602843c8878d0f2600043e481490d7e1994814812f017503d608e89431476009c4c380bd086a1a140eb891103160534526831f01e227d486084bd14a503c608e81d71222250c0db8a3b15920ac45ad80eb2196294a066c9431476009c4c380bd086a04742df86850616090c0eb8911036e217c42d82cd042a01dc17989cf13ea1c9418080a11592046415885e916b6033409f80eb01ea40a4529806121961f34355814b1499009e08e8943147605bc1778a15004e294c01587930d7e03c20b7c11d1476124c4a18185004e294c015878f0db205ba0c2c9431476047450a8185140615ec0a38f771499061608e89431476107450a413b8882160a08ec13b142a250c51d8a5b023a261c07981d7122202f42ad8691086a070452982ab05921c34496828d0b06291460d86df145e061452642ab928628ec09d855b017a10d4648828d9286075c51d813b142a296c08e89870ab602f421a81c114a61a44079870d125a160c09ec441148904ee4a18a3b14b604744c380f303ae24440db802714a6258c243813d032e0a3405e887b0fd204ec3c886d3077227d47f88a0305fa051410a89cf014235dc08d8a450bee0aac4cc8d81000235ac2b4855f1b750a3652d811d00f6250c51d898701e602f4838813b171d04f652d869d1b5e02f409dc2a914b604744c38a3b004e294c2438963128603cc0eb8911036e04ec3f4411d83ae24444a181b7147638fc1eb8a5312c6047434e8da9149a11bc25f87910f261b4c35f813d13c61ddc0c89104827b075c4888943036e38fc4b18a3b14a604740e1869d1b52293423784bf0f220c6c16080bd10f60e3a08ece3f14a60f5c51d828d142903c60eb8911042a441c4e7402783ae244410a89cf01420c046f082a9017a03c44f190c113ea250c08c8a3b086a40bc0138a5b0dbe2932078c243017a075c4888215139e02841808de10552058c4a1811d01e20c7c51d84350dbe29340c28147004e28bc09e811b0b060ecc52240f193c603c40b183d283af075c10d8a14871f13044fa41d79476214c2038a53017a075c71f8a5b071e1b944f1438f871e27d40eb84230aa6280a211c40714a602f40eb8e3f14b616fc429830b0ab606e430b82e3063e33ba1c7c40714a602f40eb8e3f14b616fc42984350616156c0dc850c83af214c2038a53017a10d4348830b0ab6261c0eb80f30d360c7c36a885d13c6280c3128b7d13ea0e3c4184407880e0c2c2ad44078846121c20344238c02214a20ec1450af5104605089ce880f02544c343fb8372213c6c143f98fd63eda1f9c3591f6e13dc03c43f18a2609b46a343e5959e08ea1e1c69d05962674648869b131904fe158813e87730ac44ba438f8b76194a1c0c1b10a8d0c7e2368327063e0d7c87e83b90d3a19541cc895486bf0c9c18f8e3f08da0d7c5068a3908e228dc311809512120f5c1c08721184e258a1c0ce3f07ae209438e435f864e0c7c71f90d708da120c23b8a4b012a0d7c1c0807100350e0671f8941096a0edc71a86231426006c6d18c27059616ec13a8221017a0b2469090f3119a025c5218089172605621afce3f1446243c509838112810c7e193835f08ba0f0c1f2831f091e251c48a838f145201e4195806516990e3e7e08a5b143202f418381a507660e3a18fc3e507860c9c22e835f08da28fc49d8a0d121206e405e8cf501823f0451d856514e60ea42b5856d1f7e28740dc8d830e5e1dcc3698849082a110451a83110ee239941fd85010b7a0c7a1f2cbe908b90f3e1dc8de087870f0c51f847714a10f0e247847d146d0ade15b80bc878303044a043b98386055400a8180871f29cc519435f812a0c9e193884312fe125451f432795520c9c248835f14710e1e2f8893486bf0d7c1934381818202f21afc47f09221b7c51b4327955226144bf84770dbe260a182ca0d126e284450783050cc20c4a14bc01906bd09463e982c91921075e10f8853142a261c81c8a5a81bb12342fa408b87e6332a00ac041011641dc00c817f02e605e400a8f3304ea03740448883167a101c26a837b004a415c1f88a1c81bb010400a8f3301ba022c83b801902e605e454a86f706f6009482b81d705821a3a0ebc17902e6010400a8f3300322ebc4528f9b059229846418fdf1c01005600a817902e613541c3808b20ee00640bf804101d60aa40eb802504a22a5445d9057143e288c49c887b08450946044903e83af00540bc817309aa022c00c832706f500560bc804111160944062808b20ee0b1c0a781790082222c00a8f9b003205fc0b983b91d76275410580531ad60a5c27184ed09de20dc1c781d684a3022c83b82c7029e05e40b984d50082222c00a83871f3600640bf84b51de217644ea8251041610446b583810a0d0ee62ec82510e2234c21c3c08b00820e1c636808b070e0fe400c81791dd604a44418a94870f022c83b8ab902fe316a193d0011529043677284448117022c0bf8445176640040208f9b02f205fc045844509a219ac3e8801902e62ebc4528b42811700640bf817302f2024440681ab01163e640868387064e2a54209866b09a10c9e1638327219a3c321c3c08b0895) (q (ReplayFast.packedGroup 6 0x33415485130a6e0874621802900f2175a014c5bb08da2a84014860d1c3223c206bc18704e2033400c81270552144c2dd85371c2a211c09187df05923f7c06e819f0242035c6fe826d021e05a2091c5130a9629040c385130a96149c292902d108e09c409380cd004e09b42af8123078e0fa460e8d4b0a162472066c0cd004e075c2ec8b2104f5075e06680271b9e033428981d70bb608b410641d7819a16ac2e981d7004e373a066c2490a263f1401382cb0592174c14682931dd63f7c2fb881101990a4e55c86df078d0a3616480271af20a7a145c50b16a909ee6e7820d8032144c55c85b1049213ac2e9820c8493006406b422d843a1232106c5270a46157c40f41d7829e0b1a0a1c5130a9e148c84681431481071e2898e1d004e20e40e385510d3e3ebc3a541c79072071c289854f0a4e009c16488e3211a364c4b441c78aa2144c2a7852709de387400c821d1a52069c3a541878a262e3441b85db1db213ec0024127803201d406b410d98c2311c6958d3519860e4c60740d78a26290459080050a9502ee32785d8806b028c1974027804e15440138e45106e148c279908d09de0924294803504e208b4013844a806b009c72285290549009e01a83f10a8a061c013837701ae043410c8b63043a36dc02c80bb0b1d043601a83f10a8a006424d812681af00d401380d7093d00d601a810d1a8d06160888cd6821b151401a8019024d00d600c80350ff2309a01ac513006a1a746d6902d0a4a0d8c2af808912ad00d60c38371091a08843e08184804f061c00c8513038e009c01a869b09a2066c0868e15087d04363fc8656806b009c0e38441030e006428980351a8e175c7d68b210592043474c85a90b4e2d8c0cc828b04f5009e01381c7030e00641bb851307e2151409384c71c7e19348508b630432112402c82c9059608cc4ac4027838e11040c3801906ee0dc420a85130b7614dc01384c709920fc4583854504322cfc02c82a90b2a21fc5998417092e106c0b4c0bd0c1a25843e689790eea1ca418240278882061c00c83710a2602240b48e3f0d362c2c2688ad3032e066c44c8da1004d05a66a38b2102d2364a0eac29d04ed071e22087d107e2165418141c18cfa36d20ddcbdd16d104ce5a68133173d061e10f83710a2640b424683f1215e06166c98362806b0ddc2898d470bae3eb434f803510fd049e590800481af01d425040799d761f5a029c5710d1a164a011c053030a139c03c807501ae008c11f40d780f2139c54e8403024e01d4468821701ae2d8c844418589ce01e454e84030596049e2948075042a157c7338dfb151a007c02b83171dd1014e029827d00ea008c81140d78546267406b405380f23c14273807500460f9411f8fbb05361964093852900a6085c4d78e66824f01d48504023802e008c00f8e67042e026203cc4e7023e154403c83711bf2067c2018c091fc2225203cc11f0a523d9c3128e370aa22ef403a85d1042e41ac5b18e791af63da47dd88bf078500be1ac821f005e14a47228075043237ec03c90a11f7501e61ac802f0a5239142ca821d0d3208646fd8e67024a007c08f88850596100c151402f827a0d640c285950032423410e802f000a050c289908d00321a6416582c904e2133c225402f827a165410f8359211a087403a818516261a64318811f0e9a196458590a11b4a049c1ac821f00f216244d183cd099229fc149802f17ea061c0788db2830f0cac1f187650c95049e09382c2830b0d645c38058827b16540c3818506b20f9c201869900b22c4c846821f10ee1a043118075043a0b24165813d03362d8c6d290b30d8904f62938059037606840d388e7054e103c713813d091106ee532827d095608c444183aa830f06141ac908d0032001429383e6830b0d645c3416f933a0eba0adcda50c51052e24585de82931a6c0e34141837610e4618413f8cba198c2c9413d84de050209dc3eb21bd04be0ad82dc823b092c1dd8bba822f34e42578add1a0d00162cb800481eb2874078c90900ca24ea066c51303aa385205dc3f10a263f1402c402b807a00ac2ab852d03861354451817706c500ae01584e5007a031c11085570f8214b46c9871b1f3e01c44588b910cf221943e9402b818e088438d902d1161009e423848d11d500060eb8001128628ec4f180f7023a171431885d917763e3c48881b7017a1a148128a45086a00ac0138cd102762d22015c027023a28ec00089e30b8a250c07b863105e20bb44c38a151bc2176400a8bba804f047451d800113c617144a180f70c62075c48881b714a6258c01584850d121e443cc86d30eda1f2439a83f71e020edc50a80271406085405d82f1130e070c0a980bd20e217647ea902511aa10ec5dd85e1148a160c08b8ac120de223a05dc943023a00044f18a3b090a150c05e40278b8a185c1738dde800304744a18a3b004e261c05d800113ea02f42df84350bd203c41588a4d063e185410640018176047451d80cd14a6258c2428001142a156c25c400180ee000450140cd817643040668a03063e156c08e90c1142a075c4888943036e28ec3e5872d0f7e1a9c05e40cd804e154c4c340bb804e261c08e80bb142a0b8c5018553004e261c05d80bd12be27d408e8a150d16075c4888943036e28ec2df843516b603c4128813f14a629342c187ff027902ee08e81d71222) (ReplayFast.packedGroup 6 0x13e63d8bf704b200cc28581df0de21c9c37587090082073c3cd808119ce0374675804f00e50206605851b1866269466940738c760bdc0b18d5280cf036c63d8bf704b200cc28581df0de21c9c1408bdb19d6013c31d823d05ea166c1578a9e801709640fe807f0016001c0fc8eb7044e08a414285a101960822027cc7b17ee0964019850b03be1bc439387ad19d618ec17b816301bd01265fb8033002e15642858caf0092090c13782751afe3174675859f0dd5012600b8caf002a01045fb8033001e1564285804919d603746738f8d0dd61bec38481f903fe01cc6198f6505022f6c62e8de31ac23382024c017195e00540208bf7006615643c382650dd6167c6b28c5c805b2fdc0198017001e156428581df0c961bac37d81fd00fa00b410f8000805b0c94657863f19c9005e007855917ee142c5cf8037002e2d340168c7b04ba04cc6bf86eb0de61bc437786fb0d961ad438c87ab03fa07e46e28007001602940408ac300ce1b2407d81b104a602fc35c86bb0d821bfc3a987b90092159c24783a080933fb42f78287057d00b65cf802d19ce005c5a68bf71f1a1bcc35a800f0ab21bac37d81fd000e0db46e28cdd03f207fc040800d0dde1eac37887ad0e0a0aa42858b05195e098c02480bd009e0fcc29d8c2d1ad63d5c2b38c330406042a027c4d9107604ac141404984ae2be462e8ce1063e16dc0738eb519c900b6154800f0ab22fdc285853701ba33ac134878b0dd61bc437786fb0e4e1eac0fc8caf0c760c3c4b282f50ae2059c196401797ee2e7c01b800f0ab2142c00b82a9195e098c6bf86eb0de61bc437786fb0d961c9c3d581fd03f2002c0ff802d0a6e0374735811519d60474619863b061e0404081820305ea06bc196402d801e2fdc01b850b195e098c6bf86eb0df600f42ac81f903fa00340038dc50e121a941548ce71f3e30cc101851d18163d5c01680511f2900b62f58ce717ee00dc5828cd3027a0fcc3cb8d570a321a3475887590eb61c4c08985a10bd9005e5fb8b9f006e003c2ac850b18f609746bf86eb0df607f46e28007001601f466e801701ba339c65780c7005a058c3fe402d97ee2e7c01b825d1afe1bc439386eb0e1235cc179812d055a302c6194017803200f45fb8b9f006e31ec12e8d7f0dd61c143848ceb01c6095c6708c5d01ce00b4028804f00920a0413f8d96801f2fdc28582cd030e003c00b808301c6338413f8d9081c72fdc6758b9f0f161bc43d68c7b04be05a206fccaf008233ac5fb80df20b633948588ce08107003c00b8083063e339406fc17f00823f62041cbf7001e33ac00b8c7b04be204c37787ab0dd6061c16685590a16073c5828f89106a166c65782d30c760c3c0b785c8802f061c7cc8b9f001e33ac0c382cd0106338479d80bd05022fdc0078ceb0f161bbc3d58559030e0b340418ce11b2232bc187868d05a61bac3828f3b028630cc2748b4d0e122c1400b8ef70a3e17940f0408397ee1e2c37887ad15f232ba00bcbf7001e33ac3c586eb0e0a1c240c382cd028630cc28e8f6506462d3467084e91b21003e0c382cd17ee142c06e8f850b5a339c5cf8037001e31ec1388f93047e08ec6198017003e0a040ef86eb0e123d947ca8b4c801f2fdc0c382cd1f0a2e7c01b80dd19ce16b412e865f0de61bc43658719195e003c0b182e1010633845708ce301fe0aec140824101be038c23440ff973e2fdc32f86ed0d521bac3848133025a031c0c78b0c81073e145cf80dd19ce2fdc32f86f10e3209741548f3b0502227c09682ba801f061c1668f85173e03746738bf70cbe1bcc365825d0552142c00780ff200e04b444f8ce0801f061c1668f85173e03746738bf70a16003c1ee81a919c9003e06e8ce717ee061c1668f85173e09742ac803701060a2c2c5858d0a1632bc169865f0de21c6437582a90b76088c5828ce11e76227c140812d1ae60afc00785fd0a7206542d28f56825b3e7c099408397ee142c0c38caf05a20b4c1668f85173e0374673865f0de21c6437587450df609742ac863f0c6e0b8c67281a919c23cec7e18f470502337422682bb057a020c0e98321026204b42fe85dc83532e7c5fb865f0dda1aa437986cb0dd61c2412e803715c20cd46718133018e3e7c026818f98660d641b9840b056201220c3cc5d059e32ba0b7ca7502dd01ce07582a919d603746738bf71ad6081c66988af00e505be2fd85ff0c0607820b4c3bf0f8615e46718133022a23b20aec9050f5228220a1c281052208ac62e413d99a6339c1f981a8827739247768dec824f251c17689308247175c327864d0ced00fe01f8a871f29047686f813b19d60fbc5cf410f80f60472086c4650a55037608680dd0055043606e80270a26212a06ec0dd004e001449e821f031e165c2ca887f0a2641ac03a85d681bb00642cb8005004e144c45c854f1c3a14942938143043a132c06e8d8f054205bc1d7822f1796044409e8a0716dd0376012825081af006469440cd925e23dc4794079863e2162014c3910e16360a002c029043e049c0e38027000a373c038908f06f6006406682cb04e22c2c164851309a6066458c8c2b1dba0432014c027000a373c00c8513108e0b2c164827101ba06640ae40058032144c002821f018e0d7470a854b0a4e086c16480dd18aa04843f64005838e035c2a28019000a13d40c38271024e)))) (q (q (ReplayFast.packedGroup 6 0x226c3c4402f843a003403a802f063e0374469811f017a28244bd8a9913f900e6006821f000600ec428803918c500ee10f831f10a234ea01cc0890082087c04c8015030900de50990e3142100360068c13198e00dc121825904c6093464a8bb718ca010400a8d64806f003469f800318961624609803b073e34e42ac828b0c623d342a480891bce1a7c10f821d198e18dc37586fb1f9e00dc7bb8efd094900de3fb87850bbe028404e81fa8017002c045400d8432000c29b800d006e00e429687ef00b22e042ac8073043e162401d8f5b00ce02cc32586ed091e1aa45da8d8504d605dc0be8517167e2dfa01bc00d006e14dc01c805900e6087c2c4807f00063d6c376839b073e1aa413585410a2e020c61b8463187901fe01c80730b1219ec59781df06ca1bb45d586a9163209ac5bf40378006016429b821f07362a041b58b8308c606ea006c53700b20204001839b001a0d64540899f0112379c34f844a801b016400185890a6e00e4040839f00e600dc0ef839b0dda1aa410f85b50a8200341f683e10a2e01fc041cd6b1b6e20a408b40818a6e01cc01c803703be1bb43548059043e1624001839b00ce16d42a0800d07da0f8428b8e6900ff01cc2c4826b104e30dc45a8c3b079230e2033c03d00cd01f60018d151136347201cc03900060d6429b8f6d21363f9a01cc039166a00f402c821f000614b41c5817d02ee224a01cc0030a6e01fc5bb805f0cf601642c4807d17ea0e2c0448de70d3e1a6405d849f0952090c226845502c600e4606407f80b2087c0018bf508c60e2a02ccc150006020c02c836f1a6901660418081055201fc02c805106e62bb2041c5050b12325c04780930106342c7cf836516d101fe7cf858900fe2da2049cc97182a01cc0478b190105023e1ac836b094e2da2041cc3f0b12314c13540819a16305429b83f300e616246298adc80ff2c641b28d0a80e714143d340698fe62492033c3591d4e0fca01cc3e101a6030c01c404f8d360eb432c404580060f84660404387ea0f7c5d84033908a2e62003c033012a024c003805f009e085c10d80c501922fac0338d6b0086000c7f380450b663b22033c04f043e15440198beb04360254049800700be013c308806719163b2423d8df9033e02a2033c033182a006410b808f012601a4033800280d3032423387a111c9019e1c58bf50ca2117a021c21f009e1542019c00700be013c10f80b9006615446638d710a0a32ec8558c2f21063e42019c019012a001c027821b018a0324019850500ce3b2464580430c4a0b6a033c36b000500ce10f80010436085c04a803312e625e4492857103720cb4029c2b9017900ce10f80010436085c0038033009e014c2b485710ad605ec4e0815f05c20bac4df81db12361bac18486fb03f2312a029c21f0002086c10b804f00a6270c49789c103720bbc170807300ce0cb2029c21f000231f410d80691426013c10d8a09126e01cc18f821f0002023c2a880bd16a234fc69c80530aca11643d98a190ed6000c3e485bb065633d45424073887a02f2034c21f000231f410d82ef05c206cc19680bd19e6019c0a481a480cf087c000821b017a06941888386800f000c0638db103762da40038b35043e031406480dd00022d1c5b98b3916ce2d841c98b3b04e62cbc13183e1001e07ca003c093012a023c59a804f16d22dac288803b168e001c13281e30de21eb42a68b6100ce0fd482d8b2e80cf1444132803b03c61bc43d6854d16c20e6c5ae81f3073e1f9c2e58b6509be3f2c145908d17ad013e02780950126031c1ac80c501922cd4034837d0006019c1c185b509ae2d8455783e1165d01a606e8067818e013c5a38b3516d6099400383590006226c2e78b2f01022d82027c08f0126000c10b80c50192006403480e10fda019c0278c1500e62fd40e08455071501ce00c83fd10ea0d0c1cb8bf4809f01a406280c900320384001804f06b2010a033c0190006013c063835901720dec1c185d1066621d41a18347072e2fd47c88a1b00cd01a6001804f042e031c034837b0706174419980dd00fe30546068c0f17d6305c133807316ed01fe1ac80b91f22019c61c8c2f188218ec5c240698032000c02780c9018a02540498359017201a48558371008a3e442da804318720f8406c8b7e808b02e46068bc9182601145ca83e1155e2dda034c069018e0df406e8003009e02e4041895d00fd020e1ac85b480d3031c1be80dd0006013c1ac80b91baa300c023806881030254049905a80ff340c1ef8d0c80fb2fac5bb8c15179a305c31d855907ea189a039c095012603140648aae80cf342c6b58c3e809f3734284850301ba34fa024c5bf1bdd00fe419846a805b03e45cc40178c860bb4082400f8a7e02f2006c4ff09b6192a005c8bd06e9001e5b48bd3168d000e6228ce917ee15640078017000e2d3465780c7001631ec12c800319d6037467386a103ba1bac37d81fd1b8a01f466e846319ca18fc17b816320d5000e2ac850b0c76003437d81fd000601f46bf86f10e4e0bdc0b18e78801b18ec39182f702c614b2005c007169a005c00a803e800f32bc5fb800f0066142c0248c7b03be1bac37d8dc5005a15640fc857103fa01fc03e800d000e1bc439387050e121a9400b8041160a096433f800b18ba036c033804f09ba07a461980cf0412269437f87af19a5) (q (ReplayFast.packedGroup 6 0x38fc84e80e11aa6125c34d8c09153a1dac44688850c4236940268447009e00b42e38215168a0b1a027c2d501e236ca026d09d01c2354c1ea803718d227944a580cb087a01945a74037805a26b453682e51511001671f909d01ce1a6c00f864d000a00dc33b83611c7e373c6b7802d032e37e42e340378c9e193471f80e70cee125c01383f301c2354c07c81751a2900d601a801f088a006601a801f000a002c71f869b01ce14b401b804d0a621a0400c82c1042a07ba00cc62100310136002801f006a38fc296803704e21b7c2ea800b009a03640978a97034e36d408f82c8809b001400f80351c7e14b401b869b0ba60b0418b844706fa2a3c32684d0806f38fc07380a715560df42234035806a38fc29680351c7e039c34d86df0ba6175400f80051ade0e0c265819b0832048c06b8db512d100d62e9801f000a2ae401a84e918b61934327804d06f201444008a8f014e0d5a01ac01f1572174c13a8005133e34d4001839f1a62182c5638968803f013c01c82710ba6175413a866f012e024401b84b5006a007c03e805506960d344648db501be219c840856080fb12d409684130c4219e475d8561119202bc6da4037809e024404b800b1c7e00e41388efb0ba6175413a85bb05520edc072807d119a42040c08183035a0364164812f03da07ac06f8867027a052424e8683070a36d41ad8001017a07dc1af80810cc200dc0f287e50e66292c394814d089d02066e58d631422284c3e6861d1e3901f60278097007219bc2e9817d093623241e6801f00fa0ffc1ec820f014e056203ec0390ba6013c138864d01ca193c0be81a31fbe001471f807d01d20e0c20283610d1d01f6027803904e2174c13a803d042219bc03e80e5026501f601e8035156a012c4648eba809f14b401c807d0d36039c1388275009e19340408fdf0592373c03e8441009e00e4138827501ce1a6c32680811fbe174c07086df079a175412180050b76002c00080bd011a1a3443380870afa0f6419b83f9127225ec4f6883114390206040829911c1033e200899e810f2ffc6da8009010d023634d86df17fe13b44008da5010f0fe433d8003010e02344dc404f807201f434d800b009e195c27687d1003309c400c80d8811b34541cd83e11a25021e6338d2d182a313418e8cc880fb021c01c807d01c209c42e985d500160aa406c81c9022217dc7ef8129019e0f6410581ed110604044338161093a0e34046814f03ee0c9c2bf41118592021e01c80e70baa001416082150d3a14b40f7808701d21b0c6ee86550226112c012903e81d309c413a8243000a16ec00582a907b215a40538ab30006000405e882512d23dd468a8c1f13720f846144087842a039c160852d062e1a7433886791d760444250856108b60e340aa840906fa0fe4347407d807209c470f403980fa18940058e1f016e16b4070823d1bf20684148803921023774097403980fa387c05b80e70c4a00e407085ad047a37e4043807b1eee04a411c80050c9e30044ab8d7908262e6c41783b3000603a41ce8b5117ea059e4508db281d3000c19580f91a2901f600580e901b203a403e80e11efa039c71682c71fbe2d1464f855f180103a603e80e11efa03a203ec0b700fa03a610a82c480fb002c16380b71fbe03645a28367106e300400f8db68033006403e404f8032013a01ac01901d1001e003803482bb001c0ae40cd800e0332078c00701e1057e00c84ea82b3001c14b4009800e00220aac007125102de00380b682a300644bb4149803205620a1c0070619029e00c80a681eb001c07a413d80321672099c007100904c60038850809b001c026412f800e200a096c019134104ae0038192823f00646154117800e2fb208ac007156d02be00c80ae822700644cd4111803216c2085c01903e104160038a92820700645304101800e237a07fc00708c503ee00c815081cf001c5b140e3800e3ffa070c0071615037e00c87bc81b700643d04099800e026206cc0070441033e00381ca8197001c48c40c9800e245a063c00711f9031600388fe8187001c48040bb800e23e205cc007120902ce00389028153001c48340a5800e242204dc00712410256003890e8127001c479408f800e2452045c0071219008e06e80228107159401f408183ce07bc3268fba80ff0ad405e407d85960b246f284ea80e707140aa849900e63bc40c040738302439c32d886480cf0e547e640598136064457a402d80f600b2021c2cb003500ee20089528073006401e812e805f107c305400d8086436a005c00d01ba00e42158219043a00bc02c827f001600ec2bb8a068077003406e8039001614b410f8b630006165c18f8d11144233143148b4711860d64044845906d219dc43c84011985002e00680dd0072373418f816300162fac6658b991a2228846628629118a0d64660908d1e81002e01d800d01ba00e4017821d043210ac02c827f001604742bb802f043a269a005c0970122003406e8039005e087410c842b00b209fc154821f003210544a880bd059229840e6800b0d0a076446487f70f0a026c197403b812e02440b1800d01ba00e4017821d043210ac02c827d04fe000c5ec8dcd0b2a087c00c8ee516ae12647a381cd059212b40ec8295134e299c195803a80b3087c4dd89d713ce23fc050868b1cee2d2c088825a8077000c01c8d1500fa) (ReplayFast.packedGroup 6 0x25e40a28dbc819702e40df8001063e375c3c787bf17822864003c001017206fc05e893707ae006c00380668193121c50640c582f605840ae88b916cd001e50680b905521a4c21784c50f221e4c3e486bf220e270405e8647141e02e40ae86930976001c8298a0a816306c40d7809281331a14052902f05d2030c03b80b2801304d4004408984f20914006408784ee18bc0064057856e0032028c8bf04fe0032025c1c502a60b5c16e82350ce6012c438821300ae0542025c0b102a1011e15a871c806f090c01c84451711004e1788dab0aca1f744d5400d806e0034009835113ad00de006802b800617640874013800200dc06289e5005631bc009402b8096003400189e6802700dc6ad89e500021a54062802b00260d64006803d008d012e0008e8b018900de0068003129e00dc0aa4047932e0ecc4c940378056031474589268057004c185800d00560ecc4f28037008e40344ef4047801a004c0158d5b006e000c0c389e507660e8c0b18359018a0c2c0c2803d14e2402c4ef403d837a0c5439787c90ee61b4c214811b1cca393c3b880d71e160ca402380630a720ce43638d7c806f0034009802b13ca0ecc001894f14fa24b453c402b93b60034001802b129e0034001814f018a31bc4f2402b800203140de811080272794006800313ce000434a80c500263fac39787310f921ed44ec853f084e19944ee900b0862181a009c9d9018a03040068003024d00364ee89e1001a275c009899d0fc9003610a800d1375004e24189e0801b2784241800113c23a14062400b8a7215b43bd4009851e38e4188851d01a100165a0802b1171000e71f869b0026000c6e790c7001201ec08e83b50ca618846d280048013000c85380090d3635bc0cc8e3f218e00f407380e11802002c06e8382800b0b2c5c840038096004c71f807b000a1a6c0018051001a3b6429a803709a20e640cb84cd1b4900de24b8009006d01460288027009600f40098e3f01c230044678ad317e6125c1be801f096e335a028ce3f0d360e940708a9d1119012e002832b000500de025815a800b00dc1ac8e3f002603846a9803d0dbe0144215865913ca252c0658005018237844eb40518006009c0ba8fe70676059c5a840379c7e004c0708d53006e1b7c76c8c0102ea056c5fa804b8096098c68a40379c7e004c0708d530d360e9460480370ca62a74220862121ca22141e88da500962fd201ece3f0a59004e009803d0d36194c31086df1b4900f634d80130ca6187c01e86df048638fc07083cd17ea04c413e827f1c5213a4001804b1b6600340784013807a1b7c121869b1c7e174c2ea80d901ce03841e68bf5002635bc098819900160d64025c00300963452005c00b081a10644b4401397ea38fc073864d0d3604c40138013001623640018d1507e6012e6128c288027009c326869b003a0df422088010026021c433403d8dbe1a6c85384d10336196432b8ebb0baa037c02583410079012e2ea865701be3aec2238349007b2aec1b1402b803a2154028802b06f1007600e80af0a5a024401e81430112119402587ef119a3e7c097408980960d8a00ec01d06e614b401e81490266228c1b1401d803a0c2c001803d1eb61bc43938143063e14b4000804b192634ec66281630fde148409e404b807a084442a80990096232201dc7c1015d007645c803b06e6305400e80028077374401583791171007601e8bf507162e74451817d0ab9006605880ae80271934327880106ae007400984451c7e0262005c64f0c9a002400c84971c7e002c0708c011c7e039c01d8087003e42d46f08b911002057c25b403b8b02066c07e400b8032000c004864f0c9a002c5a8836b1c7e42746d9401988960062017c00f00010066012800912d1002e28980d48013006432780d91b52002476c80dd01fe03845ce8d9300161f041f9837d00023ddc7be824f13220324537881914bd002e06e864f01b236a40048b9d01ce022407f88370032002c1ec802f00760e0c1aa85f7003e22cc07c403b88021112017c0cf1039002606e864f01b236a407f803504ee038422a8019007600241f988211e1a110c017400981b21934327880100120e340af403b8c9e03646d48b9d01ce0224326837d07062004005815f07b20e3401d40d9803205d425080b701fe00d413b40198032378424b8e3f0c9e36d407f808901ce36944ab84ed1db2053406c4019892e00640ba400b80160432000c00b0001062600585ae830f002c1444185801612c20c1c00b07b504be005812e8303002c43d417b801629220b7c00b1809045e005811682d3002c4b54161801615420acc00b12d90556005894c829f002c54140d9801603620a6c1d503e9026e0058001154e23d4539809a829300f42968177026504f62b282f88273002c2ad4137930a1f944bc412d804a02f40ae8ea907820252091cd8b1b35047e514897b1d162822043c57d0ac1008634285e70626021c010907f0ede162c3e241139d8e114a051c0a30ae5044605182548203199419640d9952e036207cc1370c5e2522074c2b30fc90236217808c81cb06c476540d785720fea066c0b1031102be00580d8814f12641e7408d836a1732004c009069d021e342818c81030cf4882407d819a250202ac4b31845013e6f0899c809b2ea40c585de8057002c015402d8602028409c4005800a))) (q (q (ReplayFast.packedGroup 6 0x24c001800b0002060c4a380bd0ae22d7c75f86870f6224943df80a7127e43e449d402380422e3a009c2fb037e1a2421685bf0c921214754907b007e413c3c685fd0c6a162c055400b815e008c4e6801312e624bc00189d3000202f400780a71386272c4e384350b7e002c32089c907662712009c023139a000c4e980130926271a009c023139a00a400380bd018e000c4e9800100260034860892f137a40bc4e340298046273400189d3018e009e7458000804702bc4e3892f018e0004349802312e6121c079804c8047031c0df80010d2612ec0e1892f138e10bc26280270f221e344e987c90eaa0c6c34e807507ae36a405e800f00ce191c4e589c300be272435189c5067e0dfc011816b058226f2011cda9001a008c16380f70b862eec6dd8036804f031c0df8001090a02f42df8082804301ec00a801b0bb20082012c00f0151008e011801b00f5008e0018023040e01ec6d182cb058e111418c8dbb025208047ef402380f600540b088b9010a05fc00682611246196431e80ef145100860208d670111003e010800306b2058401180250002003c05e8027000e00a40498105011e10f40dc89610b7e03d2014c021004600941ac81610002003c05e80270052001c00180c1128e3254008806905de331a014c007017a00040078359055200a409187808053000c049808f087a06e44b085bf01e1009e000868d000608546f08cc721820aa40138093011e030c063843d0bd215c419886351f01009e000868d00ca251c497893306023fb42b885e90f6607843e48632804b0d640b088b9005e2d9a011c359117200840018161001a008c0178025168e099459b40258bb22dc2011c023001a00840018001001e02f40128007004e024c4a381bd0b8200a2013c43d00ca20ac0474025817a0004011800d0042000c10a8025087a0194063808f0b8230b2012c0bd0002000c4a3892f0b82362c616402380420aa4027402186b2058401788b90042008c01380bd005e0d640008215022a009403e8065012a21ac063402386b2009c05e802f006633cc0968359004500ce003843700de1c0483d899d0fa601a417782e114c62df449a4029820200a2018c21513a5009e00e802f06b208540118001004a01f40328095018e15c40a0402382c222e4010c02516d9007605e8359000e05a4008812b003a1c040ac80250c1d00761ac8161005e004445c812d087a2db200cc003042a0064010802308820384569902301ce2c845208027003a0df461183b11236000c50380451731008e2208007004e16ec00e8003000225fc67a88cb0e5e1cb43b987bf06fa0ccc46d82ef0aca12542b14021812e02440e28003003229040138215088200741be8dc900b604bc54b866d00aa05dc26840198042085422080030122025c0088019002a05fc31e83068043085422083590006038481180510552073416582c9152e09f47fc83cb0042281c0194021800215d44b385650135006600e8051039a0b2c1648103118209f411880ad136622a402e81c906e21452008c0110552006409c87d31796003c01085f71dd6242c11b81508043058420c8d328033006400882a90fa6112c22381c52196363c048871f219a025c02d40198022001c03f800d0552041c08487d30032112c22381c500e617dc6c781290e3e08dc29980fb02150066008816111721182008c00700fe00343e98011020e04240b9809102f2054406d801903550046003807f001a1f4c1eb8021055200440118445219601444398087164208c46d281510062130c366403180322322011c139000e01fc0068cf507ae00841548087079608942b2830680430aa409c87d3020a008420a8441003a33cc78787930d7e1f4c1548d810462041400388a702a203345e340219b0208c4775834702a10046090812502a1002e2df8020800f00040038a130006286418f800b002228442b284991a75004649b80bd002210d45064011941a001c50989370006286406280bd000216fc0108641141e0ecc505400b800e284c0018a19000202f434680b912f206c42b2838114d227ec7bb8a110c2a1204051825b14160ec42aa822f0f49001e18f8007000202e46f687910ee6031405e800b070a04ec5058937002200ea005ca190046284400080b91bda1e4c3da878d0eaa1a8c40d800b1415008e50c8001017206fc05e85651eee27ec30b8a8b08d5002e1d889c0800f002c00389788017000405c8ded0f261afc00580e51415002e00589fb028a000405c8ded0f1e1b644f580eb103227040b180311422012416f8a070f221dcc1d8838d0046031482987c108420ccc0ab40238b0a02d406282330682219c2128023025d00c641e8001018a0d6405c88411032270400589fb1bda1e343bf8e6d070a11440a287930d7e1e3c36c87910ee602f434680e51716052c4f58389141600c404f80d31aaa13c4008c333067e2c72005c001017237b43c987b50d7e1e3c36c80c506b202f4346883d10823a147bb89c11422002c0a380e51716052c4f58a0b013e027408980310c32186c09f853d09c21b9c359801101da01aa024c001017203244fd8f771422032c6f6878f0db201240b689788093000405c80cb1bda1e3c3df80c913f63ddc50880bd1d7a28640248a0c819703244fd8f77142211d423989791d7a2862064c0cb12f2032400080b90196) (ReplayFast.packedGroup 5 0x201c39687bf002a045c18f875f1b0e02cc025800c802b001c04780bb20720292004c0af002a006c004846d017a0044003800112de1cc43da872d0f7e1cbc3e482b9000a1a542b2875f002e164400686650096235c4ff401b803600147df8014803700040028011000e02f400d896f0e621ed400c800b1036002200dc015017a000400880070182000c514800512de1cc43da81b90d2a0624795831f001608140e8804b077900560008011017a001c0608003023e00440018007000a02f400a800112de1ccc360872f0ee60ae434a801b063e31bc6d58a33114e2d2c1d9800b0eae161421485e700b1006e0088003000e001405e8027002b000406082b903721a544c5897b063e31bc2b2897d1b0e08141d9803d0ead002605e8011000e00044b787330eba03040028003147e28a4183843508820ecc1288a33074e3fca002c011000e06e4002805300020c7c6eb87990e6a201c0034005800a003400880070372000c000816f14ae025418f8e8b040a26143c281530aa60b5c57989f304460ea431581190cca21a2002c011000e06e4001800104860c7c002816f14ae26d4102400581d2001a001c0110006001400680090086001c15980010d2a0c7c0b88136801300440028057017a000c0c080090d3a038c1dd8c79004616ec00f8acb148626040468a348013001400690fd0012006c00e8015116e02dc5c4401d8006111200dc21500ea43f4163869d001a006c010806d00722a746038c6905220d1200dc367104500260018824800b000c00880050012209434e84f9017a000c0c080e3042a002c00d809513e6028426086bd017d006e0058fcd02d6376c0614009800a02f400880091f9a05ac3c787930db21afc10a800b063e441c05d80c300ee02cc0a28ed3014900260088005017a000c0c0869d01c602544c2831f01c2408c63c8825147216ec01a80f31352085404389f3001608bc05083c51401001600d80070006004400080bd05720c7c00e8005005e025442b898512de0184031835315421cbc399818b014202745be87130dba27ac00489f2805f01bc003401d8022006c164831f000e02f400180af00de2a84312822f05b1006e0038003002200041eb801d017a01d400d807900de01c404a8c6f153628b2014c2150015004601480108027085435b800a802300cc05e8007005e25040498001104a24ec023871d0026003400887d3128e24945be82e1126900ce003802f1282209483d402f805e00a610a8028805f000c0038033033a049c4a3800101263a2c0174033812606f44a3800103060c7c102402f924a012c05740298052002c04980a10002250441280808053)) (q (ReplayFast.packedGroup 4 0x440008009014a005451f40098022001400690c1002e0024001800f017a10d400580191bc20aa400080bd0d1a02ec06180a70bd2022c46b87c720fd00660008015836e001a005d0c1000202f4346800a801f430400080bd0d1a003c2df84350017023c4fc898b036e029c2608a510eb21ecc3518f2b14661554005400fa182000405e868d12fe28fc4f780a705fe17a451b8615048e15c42b7800b0aaa28aa004c017001a001400a800900060044058801b003a28fc6e780bd0032003c005401d8b76430405e85bf086a03cc4fc83b90d9e1c3c71c8223026209f200dc16321823784154846d000202f4346801b003e10d4174883101e600744f4844109462d4c5e2401f817a02646f090c1055200044f78dcf0bd204643468415003213044d48d6300161f6c3e7856302ca00b200ec0010d1a20c40798acb13e1006e000868d13f220c451f4017800a00348608001017a1a340018011003610d400b85650001006e00d8000802f023c4fc81b709821af474f8030801b000c01587fb0496005c00680211775003600680030022000407b801b8aca28fa00bc02b0006092c3fd8d40802b1f44002400f80023afc2b28098801300140018011000200940db800f1452001e10a8ea30015001605780090006023c0088007017a0ae400281b90002) (ReplayFast.packedGroup 1 0x70006004400480e3000a004c0004007800a00240018011012a038c00380008007000c002800914ae0c7c000808f1d0a00a2004c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23288 : (runProg 6 (evenMask 217) (s23288,get4 s23288 0) p23288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h70 h76 h82 h84 h86 h88 h94 h98 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R (R Z5254 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2223,(R (R (R Z7255 u82 82) u98 98) u118 118),Z2223,Z2223⟩,Z3085⟩,⟨⟨(R u1 Z211 1),Z4408,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,Z5583,Z1341,Z1341⟩,⟨Z2358,(R Z7649 u98 98),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨Z483,(R (R Z4771 u20 20) u84 84),Z483,Z483⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6483,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7768 u98 98) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R Z720 u94 94),(R (R Z5067 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1869 u104 104),(R (R (R Z7075 u40 40) u85 85) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 Z2849 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5272 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,(R (R Z7288 u82 82) u118 118),Z2248,Z2248⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z308 15),Z4500,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,Z5775,Z1389,Z1389⟩,⟨(R (R Z2396 u102 102) u106 106),Z7679,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z550 79),(R Z4888 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z7804,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R Z5131 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R Z7131 u98 98),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,(R u49 Z2930 49),Z3774⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4211 u20 20) u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1287,(R (R Z5298 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2273,(R (R Z7382 u40 40) u104 104),Z2273,Z2273⟩,Z3198⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4638,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1421,(R Z5970 u85 85),Z1421,Z1421⟩,⟨Z2477,(R (R (R Z7712 u40 40) u94 94) u104 104),Z2477,Z2477⟩,Z3397⟩,⟨⟨Z591,(R (R (R Z4933 u20 20) u76 76) u84 84),Z591,Z591⟩,⟨Z1797,(R (R Z6822 u40 40) u104 104),Z1797,Z1797⟩,⟨(R Z2670 u20 20),(R (R (R Z7832 u40 40) u104 104) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3639⟩,⟨⟨(R u15 Z768 15),(R (R Z5211 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,(R Z7161 u118 118),Z2108,Z2108⟩,Z2978,Z3848⟩⟩,⟨⟨⟨Z146,(R (R (R Z4246 u20 20) u84 84) u124 124),Z146,Z146⟩,⟨Z1304,Z5505,Z1304,Z1304⟩,⟨Z2340,(R (R Z7613 u40 40) u104 104),Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z447 65),Z4700,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R (R Z6194 u82 82) u98 98),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R (R (R Z7748 u40 40) u98 98) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z669,(R (R Z5038 u76 76) u106 106),Z669,Z669⟩,⟨Z1826,(R (R Z6863 u40 40) u104 104),Z1826,Z1826⟩,(R (R Z2750 u85 85) u118 118),Z3697⟩,⟨⟨(R Z888 u20 20),(R (R Z5231 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2145,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2145,Z2145⟩,Z3018,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4084 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),(R (R Z5258 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R Z7268 u82 82),Z2235,Z2235⟩,Z3093⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4428,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1362,(R Z5665 u106 106),Z1362,Z1362⟩,⟨(R u38 Z2362 38),Z7657,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3267 63)⟩,⟨⟨Z502,(R (R (R Z4777 u20 20) u84 84) u106 106),Z502,Z502⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z7779 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3557⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1880 38),Z7102,(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z2859,Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1257,(R (R Z5276 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2252,(R (R Z7336 u40 40) u104 104),Z2252,Z2252⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z331 79),Z4512,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨(R (R Z2400 u102 102) u106 106),Z7684,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3320⟩,⟨⟨(R u79 Z557 79),(R Z4910 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7817 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨(R u79 Z754 79),Z5144,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,(R Z7136 u98 98),Z2015,Z2015⟩,(R u113 Z2943 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1291,(R (R Z5302 u20 20) u84 84),Z1291,Z1291⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z7470 u40 40) u85 85) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3202⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4656 u106 106),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5994,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2493,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z2493,Z2493⟩,Z3417⟩,⟨⟨(R u15 Z630 15),(R Z4969 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,(R Z6838 u94 94),Z1808,Z1808⟩,⟨(R Z2694 u124 124),(R Z7838 u118 118),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3647⟩,⟨⟨(R u79 Z794 79),(R (R Z5216 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2131 u106 106),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2987,Z3860⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4316,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1308,(R Z5535 u106 106),Z1308,Z1308⟩,⟨Z2345,(R (R Z7617 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨Z455,Z4720,Z455,Z455⟩,⟨Z1510,(R Z6222 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨(R Z693 u6 6),(R Z5043 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1833,(R (R (R Z6867 u40 40) u104 104) u118 118),Z1833,Z1833⟩,Z2806,Z3706⟩,⟨⟨(R Z941 u20 20),(R (R Z5235 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2149,(R Z7237 u82 82),Z2149,Z2149⟩,(R u63 Z3025 63),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4100 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,(R (R Z5263 u20 20) u84 84),Z1174,Z1174⟩,⟨Z2240,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2240,Z2240⟩,Z3097⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4456,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1369,(R Z5735 u106 106),Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R (R Z7668 u40 40) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4781 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1629,(R (R Z6603 u40 40) u104 104),Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z7795,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3574⟩,⟨⟨(R u15 Z735 15),Z5105,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z7112,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2883 u24 24) u40 40),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4188,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1264,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1264,Z1264⟩,⟨Z2256,(R Z7354 u98 98),Z2256,Z2256⟩,Z3177⟩,⟨⟨(R u79 Z343 79),(R Z4564 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R Z5847 u106 106),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7691 u94 94) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3335⟩,⟨⟨Z577,(R (R (R Z4923 u20 20) u76 76) u84 84),Z577,Z577⟩,⟨Z1736,(R (R Z6754 u82 82) u98 98),Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R (R Z7823 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3617⟩,⟨⟨(R u15 Z760 15),(R Z5174 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R (R Z7152 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2953 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4234 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1295,(R (R Z5306 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2318,(R Z7567 u94 94),Z2318,Z2318⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z414 1),(R Z4672 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,Z6007,Z1455,Z1455⟩,⟨(R Z2504 u104 104),(R Z7726 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3433⟩,⟨⟨(R u79 Z646 79),(R Z5006 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,(R Z6845 u98 98),Z1813,Z1813⟩,(R (R Z2698 u84 84) u124 124),Z3661⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2137,(R Z7215 u82 82),Z2137,Z2137⟩,Z2991,Z3866⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4344 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1318,(R Z5566 u106 106),Z1318,Z1318⟩,⟨(R u38 Z2350 38),(R Z7638 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3253 127)⟩,⟨⟨Z471,(R Z4733 u76 76),Z471,Z471⟩,⟨Z1519,Z6283,Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R (R Z7757 u98 98) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3493⟩,⟨⟨(R Z697 u6 6),(R (R Z5054 u76 76) u124 124),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1852,Z6882,Z1852,Z1852⟩,(R u63 Z2815 63),Z3718⟩,⟨⟨(R Z965 u84 84),(R (R Z5241 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2153,(R (R Z7247 u82 82) u94 94),Z2153,Z2153⟩,(R u127 Z3057 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4116 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5267 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2244,(R Z7278 u82 82),Z2244,Z2244⟩,(R u63 Z3136 63)⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4476,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1376,Z5747,Z1376,Z1376⟩,⟨Z2378,(R (R Z7672 u40 40) u104 104),Z2378,Z2378⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),(R Z4819 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u88 Z1650 88),(R (R Z6636 u40 40) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2595 49),(R (R Z7800 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3585⟩,⟨⟨(R u79 Z743 79),Z5112,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1929 38),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R Z2906 u104 104) u118 118),Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4206 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1282,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1282,Z1282⟩,⟨Z2260,(R (R Z7377 u40 40) u104 104),Z2260,Z2260⟩,Z3194⟩,⟨⟨Z353,(R Z4624 u106 106),Z353,Z353⟩,⟨Z1413,(R Z5858 u124 124),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7696 u94 94) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨Z585,(R (R (R Z4927 u20 20) u76 76) u84 84),Z585,Z585⟩,⟨Z1788,(R (R (R Z6786 u40 40) u85 85) u104 104),Z1788,Z1788⟩,⟨Z2652,(R (R Z7827 u40 40) u104 104),Z2652,Z2652⟩,Z3632⟩,⟨⟨(R u15 Z764 15),Z5183,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2084,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2084,Z2084⟩,Z2961,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4240 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1299,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1299,Z1299⟩,⟨Z2329,(R Z7583 u94 94),Z2329,Z2329⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R u65 Z437 65),Z4684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6107,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2511 49),(R Z7738 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u79 Z657 79),(R Z5015 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z6853,Z1818,Z1818⟩,(R u49 Z2707 49),Z3683⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5225 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,(R (R Z7225 u82 82) u118 118),Z2141,Z2141⟩,(R (R Z3014 u106 106) u124 124),Z3875⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4360,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5571 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2354,(R Z7643 u98 98),Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨Z478,(R (R Z4751 u20 20) u84 84),Z478,Z478⟩,⟨(R Z1526 u22 22),(R Z6442 u118 118),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2537 113),(R (R Z7761 u98 98) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500⟩,⟨⟨(R u70 Z708 70),(R (R Z5062 u20 20) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z7047 u82 82),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R u127 Z2840 127),Z3725⟩,⟨⟨(R Z1045 u22 22),(R (R Z5246 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2212,(R (R Z7251 u82 82) u98 98),Z2212,Z2212⟩,(R Z3068 u124 124),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4072 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1142,(R (R Z5255 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2224,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2224,Z2224⟩,Z3086⟩,⟨⟨(R u1 Z213 1),Z4412,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5585,Z1343,Z1343⟩,⟨(R u38 Z2359 38),(R (R Z7650 u98 98) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3264⟩,⟨⟨Z484,(R (R Z4772 u20 20) u84 84),Z484,Z484⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z7776 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨(R u15 Z726 15),(R (R Z5068 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u98 98) u104 104),Z7095,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,(R u127 Z2850 127),Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R (R Z5273 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2249,(R (R Z7290 u82 82) u118 118),Z2249,Z2249⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z309 15),Z4502,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z5777 u124 124),Z1390,Z1390⟩,⟨(R Z2397 u106 106),(R Z7680 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z551 79),(R Z4899 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z7808,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3598⟩,⟨⟨(R u79 Z749 79),Z5137,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z7132 u98 98),Z1977,Z1977⟩,(R u49 Z2932 49),Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z4212 u20 20) u84 84),Z88,Z88⟩,⟨Z1288,(R (R Z5299 u20 20) u84 84),Z1288,Z1288⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7445 u85 85) u98 98),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3199⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4640,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5978,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2478 u40 40),(R (R (R Z7713 u40 40) u94 94) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3399⟩,⟨⟨Z618,(R (R (R Z4934 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨Z1798,Z6824,Z1798,Z1798⟩,⟨(R Z2671 u20 20),Z7833,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3641⟩,⟨⟨(R u79 Z787 79),(R (R Z5212 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2109,Z7162,Z2109,Z2109⟩,Z2981,Z3854⟩⟩,⟨⟨⟨Z152,(R (R (R Z4248 u20 20) u84 84) u124 124),Z152,Z152⟩,⟨Z1305,Z5522,Z1305,Z1305⟩,⟨Z2342,(R (R Z7614 u40 40) u104 104),Z2342,Z2342⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R (R (R Z7749 u40 40) u98 98) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨Z671,(R (R Z5039 u76 76) u106 106),Z671,Z671⟩,⟨Z1827,(R (R Z6864 u40 40) u104 104),Z1827,Z1827⟩,(R u38 Z2765 38),Z3699⟩,⟨⟨(R Z889 u22 22),(R (R Z5232 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2146,(R Z7232 u82 82),Z2146,Z2146⟩,(R u63 Z3019 63),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4092 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1161 88),(R (R Z5260 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2236,(R (R Z7270 u82 82) u118 118),Z2236,Z2236⟩,Z3094⟩,⟨⟨(R u65 Z233 65),Z4440,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1363,(R (R Z5691 u106 106) u124 124),Z1363,Z1363⟩,⟨(R u38 Z2363 38),(R (R Z7660 u40 40) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z506 u76 76),(R (R Z4778 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1606,(R Z6558 u98 98),Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3561⟩,⟨⟨(R u15 Z732 15),(R (R Z5072 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z7107 u94 94),Z1897,Z1897⟩,Z2860,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1259,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2253,Z7338,Z2253,Z2253⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z335 79),Z4542,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1398,(R (R Z5841 u106 106) u124 124),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7687 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3321⟩,⟨⟨Z567,(R Z4911 u76 76),Z567,Z567⟩,⟨(R u38 Z1723 38),Z6663,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R (R Z7818 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨(R u79 Z757 79),Z5147,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R (R Z7138 u40 40) u104 104),Z2022,Z2022⟩,(R u113 Z2946 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,(R (R Z5303 u20 20) u84 84),Z1292,Z1292⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z7471 u40 40) u85 85) u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3203⟩,⟨⟨Z406,(R Z4660 u106 106),Z406,Z406⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5998,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2501 u104 104),(R (R (R Z7717 u40 40) u94 94) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3418⟩,⟨⟨(R u15 Z633 15),(R (R Z4972 u76 76) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1809,(R Z6839 u98 98),Z1809,Z1809⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7844 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3649⟩,⟨⟨(R Z810 u76 76),(R (R Z5217 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2133 u106 106),(R (R Z7186 u82 82) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2988,Z3861⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4320,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1310,Z5539,Z1310,Z1310⟩,⟨Z2347,Z7623,Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨Z459,(R Z4724 u124 124),Z459,Z459⟩,⟨Z1512,(R Z6223 u82 82),Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R (R (R Z7753 u40 40) u98 98) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3488⟩,⟨⟨Z694,(R (R Z5045 u76 76) u124 124),Z694,Z694⟩,⟨Z1834,(R (R Z6868 u40 40) u104 104),Z1834,Z1834⟩,(R u63 Z2808 63),Z3708⟩,⟨⟨Z960,(R (R Z5236 u20 20) u84 84),Z960,Z960⟩,⟨Z2150,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2150,Z2150⟩,(R u63 Z3031 63),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4104 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),(R (R Z5264 u20 20) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2241,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2241,Z2241⟩,(R u63 Z3125 63)⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4460,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1370,(R (R Z5736 u106 106) u124 124),Z1370,Z1370⟩,⟨Z2367,(R (R Z7669 u40 40) u104 104),Z2367,Z2367⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4782 u20 20) u84 84) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1630 u24 24),Z6618,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3575⟩,⟨⟨(R u15 Z737 15),Z5107,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),Z7113,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2884 u24 24) u40 40),Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4194 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1265,(R (R Z5291 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2257,(R (R (R Z7355 u40 40) u98 98) u104 104),Z2257,Z2257⟩,Z3184⟩,⟨⟨(R u79 Z344 79),Z4580,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R (R Z5848 u106 106) u124 124),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7692 u94 94) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨Z579,(R (R (R Z4924 u20 20) u76 76) u84 84),Z579,Z579⟩,⟨Z1765,(R Z6755 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R Z7824 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩,⟨⟨(R u15 Z761 15),(R Z5175 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),(R (R Z7153 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2955 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4236 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1296,(R (R Z5307 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2319,(R (R Z7571 u40 40) u104 104),Z2319,Z2319⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R u1 Z415 1),Z4674,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,Z6014,Z1456,Z1456⟩,⟨(R Z2505 u104 104),(R (R (R Z7734 u40 40) u98 98) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3434⟩,⟨⟨(R u79 Z647 79),(R Z5008 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,(R Z6847 u98 98),Z1814,Z1814⟩,(R (R Z2699 u84 84) u124 124),Z3672⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2138,(R (R Z7216 u82 82) u94 94),Z2138,Z2138⟩,Z2998,Z3868⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4348,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1324,(R Z5567 u106 106),Z1324,Z1324⟩,⟨Z2351,(R Z7639 u94 94),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨Z472,(R (R (R Z4734 u20 20) u76 76) u84 84),Z472,Z472⟩,⟨(R Z1521 u22 22),(R Z6410 u98 98),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2533 113),(R Z7758 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3495⟩,⟨⟨(R u70 Z702 70),(R (R Z5058 u20 20) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1853,(R Z7041 u82 82),Z1853,Z1853⟩,(R u63 Z2826 63),Z3719⟩,⟨⟨(R Z966 u84 84),(R (R Z5243 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2154,(R (R Z7248 u82 82) u98 98),Z2154,Z2154⟩,(R u127 Z3061 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5269 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2245,(R (R Z7281 u82 82) u118 118),Z2245,Z2245⟩,(R u63 Z3138 63)⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨Z1381,(R Z5768 u106 106),Z1381,Z1381⟩,⟨Z2384,Z7673,Z2384,Z2384⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z519 15),Z4845,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1655 u94 94),(R (R Z6639 u40 40) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R u79 Z744 79),Z5114,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1930 38),(R Z7123 u94 94),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2912,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4208 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1283,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨Z2261,(R (R Z7378 u40 40) u104 104),Z2261,Z2261⟩,Z3195⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4628,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1415 u20 20),(R Z5869 u124 124),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2454,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2454,Z2454⟩,Z3393⟩,⟨⟨Z588,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z588,Z588⟩,⟨Z1789,(R (R Z6811 u40 40) u104 104),Z1789,Z1789⟩,⟨Z2655,(R (R (R Z7828 u40 40) u104 104) u118 118),Z2655,Z2655⟩,Z3633⟩,⟨⟨(R u15 Z765 15),(R (R Z5208 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2104,(R (R Z7157 u40 40) u104 104),Z2104,Z2104⟩,Z2965,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4241 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1301,(R (R Z5311 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2330,(R Z7587 u94 94),Z2330,Z2330⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u65 Z440 65),(R Z4688 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R (R Z6143 u40 40) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2514 49),(R Z7740 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3455⟩,⟨⟨(R u79 Z658 79),(R Z5017 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,Z6855,Z1820,Z1820⟩,(R u49 Z2719 49),Z3684⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5227 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2142,(R Z7226 u82 82),Z2142,Z2142⟩,(R (R Z3015 u106 106) u124 124),Z3876⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4392,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1338 u82 82),Z5574,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2355,(R (R (R Z7645 u40 40) u98 98) u104 104),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨Z480,Z4757,Z480,Z480⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6466 u40 40) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z7762 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩,⟨⟨Z710,(R (R Z5063 u20 20) u84 84),Z710,Z710⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z7048 u82 82),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u127 Z2841 127),Z3726⟩,⟨⟨(R Z1046 u22 22),(R (R Z5247 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2214,(R (R Z7252 u82 82) u98 98),Z2214,Z2214⟩,Z3075,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4076 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5256 u20 20) u84 84) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2229,(R Z7262 u82 82),Z2229,Z2229⟩,Z3091⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4420,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1345,Z5653,Z1345,Z1345⟩,⟨Z2360,(R Z7651 u98 98),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨Z485,(R (R Z4773 u20 20) u84 84),Z485,Z485⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z7777 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨(R u15 Z727 15),(R (R Z5069 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z7096 u94 94),Z1871,Z1871⟩,(R u127 Z2852 127),Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1236,(R (R Z5274 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2250,(R (R Z7297 u85 85) u98 98),Z2250,Z2250⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z314 15),Z4504,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1392,(R Z5784 u124 124),Z1392,Z1392⟩,⟨(R Z2398 u102 102),Z7681,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3318⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6651 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z7811,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3601⟩,⟨⟨(R u79 Z750 79),Z5138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z7133 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2935,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4216 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1289,(R (R Z5300 u20 20) u84 84),Z1289,Z1289⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R (R Z7446 u40 40) u85 85) u98 98) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3200⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4648,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5979,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2479 u40 40),(R (R (R Z7714 u40 40) u94 94) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3412⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,Z6826,Z1799,Z1799⟩,⟨Z2679,(R Z7835 u118 118),Z2679,Z2679⟩,Z3642⟩,⟨⟨(R u79 Z788 79),(R (R Z5214 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,(R Z7165 u118 118),Z2122,Z2122⟩,Z2984,Z3858⟩⟩,⟨⟨⟨Z159,(R (R Z4250 u20 20) u84 84),Z159,Z159⟩,⟨Z1306,Z5531,Z1306,Z1306⟩,⟨Z2343,(R (R Z7615 u40 40) u104 104),Z2343,Z2343⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z450 65),Z4712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R (R (R Z7750 u40 40) u98 98) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3464⟩,⟨⟨Z677,(R (R (R Z5040 u76 76) u106 106) u124 124),Z677,Z677⟩,⟨Z1828,(R (R Z6865 u40 40) u104 104),Z1828,Z1828⟩,(R u38 Z2767 38),Z3703⟩,⟨⟨Z917,(R (R (R Z5233 u20 20) u84 84) u124 124),Z917,Z917⟩,⟨Z2147,(R Z7233 u82 82),Z2147,Z2147⟩,(R u63 Z3023 63),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4096 u76 76) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2237,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2237,Z2237⟩,Z3095⟩,⟨⟨(R u65 Z238 65),(R Z4444 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z5692 u106 106),Z1364,Z1364⟩,⟨Z2364,Z7663,Z2364,Z2364⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4779 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1619,(R (R Z6574 u40 40) u104 104),Z1619,Z1619⟩,⟨(R u49 Z2549 49),(R (R Z7781 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3563⟩,⟨⟨(R u15 Z733 15),Z5103,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1911,(R Z7108 u98 98),Z1911,Z1911⟩,Z2870,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4180,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1260,(R (R Z5288 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2254,(R (R Z7343 u94 94) u98 98),Z2254,Z2254⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z340 79),(R Z4548 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R Z5842 u106 106),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7689 u94 94) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z568,(R Z4917 u76 76),Z568,Z568⟩,⟨(R u38 Z1729 38),(R Z6702 u118 118),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2633 113),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨Z758,(R Z5150 u106 106),Z758,Z758⟩,⟨(R Z2024 u104 104),(R (R Z7145 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2947 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1293,(R (R Z5304 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2295,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z2295,Z2295⟩,Z3209⟩,⟨⟨(R u1 Z408 1),(R Z4664 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z6003 u40 40) u104 104),Z1447,Z1447⟩,⟨(R Z2502 u104 104),(R Z7722 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3420⟩,⟨⟨(R u15 Z634 15),(R Z4976 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1811,(R (R (R Z6841 u40 40) u98 98) u104 104),Z1811,Z1811⟩,⟨(R Z2696 u84 84),Z7845,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3651⟩,⟨⟨Z811,(R (R Z5218 u20 20) u84 84),Z811,Z811⟩,⟨(R Z2134 u106 106),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z2989,Z3863⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4324,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1311,(R Z5544 u106 106),Z1311,Z1311⟩,⟨Z2348,Z7626,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨Z460,Z4726,Z460,Z460⟩,⟨Z1513,(R (R Z6266 u40 40) u104 104),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z7754 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨(R Z695 u6 6),(R Z5051 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1838,Z6875,Z1838,Z1838⟩,(R u63 Z2811 63),Z3710⟩,⟨⟨Z961,(R (R Z5237 u20 20) u84 84),Z961,Z961⟩,⟨Z2151,(R (R Z7243 u82 82) u94 94),Z2151,Z2151⟩,(R u63 Z3037 63),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5265 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2242,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z2242,Z2242⟩,(R u63 Z3127 63)⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R Z4464 u124 124),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1371,(R Z5737 u106 106),Z1371,Z1371⟩,⟨(R u38 Z2368 38),(R (R Z7670 u40 40) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4783 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1631 u24 24),(R (R Z6631 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z7798 u40 40) u104 104),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3578⟩,⟨⟨(R u15 Z741 15),(R Z5108 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1922 u102 102),(R Z7116 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u88 Z2892 88),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4199 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1267,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1267,Z1267⟩,⟨Z2258,(R (R Z7363 u40 40) u104 104),Z2258,Z2258⟩,Z3186⟩,⟨⟨(R u79 Z346 79),(R Z4584 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R (R Z5850 u106 106) u124 124),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7693 u94 94) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨Z580,(R (R (R Z4925 u20 20) u76 76) u84 84),Z580,Z580⟩,⟨Z1786,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1786,Z1786⟩,⟨Z2645,(R (R (R Z7825 u40 40) u104 104) u118 118),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u15 Z762 15),(R (R Z5176 u106 106) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R (R Z7154 u40 40) u104 104),Z2029,Z2029⟩,(R u113 Z2956 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4238 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1297,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1297,Z1297⟩,⟨Z2326,Z7577,Z2326,Z2326⟩,(R Z3226 u94 94)⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z6019,Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z7735 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3437⟩,⟨⟨(R u79 Z648 79),(R (R Z5010 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,(R (R Z6849 u40 40) u104 104),Z1815,Z1815⟩,Z2700,Z3680⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5223 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2139,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2139,Z2139⟩,Z3009,Z3873⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4352,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1330,(R Z5568 u106 106),Z1330,Z1330⟩,⟨Z2352,(R (R Z7641 u94 94) u118 118),Z2352,Z2352⟩,(R u127 Z3255 127)⟩,⟨⟨Z474,(R Z4740 u76 76),Z474,Z474⟩,⟨(R Z1522 u22 22),Z6414,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2534 113),(R Z7759 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3496⟩,⟨⟨Z704,(R (R Z5059 u20 20) u84 84),Z704,Z704⟩,⟨Z1854,(R (R Z7043 u82 82) u98 98),Z1854,Z1854⟩,(R u127 Z2834 127),Z3722⟩,⟨⟨(R Z967 u84 84),(R (R Z5244 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2156,(R (R Z7249 u82 82) u98 98),Z2156,Z2156⟩,(R u127 Z3062 127),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4122 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2246,(R Z7283 u82 82),Z2246,Z2246⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z302 15),Z4492,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1382,(R Z5770 u106 106),Z1382,Z1382⟩,⟨Z2390,(R Z7676 u118 118),Z2390,Z2390⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z524 15),Z4855,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6642 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u79 Z745 79),Z5127,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),(R Z7127 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2920 49),Z3767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4209 u20 20) u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1285,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z1285,Z1285⟩,⟨Z2262,(R (R Z7379 u40 40) u104 104),Z2262,Z2262⟩,Z3196⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4632,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1416 u20 20),(R Z5872 u124 124),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2475 u40 40),(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3394⟩,⟨⟨Z589,(R (R (R Z4931 u20 20) u76 76) u84 84),Z589,Z589⟩,⟨Z1791,(R Z6819 u98 98),Z1791,Z1791⟩,⟨Z2658,(R (R Z7829 u40 40) u104 104),Z2658,Z2658⟩,Z3635⟩,⟨⟨(R u15 Z766 15),(R (R Z5209 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2105,Z7158,Z2105,Z2105⟩,Z2966,Z3837⟩⟩,⟨⟨⟨Z139,(R (R Z4242 u20 20) u84 84),Z139,Z139⟩,⟨Z1302,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1302,Z1302⟩,⟨Z2338,(R (R (R Z7590 u40 40) u98 98) u104 104),Z2338,Z2338⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6182 u82 82),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨(R u79 Z659 79),(R (R Z5019 u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,(R (R Z6856 u40 40) u104 104),Z1821,Z1821⟩,(R u113 Z2738 113),Z3686⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2143,(R (R Z7227 u82 82) u94 94),Z2143,Z2143⟩,(R Z3016 u106 106),Z3878⟩⟩,⟨⟨⟨Z194,(R Z4396 u106 106),Z194,Z194⟩,⟨(R (R Z1339 u82 82) u94 94),Z5576,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2356 38),(R Z7646 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3260 127)⟩,⟨⟨Z481,(R (R Z4769 u20 20) u84 84),Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6467 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z7766 u98 98) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3521⟩,⟨⟨(R u70 Z712 70),(R (R Z5065 u20 20) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7051 u82 82) u118 118),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u127 Z2846 127),Z3729⟩,⟨⟨(R Z1048 u22 22),(R (R Z5248 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2217,(R (R Z7253 u82 82) u98 98),Z2217,Z2217⟩,Z3080,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4080 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R (R Z5257 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2230,Z2230⟩,Z3092⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4424,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1349,(R Z5656 u106 106),Z1349,Z1349⟩,⟨Z2361,Z7655,Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨Z491,(R (R Z4774 u20 20) u84 84),Z491,Z491⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z7778 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3555⟩,⟨⟨(R u15 Z728 15),(R (R Z5070 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),(R (R Z7100 u40 40) u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2855,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1256,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1256,Z1256⟩,⟨Z2251,(R Z7322 u98 98),Z2251,Z2251⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z320 15),Z4510,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z5822 u106 106),Z1393,Z1393⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7683 u118 118),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3319⟩,⟨⟨(R u79 Z556 79),(R Z4907 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6655,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7813 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3602⟩,⟨⟨(R u79 Z751 79),(R Z5141 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R (R Z7135 u98 98) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2940 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4222 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1290,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1290,Z1290⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z7469 u40 40) u85 85) u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3201⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4652 u106 106),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5990 u98 98),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2492,(R (R (R Z7715 u40 40) u94 94) u104 104),Z2492,Z2492⟩,Z3413⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1800,Z1800⟩,⟨Z2685,Z7836,Z2685,Z2685⟩,Z3644⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2130 u106 106),Z7166,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z2986,Z3859⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4252 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1307,Z5532,Z1307,Z1307⟩,⟨Z2344,(R (R (R Z7616 u40 40) u104 104) u118 118),Z2344,Z2344⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z452 65),(R Z4716 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1507,(R Z6211 u82 82),Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R (R (R Z7751 u40 40) u98 98) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨Z683,(R (R Z5041 u76 76) u106 106),Z683,Z683⟩,⟨Z1832,(R (R Z6866 u40 40) u104 104),Z1832,Z1832⟩,(R Z2775 u22 22),Z3704⟩,⟨⟨(R Z940 u20 20),(R (R Z5234 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2148,(R Z7235 u82 82),Z2148,Z2148⟩,(R u63 Z3024 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4098 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1165 88),(R (R Z5262 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2238,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2238,Z2238⟩,Z3096⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4452,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1366,(R Z5732 u106 106),Z1366,Z1366⟩,⟨(R u38 Z2365 38),(R (R Z7667 u40 40) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4780 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1628 u24 24),(R (R Z6575 u40 40) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z7788,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨(R u15 Z734 15),Z5104,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),(R (R Z7111 u40 40) u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2880 u40 40),Z3759⟩⟩,⟨⟨⟨Z35,Z4186,Z35,Z35⟩,⟨Z1262,(R (R Z5289 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2255,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2255,Z2255⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z341 79),Z4550,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R Z5843 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z573,(R (R (R Z4922 u20 20) u76 76) u84 84),Z573,Z573⟩,⟨(R u38 Z1730 38),(R (R Z6741 u40 40) u104 104),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2634 113),(R (R Z7822 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u15 Z759 15),(R Z5173 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),Z7147,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2952 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4230 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1294,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1294,Z1294⟩,⟨Z2317,(R Z7479 u85 85),Z2317,Z2317⟩,Z3215⟩,⟨⟨(R u1 Z411 1),(R (R Z4668 u106 106) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,Z6006,Z1452,Z1452⟩,⟨Z2503,(R Z7723 u94 94),Z2503,Z2503⟩,Z3432⟩,⟨⟨(R u79 Z645 79),(R Z4978 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,(R Z6843 u98 98),Z1812,Z1812⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7851 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R (R (R Z7200 u82 82) u85 85) u118 118),Z2135,Z2135⟩,Z2990,Z3864⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4340,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1317,Z5547,Z1317,Z1317⟩,⟨Z2349,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2349,Z2349⟩,(R u127 Z3252 127)⟩,⟨⟨Z463,Z4728,Z463,Z463⟩,⟨Z1516,(R (R Z6267 u40 40) u104 104),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z7755 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨(R Z696 u6 6),(R (R Z5052 u76 76) u124 124),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1843 u40 40),(R Z6876 u118 118),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u63 Z2814 63),Z3716⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2152,(R (R (R Z7246 u82 82) u94 94) u118 118),Z2152,Z2152⟩,(R u127 Z3056 127),(R (R Z3982 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2243,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2243,Z2243⟩,(R u63 Z3128 63)⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4470,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1375,(R Z5741 u124 124),Z1375,Z1375⟩,⟨Z2377,(R (R (R Z7671 u40 40) u104 104) u118 118),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨(R u88 Z1649 88),(R (R Z6635 u40 40) u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R (R Z7799 u40 40) u104 104),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R u79 Z742 79),Z5109,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z7117,Z1923,Z1923⟩,(R u88 Z2903 88),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4202 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1268,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1268,Z1268⟩,⟨Z2259,(R (R Z7370 u40 40) u104 104),Z2259,Z2259⟩,Z3192⟩,⟨⟨Z349,Z4588,Z349,Z349⟩,⟨Z1410,(R (R Z5852 u106 106) u124 124),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨Z581,(R (R (R Z4926 u20 20) u76 76) u84 84),Z581,Z581⟩,⟨Z1787,(R Z6761 u82 82),Z1787,Z1787⟩,⟨Z2647,(R (R Z7826 u40 40) u104 104),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u15 Z763 15),(R Z5177 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,(R (R Z7155 u40 40) u104 104),Z2083,Z2083⟩,(R u113 Z2958 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4239 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,(R (R Z5309 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2327,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2327,Z2327⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6022 u118 118),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2510 49),(R Z7736 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3451⟩,⟨⟨(R u79 Z656 79),(R (R Z5014 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z6851,Z1817,Z1817⟩,(R u49 Z2706 49),Z3682⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5224 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2140,(R Z7222 u82 82),Z2140,Z2140⟩,(R (R Z3012 u106 106) u124 124),Z3874⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4356,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5569 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u38 Z2353 38),(R Z7642 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3256 127)⟩,⟨⟨Z475,(R Z4747 u76 76),Z475,Z475⟩,⟨(R Z1525 u22 22),(R (R Z6423 u40 40) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),(R Z7760 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩,⟨⟨(R u70 Z706 70),(R (R Z5061 u20 20) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1864,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1864,Z1864⟩,(R u127 Z2837 127),Z3724⟩,⟨⟨Z969,(R (R (R Z5245 u20 20) u84 84) u124 124),Z969,Z969⟩,⟨Z2159,(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),Z2159,Z2159⟩,(R u127 Z3063 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5271 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2247,(R Z7286 u82 82),Z2247,Z2247⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z305 15),Z4496,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1388,(R (R Z5772 u106 106) u124 124),Z1388,Z1388⟩,⟨(R (R Z2395 u102 102) u106 106),Z7677,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z531 15),(R Z4885 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6643 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),Z7803,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3593⟩,⟨⟨(R u79 Z747 79),Z5128,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1941 38),(R (R (R Z7130 u40 40) u98 98) u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u49 Z2921 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4210 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1286,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1286,Z1286⟩,⟨Z2264,(R (R (R Z7381 u40 40) u104 104) u118 118),Z2264,Z2264⟩,Z3197⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4636,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R Z1418 u20 20),Z5959,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2476 u40 40),(R Z7708 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3395⟩,⟨⟨Z590,(R (R (R Z4932 u20 20) u76 76) u84 84),Z590,Z590⟩,⟨Z1796,Z6820,Z1796,Z1796⟩,⟨Z2664,(R (R (R Z7830 u40 40) u104 104) u118 118),Z2664,Z2664⟩,Z3637⟩,⟨⟨(R u15 Z767 15),(R (R Z5210 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,Z7159,Z2107,Z2107⟩,Z2977,Z3847⟩⟩,⟨⟨⟨Z141,(R (R Z4243 u20 20) u84 84),Z141,Z141⟩,⟨Z1303,Z5421,Z1303,Z1303⟩,⟨Z2339,(R (R Z7605 u40 40) u104 104),Z2339,Z2339⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1501,(R Z6187 u82 82),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z7743 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨(R u79 Z660 79),(R (R Z5036 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z6858,Z1822,Z1822⟩,(R u113 Z2743 113),Z3688⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5229 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2144,(R (R Z7228 u82 82) u98 98),Z2144,Z2144⟩,(R (R Z3017 u106 106) u124 124),Z3879⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4404,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5577,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u38 Z2357 38),(R Z7647 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z482,(R (R Z4770 u20 20) u84 84),Z482,Z482⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6471,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7767 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1868 u98 98),(R (R Z7061 u40 40) u104 104),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u127 Z2847 127),Z3733⟩,⟨⟨Z1129,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2218,(R (R Z7254 u82 82) u98 98),Z2218,Z2218⟩,Z3084,Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23288 ok23288)
