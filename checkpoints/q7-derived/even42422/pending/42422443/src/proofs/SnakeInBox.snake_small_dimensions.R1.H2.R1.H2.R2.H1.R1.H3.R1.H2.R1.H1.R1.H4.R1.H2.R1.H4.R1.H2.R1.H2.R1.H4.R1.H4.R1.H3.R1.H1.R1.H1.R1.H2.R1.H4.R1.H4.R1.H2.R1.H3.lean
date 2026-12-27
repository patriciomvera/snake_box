import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s24452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008901983371526190) (lf 57349) (lf 57349)) (node (lf 16174817455) (lf 135805658841096) (lf 16174817455) (lf 16174817455)) (node (lf 14967038163) (lf 1062934181703188506) (lf 14967038163) (lf 14967038163)) (lf 139105067049149)) (node (node (lf 7748434236364146507923) (lf 1144037459983581280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 103358119641096) (lf 12416524441) (lf 12416524441)) (lf 9371954918371161194702) (lf 3162371)) (node (node (lf 33537050976269) (lf 8855247890182446678046) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341855) (lf 990900775847247880) (lf 8523341855) (lf 8523341855)) (lf 8120999977) (lf 3178821)) (node (node (lf 125906229469349) (lf 8855301948771138011194) (lf 125906229469349) (lf 125906229469349)) (node (lf 745539) (lf 846758097832804366) (lf 745539) (lf 745539)) (lf 140753663541484) (lf 1143997877564981272))) (node (node (node (lf 1138823) (lf 1080962875944468532) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 16576544782) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 891802891542118436) (lf 16711852185) (lf 16711852185)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 1144052853146370172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 120952453185544) (lf 1548349) (lf 1548349)) (lf 1843423) (lf 3260685)) (node (node (lf 52228882915343) (lf 8855464068462118993960) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581247) (lf 1153043558988234760) (lf 1581247) (lf 1581247)) (lf 68727060930605) (lf 3359063)) (node (node (lf 15503515811) (lf 9372062987713613070400) (lf 15503515811) (lf 15503515811)) (node (lf 14832738501) (lf 108857020432398) (lf 14832738501) (lf 14832738501)) (lf 8389566517) (lf 756691608145297438))) (node (node (node (lf 4630618117) (lf 963875882702389312) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 103359462211635) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 8781641074365243818044) (lf 14967070931) (lf 14967070931)) (lf 2105473)) (node (node (lf 10330428896601853558792) (lf 8855211860285916020764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661785629) (lf 882790193923571720) (lf 33538661785629) (lf 33538661785629)) (lf 130307497681061) (lf 3195163)) (node (node (lf 12953313433) (lf 9298023798844391161900) (lf 12953313433) (lf 12953313433)) (node (lf 1859779) (lf 84667764260876) (lf 1859779) (lf 1859779)) (lf 9298240007368015970476) (lf 3211631)) (node (node (lf 1342104577880981538) (lf 9150621013826612281444) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040845519) (lf 7231862348601457147924) (lf 16040845519) (lf 16040845519)) (lf 974935) (lf 837761898996252712))) (node (node (node (lf 147337511018500) (lf 1117009265149542484) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515577) (lf 129749620490291) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 1071965570347958342) (lf 139103053717661) (lf 139103053717661)) (lf 70926889394241)) (node (node (lf 10404369013426501148690) (lf 9298113862040845713436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100905971869) (lf 882808885621522440) (lf 139100905971869) (lf 139100905971869)) (lf 1108012517094375590) (lf 3375413)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 990899676335603724) (lf 963883583311200390) (lf 963883583311200390)) (lf 9372026984762365821102) (lf 3309953)) (node (node (lf 12684992677) (lf 98417296834568) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785941) (lf 8781641052375011262484) (lf 121510330785941) (lf 121510330785941)) (lf 17114816747) (lf 954857688331354156)))) (node (node (node (node (lf 155655) (lf 1080959575597277230) (lf 155655) (lf 155655)) (node (lf 1974445) (lf 107764152565772) (lf 1974445) (lf 1974445)) (node (lf 14430036119) (lf 8707854079378573721626) (lf 14430036119) (lf 14430036119)) (lf 141304224653501)) (node (node (lf 46732801155093) (lf 1144039659006836836) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 120952453169160) (lf 1531963) (lf 1531963)) (lf 9371954918370892693662) (lf 3318163)) (node (node (lf 10537361557) (lf 9298167906335885885470) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 1153030364848504840) (lf 12819325087) (lf 12819325087)) (lf 925737) (lf 3457353)) (node (node (lf 6641602578041397330052) (lf 8855392024062220468288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695949) (lf 882790193923571726) (lf 1695949) (lf 1695949)) (lf 2007219) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 1144013270727770164) (lf 1335435) (lf 1335435)) (node (lf 93089501971846011145191444) (lf 1112496870032703508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1117015867253227672) (lf 1071946878650286116) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304358985951)) (node (node (lf 2080579607) (lf 8855446045267516456984) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 693635708220506120) (lf 68723839311931) (lf 68723839311931)) (lf 17248821469) (lf 3211535)) (node (node (lf 12819095707) (lf 9150666016837537234984) (lf 12819095707) (lf 12819095707)) (node (lf 17248559293) (lf 103358119657484) (lf 17248559293) (lf 17248559293)) (lf 13429788191944845590572) (lf 3195229)) (node (node (lf 8486285992611741450374) (lf 9372081013107238862932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 129749620490254) (lf 5436465223) (lf 5436465223)) (lf 16712114405) (lf 864777999202385950))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 11074183301) (lf 11074183301)) (node (lf 1515699) (lf 1062952878165819452) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 999906875724660804) (lf 16846119067) (lf 16846119067)) (lf 70927023841345)) (node (node (lf 1253527) (lf 8264952078723155656732) (lf 1253527) (lf 1253527)) (node (lf 95507501207548606221221916) (lf 999883785980035080) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 130307497435301) (lf 3326235)) (node (node (lf 1286297) (lf 9298167914032467279916) (lf 1286297) (lf 1286297)) (node (lf 11953940565910645915652) (lf 1153006175592333324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110621361578709332567834702) (lf 3342703)) (node (node (lf 1342130966965370914) (lf 9298276037806919712880) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430150867) (lf 846758099175309332) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 1008898684836642856))) (node (node (node (lf 1216014782356905990) (lf 1026938372113596502) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120639541) (lf 130849266335795) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 1071977664975962192) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926084087873)) (node (node (lf 6862900449933387776138) (lf 9371954881531346681884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697948) (lf 999902477677985800) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 843877) (lf 3359031)) (node (node (lf 55528357437477) (lf 8855301945472603127860) (lf 55528357437477) (lf 55528357437477)) (node (lf 581701) (lf 108857020432396) (lf 581701) (lf 581701)) (lf 62129856946257) (lf 756688309610414104)) (node (node (lf 129754989961380) (lf 135802839924744) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832803989) (lf 738675006653104154) (lf 14832803989) (lf 14832803989)) (lf 9372081034554964132026) (lf 1035922481624170540)))) (node (node (node (node (lf 548883) (lf 1135002771931029550) (lf 548883) (lf 548883)) (node (lf 1080969475363537064) (lf 7986610188) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 15101255893) (lf 846766895268331556) (lf 15101255893) (lf 15101255893)) (lf 139104664395965)) (node (node (lf 83418980840616371454885892) (lf 1144040758518464614) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001528627387) (lf 140746078388232) (lf 138001528627387) (lf 138001528627387)) (lf 70925010329693) (lf 3514795)) (node (node (lf 121506572230805) (lf 8855301938875533361192) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 130849266335752) (lf 17114325151) (lf 17114325151)) (lf 893035) (lf 3244363)) (node (node (lf 8412526040113556504708) (lf 8855446067257749012544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 882808885621522446) (lf 1794255) (lf 1794255)) (lf 2056403) (lf 864776894858919964))) (node (node (node (lf 7158066364012550996100) (lf 963872584167505978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 1112518860265586708) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 8707746011679214305340) (lf 1794139) (lf 1794139)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 8412471988117571960860) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 891794094777597960) (lf 33539064438813) (lf 33539064438813)) (lf 15772475619) (lf 3326223)) (node (node (lf 122606218076311) (lf 7084360466799689891884) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105537) (lf 846758097832804364) (lf 2105537) (lf 2105537)) (lf 132507057823917) (lf 3277151)) (node (node (lf 10920724715757726105608) (lf 9150612004428334268512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6375989319) (lf 6936669407425293664276) (lf 6375989319) (lf 6375989319)) (lf 16980549845) (lf 1080950781316562974))) (node (node (node (lf 1006706695) (lf 1135012668542779456) (lf 1006706695) (lf 1006706695)) (node (lf 1564851) (lf 135802840023108) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 8191345268403510935620) (lf 53332555767837) (lf 53332555767837)) (lf 70927023743073)) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 846766893925957640) (lf 139100906021045) (lf 139100906021045)) (lf 1062975421309026468) (lf 3375401)) (node (node (lf 1843357) (lf 9372026947921477763116) (lf 1843357) (lf 1843357)) (node (lf 1026932878448541828) (lf 90165322481676) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192058031) (lf 3539315)) (node (node (lf 7315234853) (lf 12013461512) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 8781532965983954173972) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664) (lf 1080956277062393896))) (node (node (node (lf 1204243) (lf 1135024763170685014) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 140749501890640) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034719) (lf 1153043558988234832) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002337)) (node (node (lf 8043618172539877081226) (lf 9150620974244193681436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 891820483057057800) (lf 1564735) (lf 1564735)) (lf 7584145449) (lf 3309885)) (node (node (lf 88255274414894044227608610) (lf 9150593965840568942644) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581641) (lf 130849266335756) (lf 581641) (lf 581641)) (lf 8657969261) (lf 954846693215076376)) (node (node (lf 7449468943) (lf 7986610184) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 8707709964190497603610) (lf 134705007206597) (lf 134705007206597)) (lf 70926889492541) (lf 1116987273641484332)))) (node (node (node (node (lf 1138821) (lf 963869285632622644) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 98417296834574) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 8117450188125295378468) (lf 15101255833) (lf 15101255833)) (lf 9445872513900345000124)) (node (node (lf 117110136348821) (lf 1144046256076603504) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261234) (lf 103358119657480) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15101321437) (lf 3227913)) (node (node (lf 14832607389) (lf 9150593959243499175976) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865320508) (lf 1071977664975962120) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16846266603) (lf 3178833)) (node (node (lf 6912548903) (lf 9150666030031676768320) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 107757508788238) (lf 1925339) (lf 1925339)) (lf 1728691) (lf 1080949679992627228))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460757) (lf 135800021450778) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967087323) (lf 1062952873400860732) (lf 14967087323) (lf 14967087323)) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 6641602571436743295004) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 1062930883167813640) (lf 68723839311925) (lf 68723839311925)) (lf 7315693637) (lf 3424537)) (node (node (lf 1302685) (lf 9297996777246626889772) (lf 1302685) (lf 1302685)) (node (lf 811075) (lf 1071938082556772364) (lf 811075) (lf 811075)) (lf 139104127590573) (lf 3195245)) (node (node (lf 3959808045) (lf 9298276029010826690656) (lf 3959808045) (lf 3959808045)) (node (lf 6375989263) (lf 8191048004439824875540) (lf 6375989263) (lf 6375989263)) (lf 16443416757) (lf 1144001176099864606))) (node (node (node (lf 2751668233) (lf 1008922874092453972) (lf 2751668233) (lf 2751668233)) (node (lf 1564823) (lf 120958292295760) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 9445804930211334963268) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889590881)) (node (node (lf 10404224882845128286226) (lf 8855301932278463594524) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472885) (lf 990882084149297160) (lf 139101174472885) (lf 139101174472885)) (lf 131407143526599) (lf 3260715)) (node (node (lf 1843393) (lf 8855446057362144362542) (lf 1843393) (lf 1843393)) (node (lf 6912925767) (lf 103359462211596) (lf 6912925767) (lf 6912925767)) (lf 140203773452463) (lf 3219847)) (node (node (lf 33538124849165) (lf 98416222961672) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 1062930883168305172) (lf 51132995510293) (lf 51132995510293)) (lf 17114833147) (lf 810742500255236140))) (node (node (node (lf 10403094675) (lf 1080987065200279648) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 939622408) (lf 12416622745) (lf 12416622745)) (lf 105785658228184424664121374) (lf 9482770506747171700928)) (node (node (lf 51129237069845) (lf 9298275991627431346204) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 1062957271447273480) (lf 8523358271) (lf 8523358271)) (lf 8121098341) (lf 3440961)) (node (node (lf 99517145063587) (lf 9150666023434607001652) (lf 99517145063587) (lf 99517145063587)) (node (lf 663561) (lf 1153042459476590604) (lf 663561) (lf 663561)) (lf 141303419363565) (lf 1035911486507892760)) (node (node (lf 1433773) (lf 129754385448968) (lf 1433773) (lf 1433773)) (node (lf 1761367) (lf 8781532969282489057306) (lf 1761367) (lf 1761367)) (lf 141304224768237) (lf 810743599766863918))))) (node (node (node (node (node (lf 155653) (lf 1008901980485607470) (lf 155653) (lf 155653)) (node (lf 1417385) (lf 140749501890568) (lf 1417385) (lf 1417385)) (node (lf 14430134471) (lf 1071941381092147226) (lf 14430134471) (lf 14430134471)) (lf 141304224719085)) (node (node (lf 1220629) (lf 1080989264223535204) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 107756703023112) (lf 16711622825) (lf 16711622825)) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 51129237020685) (lf 9298023791147809767454) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575611) (lf 999907975236206600) (lf 12953575611) (lf 12953575611)) (lf 827433) (lf 3260741)) (node (node (lf 125905424130181) (lf 9298023806540972556346) (lf 125905424130181) (lf 125905424130181)) (node (lf 876611) (lf 882786895388639246) (lf 876611) (lf 876611)) (lf 111830139851395718072385586) (lf 711654507528044572))) (node (node (node (lf 1204359) (lf 1080962874132160564) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 120958292295694) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 990882084149657636) (lf 16711950489) (lf 16711950489)) (lf 70927023726687)) (node (node (lf 7822230220957683957892) (lf 6346382606463792283672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 122052099031048) (lf 35738222026805) (lf 35738222026805)) (lf 17248821471) (lf 3293453)) (node (node (lf 52228882882575) (lf 9150611973642008690728) (lf 52228882882575) (lf 52228882882575)) (node (lf 17248559295) (lf 1071986461069115400) (lf 17248559295) (lf 17248559295)) (lf 13429788193594314408036) (lf 3408215)) (node (node (lf 11745419399) (lf 9372081002112122585152) (lf 11745419399) (lf 11745419399)) (node (lf 15906480325) (lf 999907975236206606) (lf 15906480325) (lf 15906480325)) (lf 7852564533) (lf 774706006654812190))) (node (node (node (lf 2483200005) (lf 1008911878976176192) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 103366106153020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 891820483728162884) (lf 16846151899) (lf 16846151899)) (lf 70927023841401)) (node (node (lf 1261038683667218440) (lf 9297933718055750565916) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570810925) (lf 891797393312530440) (lf 68723570810925) (lf 68723570810925)) (lf 125909316706469) (lf 3244315)) (node (node (lf 15100797081) (lf 9371810775139363586092) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 990876586591076364) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140) (lf 3260783)) (node (node (lf 1342130966160048162) (lf 9150666049822886068324) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1513271053890756686) (lf 738671708118220820) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2040055) (lf 864783496760524840))) (node (node (node (lf 147337511141389) (lf 1135023663659057236) (lf 147337511141389) (lf 147337511141389)) (node (lf 4362543157) (lf 129754385449040) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 1153030364848586822) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926621089889)) (node (node (lf 102814874558611) (lf 8855446047466539712540) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100905906333) (lf 891816085010481160) (lf 139100905906333) (lf 139100905906333)) (lf 1108016365720617126) (lf 3391797)) (node (node (lf 15235063971) (lf 8855274923874838855732) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 999906875724562444) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1974385) (lf 131950724382787)) (node (node (lf 15906218149) (lf 135800692178952) (lf 15906218149) (lf 15906218149)) (node (lf 117112149942421) (lf 9445723839029763080212) (lf 117112149942421) (lf 117112149942421)) (lf 17114816731) (lf 1008900883859898412)))) (node (node (node (node (lf 286727) (lf 1116988374428614702) (lf 286727) (lf 286727)) (node (lf 1581225) (lf 135802839924748) (lf 1581225) (lf 1581225)) (node (lf 122609976631495) (lf 8781641055673546145818) (lf 122609976631495) (lf 122609976631495)) (lf 141304224522429)) (node (node (lf 46732801187861) (lf 1080990363735162982) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124059) (lf 122052099014664) (lf 4094124059) (lf 4094124059)) (lf 9371950412022486253726) (lf 3326211)) (node (node (lf 12684861595) (lf 9372026940224896368670) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 120952453726216) (lf 17114325179) (lf 17114325179)) (lf 991273) (lf 3539273)) (node (node (lf 8412526040113757855906) (lf 9298113881832055013440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 84667764260878) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 774704902311346204))) (node (node (node (lf 1597579) (lf 1144013269854871604) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337380) (lf 98416223453204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136353804877976) (lf 1153011673150914596) (lf 136353804877976) (lf 136353804877976)) (lf 141304358887647)) (node (node (lf 5838675991) (lf 9150593950447406153752) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 738671705165299720) (lf 33539064504365) (lf 33539064504365)) (lf 2105569) (lf 3244303)) (node (node (lf 14966579355) (lf 9372026945722454507560) (lf 14966579355) (lf 14966579355)) (node (lf 17248559293) (lf 5368823820) (lf 17248559293) (lf 17248559293)) (lf 13429788193594314358828) (lf 3277149)) (node (node (lf 1384489) (lf 9150666042126304673878) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 130849266335758) (lf 6376005711) (lf 6376005711)) (lf 16712114389) (lf 954849991749959710))) (node (node (node (lf 13221666949) (lf 1080969473014235200) (lf 13221666949) (lf 13221666949)) (node (lf 1564857) (lf 107757508788275) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 1062957271447371844) (lf 1810525) (lf 1810525)) (lf 70927023808625)) (node (node (lf 12416393365) (lf 8855247889082935050268) (lf 12416393365) (lf 12416393365)) (node (lf 95509714830349899516968988) (lf 1062934181702746120) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 134705543946405) (lf 3227941)) (node (node (lf 12953297049) (lf 9371954890327439704108) (lf 12953297049) (lf 12953297049)) (node (lf 125908377182341) (lf 846766893925957644) (lf 125908377182341) (lf 125908377182341)) (lf 110620845065368920025317422) (lf 3482023)) (node (node (lf 1417261) (lf 9372063014101892137072) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8117414150532183326740) (lf 14698586323) (lf 14698586323)) (lf 2039929) (lf 1026913083346157608))) (node (node (node (lf 1216014783430647814) (lf 1035945571368353878) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362543145) (lf 130853897093200) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 1153042459476590672) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 116061638510497148659695712)) (node (node (lf 8043492070650799079562) (lf 8855464061865049227292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401632412) (lf 1062952873400696840) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6913040425) (lf 3506487)) (node (node (lf 55528894308389) (lf 9298023803242437673012) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 120952453726220) (lf 4765294601) (lf 4765294601)) (lf 8657969263) (lf 774702708119928856)) (node (node (lf 1433647) (lf 108863664209928) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 7231970438291049119770) (lf 16443416773) (lf 16443416773)) (lf 2072701) (lf 1080958477897957420)))) (node (node (node (node (lf 548899) (lf 1144009971319988270) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 16576544780) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 8117414159328276348964) (lf 16711868629) (lf 16711868629)) (lf 139104127525053)) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393243) (lf 81365202747400) (lf 138001394393243) (lf 138001394393243)) (lf 70925010329681) (lf 3547567)) (node (node (lf 121508719730843) (lf 8855401018067335692328) (lf 121508719730843) (lf 121508719730843)) (node (lf 9371810785588751483038) (lf 140746078945288) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 909419) (lf 3260747)) (node (node (lf 8412526040113757855876) (lf 9150593972437638709312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 103359462211598) (lf 1925327) (lf 1925327)) (lf 2056371) (lf 1008892087766876188))) (node (node (node (lf 1089541) (lf 1008908580441292858) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 84667764465690) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 891816085681651772) (lf 6376104027) (lf 6376104027)) (lf 140204578824383)) (node (node (lf 14429708439) (lf 8486258964412544385052) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860077) (lf 81369229328392) (lf 68723570860077) (lf 68723570860077)) (lf 15504007331) (lf 3227925)) (node (node (lf 122608365592731) (lf 8264952087519248678956) (lf 122608365592731) (lf 122608365592731)) (node (lf 565315) (lf 882786895388639244) (lf 565315) (lf 565315)) (lf 139104396091597) (lf 3318163)) (node (node (lf 11342766245) (lf 9150666047623862812768) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 7231817312605183361044) (lf 7449731143) (lf 7449731143)) (lf 16980549813) (lf 1080950779504255006))) (node (node (node (lf 4764852231) (lf 1144019867797536832) (lf 4764852231) (lf 4764852231)) (node (lf 1466535) (lf 1112510067393658948) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 9445723865418042146884) (lf 68725718556701) (lf 68725718556701)) (lf 70927023743041)) (node (node (lf 32437673631771) (lf 7822257242551085383708) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 882795691481792520) (lf 139100906021021) (lf 139100906021021)) (lf 1099004218327990436) (lf 3162411)) (node (node (lf 15101075613) (lf 9298276000423524368428) (lf 15101075613) (lf 15101075613)) (node (lf 1026937276495052932) (lf 1071946878649925644) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203907735727) (lf 3252619)) (node (node (lf 4094009357) (lf 12012584968) (lf 4094009357) (lf 4094009357)) (node (lf 14698569875) (lf 891794095449096212) (lf 14698569875) (lf 14698569875)) (lf 8523849851) (lf 1116985075893731368))) (node (node (node (lf 1812111379) (lf 1144031962425442390) (lf 1812111379) (lf 1812111379)) (node (lf 8120639513) (lf 1062970470351863900) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 1071986461069115472) (lf 69825498701911) (lf 69825498701911)) (lf 141304358772929)) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 107757508788232) (lf 4362592315) (lf 4362592315)) (lf 991335) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 9298167918430513791028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 663621) (lf 140746078945292) (lf 663621) (lf 663621)) (lf 7584194641) (lf 963853892469833752)) (node (node (lf 16040452263) (lf 16576544776) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 8781496940485470027802) (lf 121510330671253) (lf 121510330671253)) (lf 70926889361469) (lf 1135001673426501676)))) (node (node (node (node (lf 1204357) (lf 1008905281906409524) (lf 1204357) (lf 1204357)) (node (lf 417811) (lf 5369126926) (lf 417811) (lf 417811)) (node (lf 16711868569) (lf 8191237164420267802660) (lf 16711868569) (lf 16711868569)) (lf 9445872513899808129212)) (node (node (lf 6641530511650192507012) (lf 1144046255204073539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 107756703039496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 141302345490653) (lf 3178765)) (node (node (lf 121508719730837) (lf 9298167911833444024360) (lf 121508719730837) (lf 121508719730837)) (node (lf 1441222253865320504) (lf 1153042459476590600) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16040943843) (lf 3211601)) (node (node (lf 6912598055) (lf 9298239982621621616704) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 990899676335603726) (lf 1794187) (lf 1794187)) (lf 9224480056518695862450) (lf 1116978478823964700))) (node (node (node (lf 4630585349) (lf 1135009370007896122) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 1062947928685772826) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853203) (lf 1071960072789819452) (lf 14832853203) (lf 14832853203)) (lf 9445881521099733975230)) (node (node (lf 13745439023113) (lf 6862963500321660567580) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221912093) (lf 1071938082556772360) (lf 35738221912093) (lf 35738221912093)) (lf 7315693605) (lf 3473689)) (node (node (lf 12953313437) (lf 8265006130714777223212) (lf 12953313437) (lf 12953313437)) (node (lf 1614019) (lf 1153002877057400844) (lf 1614019) (lf 1614019)) (lf 9298240007368016167116) (lf 3260781)) (node (node (lf 7181131821) (lf 9372063005305799114848) (lf 7181131821) (lf 7181131821)) (node (lf 7449731087) (lf 8781343814799604269076) (lf 7449731087) (lf 7449731087)) (lf 991351) (lf 774711504212951080))) (node (node (node (lf 9740061028098481635332) (lf 1026937272601968724) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023615) (lf 135804450734160) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 990900775847329862) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889590849)) (node (node (lf 10404368998033204142098) (lf 9150449837458353291292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472877) (lf 999889283538255880) (lf 139101174472877) (lf 139101174472877)) (lf 131407143297191) (lf 3309867)) (node (node (lf 1008911880251736216) (lf 9150593962542034059310) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98531217821735768159698950) (lf 990895278289027084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773255855) (lf 3416479)) (node (node (lf 59926403915789) (lf 81371846574088) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804051) (lf 1071938082557263892) (lf 14832804051) (lf 14832804051)) (lf 16980599019) (lf 837764098019508268))) (node (node (node (lf 14161191059) (lf 1080987063388209219) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 81365202731016) (lf 16711622837) (lf 16711622837)) (lf 123710025195735) (lf 9482770506746634698944)) (node (node (lf 33537051025421) (lf 9372062967922403770396) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 1071964470836232200) (lf 4228341807) (lf 4228341807)) (lf 925797) (lf 3506497)) (node (node (lf 125905424130211) (lf 9298239976024551850036) (lf 125905424130211) (lf 125905424130211)) (node (lf 1477224662940811272) (lf 1071978764487606284) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 16175194349) (lf 1080947482781679640)) (node (node (lf 12953444521) (lf 135805524606984) (lf 12953444521) (lf 12953444521)) (node (lf 12618104422856248672278) (lf 891797393983979546) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224768189) (lf 864786790463569966))))) (node (node (node (node (node (lf 286725) (lf 1035923581135798318) (lf 286725) (lf 286725)) (node (lf 1581229) (lf 12012601356) (lf 1581229) (lf 1581229)) (node (lf 14967038151) (lf 1153006175592775706) (lf 14967038151) (lf 14967038151)) (lf 141304224719037)) (node (node (lf 29139004497941) (lf 1117018061242564708) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 108856348868616) (lf 16711622809) (lf 16711622809)) (lf 9371954918371161194654) (lf 3227907)) (node (node (lf 51131384569877) (lf 8855446048566051340318) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114341567) (lf 1062958370958917640) (lf 17114341567) (lf 17114341567)) (lf 991345) (lf 3342661)) (node (node (lf 125906229502117) (lf 8855446063959214129210) (lf 125906229502117) (lf 125906229502117)) (node (lf 876635) (lf 81369229328398) (lf 876635) (lf 876635)) (lf 2056437) (lf 756690508633669660))) (node (node (node (lf 1335431) (lf 1116991672963498036) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 129754385448974) (lf 1482805) (lf 1482805)) (node (lf 136354475983060) (lf 999889283538616356) (lf 136354475983060) (lf 136354475983060)) (lf 115457138711704186634616894)) (node (node (lf 7822230220957885309060) (lf 8855139800492854706200) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026797) (lf 129749619949576) (lf 35738222026797) (lf 35738222026797)) (lf 17248821469) (lf 3326221)) (node (node (lf 52231030431759) (lf 8855473075661373751336) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953559225) (lf 1153051255569743880) (lf 12953559225) (lf 12953559225)) (lf 13429734148749317144620) (lf 3490135)) (node (node (lf 15503581351) (lf 9298239993616737894484) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 120952453726222) (lf 15906611405) (lf 15906611405)) (lf 7852433461) (lf 774706001822973982))) (node (node (node (lf 4630683653) (lf 1008911876090257472) (lf 4630683653) (lf 4630683653)) (node (lf 516153) (lf 103362079621180) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 8781541999571487998020) (lf 14967070875) (lf 14967070875)) (lf 70927023841393)) (node (node (lf 1261038683667202056) (lf 6862999529118679597084) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723570810909) (lf 84667764260872) (lf 68723570810909) (lf 68723570810909)) (lf 134706081079493) (lf 3277083)) (node (node (lf 1581215) (lf 8855446056262632734764) (lf 1581215) (lf 1581215)) (node (lf 6778691653) (lf 999883785980035084) (lf 6778691653) (lf 6778691653)) (lf 9298240007367613317292) (lf 3285391)) (node (node (lf 1342130966965370924) (lf 9372026978707803340900) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1728595) (lf 8117306064141126238228) (lf 1728595) (lf 1728595)) (lf 2089207) (lf 954855489308098600))) (node (node (node (lf 1206988891270258692) (lf 1144030862913814612) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3825639465) (lf 129750358917200) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 999920069864292432) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926621089857)) (node (node (lf 102815008776339) (lf 9150593952646429409308) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084401006900703232156) (lf 103359462211592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7584145509) (lf 3473717)) (node (node (lf 1351717) (lf 9297996781644673400884) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1062957271447273484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211053) (lf 702645114081869848)) (node (node (lf 15906349229) (lf 103366105989128) (lf 15906349229) (lf 15906349229)) (node (lf 14832804037) (lf 9445732846229017837588) (lf 14832804037) (lf 14832804037)) (lf 17114816699) (lf 1008900880973979692)))) (node (node (node (node (lf 548871) (lf 1116988373153112110) (lf 548871) (lf 548871)) (node (lf 1974441) (lf 5369126924) (lf 1974441) (lf 1974441)) (node (lf 118211661586583) (lf 7231970443788607258660) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527069)) (node (node (lf 46732801122309) (lf 1117019160754192486) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550665754) (lf 129749619933192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843297) (lf 3416479)) (node (node (lf 14832345243) (lf 8855274917277769089064) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 122052099571720) (lf 12819226783) (lf 12819226783)) (lf 1925227) (lf 3162443)) (node (node (lf 8412490009117514285188) (lf 9371900858127027437632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 882795691481792526) (lf 1925325) (lf 1925325)) (lf 2023603) (lf 837755301926486044))) (node (node (node (lf 1335443) (lf 864793392365174842) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 135799618797588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136354475983000) (lf 8781641061171104284708) (lf 136354475983000) (lf 136354475983000)) (lf 141304358887615)) (node (node (lf 10268893331) (lf 9298167903037351002136) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 846758097832804360) (lf 33539064504349) (lf 33539064504349)) (lf 6913040483) (lf 3260687)) (node (node (lf 14966579351) (lf 9372062974519473537064) (lf 14966579351) (lf 14966579351)) (node (lf 1581241) (lf 693635708220506124) (lf 1581241) (lf 1581241)) (lf 139104127639781) (lf 3293533)) (node (node (lf 2751782921) (lf 9372026971011221946454) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 140746078945294) (lf 7449747535) (lf 7449747535)) (lf 16712114357) (lf 1008893187278503966))) (node (node (node (lf 13221798021) (lf 1080969471201927232) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 107764152664132) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 1071964470836330564) (lf 68725987057755) (lf 68725987057755)) (lf 70927023808609)) (node (node (lf 1253525) (lf 9150395794262824747036) (lf 1253525) (lf 1253525)) (node (lf 106115557187765) (lf 1071941381091704840) (lf 106115557187765) (lf 106115557187765)) (lf 1099008066820260036) (lf 3309861)) (node (node (lf 15100780697) (lf 9150666019036560490540) (lf 15100780697) (lf 15100780697)) (node (lf 1026937276964839618) (lf 882795691481792524) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 110621361578709332567638062) (lf 3359091)) (node (node (lf 4094009381) (lf 9372081028500401651824) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 882786896194338836) (lf 14295916691) (lf 14295916691)) (lf 16712114361) (lf 1035920282600914984))) (node (node (node (lf 1216014783430770703) (lf 1080981567642140758) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362543129) (lf 130849870561360) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 1062971565098647632) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002361)) (node (node (lf 8043618172539944263818) (lf 9150611967044938924060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298010295745849426076) (lf 1071960072789655560) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8121098343) (lf 3506491)) (node (node (lf 55528894341157) (lf 8855392017465150701620) (lf 55528894341157) (lf 55528894341157)) (node (lf 663623) (lf 122052099571724) (lf 663623) (lf 663623)) (lf 7584211025) (lf 810731505138958360)) (node (node (lf 3154436111) (lf 135802974158856) (lf 3154436111) (lf 3154436111)) (node (lf 14295802005) (lf 846761397710192666) (lf 14295802005) (lf 14295802005)) (lf 68727732019293) (lf 1080958476085649452)))) (node (node (node (node (lf 9518817198302440767492) (lf 837768496066019380) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 434227) (lf 129754385448972) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 8781496945983028166692) (lf 14430150809) (lf 14430150809)) (lf 9445872513900345131228)) (node (node (lf 99516339658901) (lf 1135039056821846128) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610971) (lf 84664140283912) (lf 138001528610971) (lf 138001528610971)) (lf 70925010313297) (lf 3383707)) (node (node (lf 12684861589) (lf 9150548923247225389096) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 999920069864292360) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3293515)) (node (node (lf 1368103) (lf 9298167925027583557696) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 990895278289027086) (lf 1695883) (lf 1695883)) (lf 1859795) (lf 1035913685531148316))) (node (node (node (lf 872488965) (lf 1035930178205564986) (lf 872488965) (lf 872488965)) (node (lf 103915996881045) (lf 98416626106394) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 990895278289190972) (lf 6241869851) (lf 6241869851)) (lf 140203773386943)) (node (node (lf 14429642887) (lf 8855193845887406506012) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 990873288056143880) (lf 35738221977645) (lf 35738221977645)) (lf 8634112179769926238370) (lf 3375385)) (node (node (lf 999903581552459926) (lf 9297969755648862617644) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 81369229328396) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3375457)) (node (node (lf 12416524453) (lf 9298240000213807661152) (lf 12416524453) (lf 12416524453)) (node (lf 5302181903) (lf 693635711844433940) (lf 5302181903) (lf 5302181903)) (lf 16443547861) (lf 1116979578335592478))) (node (node (node (lf 13355901063) (lf 1144019866924638272) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 108863664291910) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 8781650085962545086532) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023611969)) (node (node (lf 50029859676187) (lf 9297996768450533867548) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557138605) (lf 891802890870751240) (lf 106115557138605) (lf 106115557138605)) (lf 1099008066820014244) (lf 3195179)) (node (node (lf 1581209) (lf 9372062976718496792620) (lf 1581209) (lf 1581209)) (node (lf 8412670172895966150788) (lf 882808885621522444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773485231) (lf 3449251)) (node (node (lf 7315365933) (lf 16575987720) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 990873288056635412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675) (lf 1134999474403246120))) (node (node (node (lf 1812127763) (lf 1026943869671735392) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 1062971569863491678) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 1153051255569743952) (lf 69825498701855) (lf 69825498701855)) (lf 141304224751857)) (node (node (lf 15944730714125) (lf 9298239962830412316700) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 990899676335603720) (lf 4362592303) (lf 4362592303)) (lf 8121016361) (lf 3375425)) (node (node (lf 88255274414894044026257412) (lf 9371954894725486215220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436383241) (lf 999920069864292364) (lf 5436383241) (lf 5436383241)) (lf 70926084186193) (lf 1008889888743620632)) (node (node (lf 16040583343) (lf 120958292295688) (lf 16040583343) (lf 16040583343)) (node (lf 134704470204565) (lf 882790194729222170) (lf 134704470204565) (lf 134704470204565)) (lf 68727329366109) (lf 1144008872681259052)))) (node (node (node (node (lf 1335429) (lf 1026919680415924276) (lf 1335429) (lf 1335429)) (node (lf 1482931) (lf 12013142030) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 8707745998485074772004) (lf 16711950549) (lf 16711950549)) (lf 9335178535360133824700)) (node (node (lf 7822122132367603810436) (lf 1135043454868357240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126003273486450842) (lf 108856348885000) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15101321437) (lf 3195149)) (node (node (lf 990895282651873428) (lf 9371954888128416448552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441222253865304120) (lf 1062971565098647560) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 16846282987) (lf 3293521)) (node (node (lf 15503532199) (lf 9372026958916594040896) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 999906875724562446) (lf 1925259) (lf 1925259)) (lf 2007157) (lf 1134992876326379548))) (node (node (node (lf 1409392645) (lf 1144016569262653498) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 98417297195044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 1153024867290447932) (lf 16846135515) (lf 16846135515)) (lf 9445881518900173848766)) (node (node (lf 31337759285257) (lf 7084324429206577840156) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 738675003700232200) (lf 68723839311917) (lf 68723839311917)) (lf 6778560549) (lf 3490073)) (node (node (lf 15100797085) (lf 8855301941074556616748) (lf 15100797085) (lf 15100797085)) (node (lf 1630403) (lf 846761396367736844) (lf 1630403) (lf 1630403)) (lf 9298240007368016167084) (lf 3309933)) (node (node (lf 3959808035) (lf 9372081019704308629600) (lf 3959808035) (lf 3959808035)) (node (lf 14966972615) (lf 9445426601454356086804) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 783718703467708456))) (node (node (node (lf 1269899) (lf 1035944471856726100) (lf 1269899) (lf 1269899)) (node (lf 1368215) (lf 122057803939920) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 999907975236288582) (lf 139103322218709) (lf 139103322218709)) (lf 70926889525345)) (node (node (lf 10404369013426501156891) (lf 9371810766343270563868) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 1062939679260966920) (lf 139101174472861) (lf 139101174472861)) (lf 1108016365720846534) (lf 3326251)) (node (node (lf 2617548835) (lf 9372026949020989390894) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044231) (lf 1071960072789655564) (lf 127008023044231) (lf 127008023044231)) (lf 9372026984762366017742) (lf 3359103)) (node (node (lf 59927477723149) (lf 98416625664008) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916741) (lf 1153002877057892372) (lf 14295916741) (lf 14295916741)) (lf 16980599003) (lf 864785695783780396))) (node (node (node (lf 10403111059) (lf 1117015862219309152) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 84664140267528) (lf 12953526425) (lf 12953526425)) (lf 140202833862815) (lf 9482770504547611443392)) (node (node (lf 51129237069837) (lf 9372080982320913285148) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 1153029265336860680) (lf 4228341791) (lf 4228341791)) (lf 7584129065) (lf 3522881)) (node (node (lf 125906229436579) (lf 9372026952319524274228) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 1153043558988234764) (lf 745551) (lf 745551)) (lf 17248952559) (lf 1116976279800709144)) (node (node (lf 1433769) (lf 130849266098184) (lf 1433769) (lf 1433769)) (node (lf 12618104419007622332438) (lf 990876586591518746) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067180253) (lf 954858787842981934))))) (node (node (node (node (node (lf 548869) (lf 1080959577409585198) (lf 548869) (lf 548869)) (node (lf 16174817453) (lf 98417296834572) (lf 16174817453) (lf 16174817453)) (node (lf 14967038103) (lf 8191345245313766752282) (lf 14967038103) (lf 14967038103)) (lf 141304224653533)) (node (node (lf 46731190542357) (lf 1135032459752079460) (lf 46731190542357) (lf 46731190542357)) (node (lf 9150449853405299277976) (lf 5368807432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9371954918371161129118) (lf 3293443)) (node (node (lf 51131384569869) (lf 9150593953745941037086) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325103) (lf 1071965570347876360) (lf 12819325103) (lf 12819325103)) (lf 8121098281) (lf 3162439)) (node (node (lf 125906229436549) (lf 9372026955618059157562) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246157188972610) (lf 1071938082556772366) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007267) (lf 756690503801831452))) (node (node (node (lf 1204363) (lf 1135006071473012788) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 140749501890574) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159665344664) (lf 1062939679261327396) (lf 123159665344664) (lf 123159665344664)) (lf 141304358985967)) (node (node (lf 1237015) (lf 9298023787849274884120) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 130849265795080) (lf 35738222026781) (lf 35738222026781)) (lf 1843421) (lf 3162383)) (node (node (lf 10671579287) (lf 9150620980841263448104) (lf 10671579287) (lf 10671579287)) (node (lf 1581245) (lf 1153052355081388040) (lf 1581245) (lf 1581245)) (lf 13429788193594314407980) (lf 3178845)) (node (node (lf 15503515783) (lf 9372026969911710318676) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 122052099571726) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 810734803673841694))) (node (node (node (lf 4630814725) (lf 1026926277485690944) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123072213014) (lf 135802303152188) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 990899676335702084) (lf 14698569883) (lf 14698569883)) (lf 70927023841377)) (node (node (lf 10268893333) (lf 7084360458003596869660) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 990876586591076360) (lf 68723570745373) (lf 68723570745373)) (lf 134706081079461) (lf 3293467)) (node (node (lf 1843359) (lf 9150593961442522431532) (lf 1843359) (lf 1843359)) (node (lf 5704818693) (lf 1071941381091704844) (lf 5704818693) (lf 5704818693)) (lf 1957999) (lf 3309935)) (node (node (lf 1342130966965354530) (lf 9150666050922397696102) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5839167571) (lf 8781388850795878055956) (lf 5839167571) (lf 5839167571)) (lf 2023655) (lf 963862688562855976))) (node (node (node (lf 25840603750407) (lf 1008923973604081750) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825639449) (lf 135805524607056) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344028) (lf 1062970465587003472) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926620958785)) (node (node (lf 120409073901723) (lf 9298167905236374257692) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808194401697964) (lf 990895278289027080) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8121016421) (lf 3506485)) (node (node (lf 29140078370853) (lf 8265006135112823734324) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1071964470836232204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 70926084202605) (lf 711652313336627224)) (node (node (lf 130304812884133) (lf 107764152565768) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482325) (lf 6936714446720102334490) (lf 16443482325) (lf 16443482325)) (lf 16846119099) (lf 1026915282369413164)))) (node (node (node (node (lf 286739) (lf 1135002772938129454) (lf 286739) (lf 286739)) (node (lf 1974465) (lf 12013142028) (lf 1974465) (lf 1974465)) (node (lf 122609976533143) (lf 7305757420083579682852) (lf 122609976533143) (lf 122609976533143)) (lf 139104664527037)) (node (node (lf 83418980732527781374738436) (lf 1135033559263707238) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559963) (lf 130849265778696) (lf 105016045559963) (lf 105016045559963)) (lf 53332690051153) (lf 3449251)) (node (node (lf 103914386186389) (lf 8265006128515753967656) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 129749620490248) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3195211)) (node (node (lf 8412526037914533249156) (lf 8412724209487914467392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 90165322481678) (lf 1679499) (lf 1679499)) (lf 2056419) (lf 864776899690758172))) (node (node (node (lf 1597587) (lf 954865384912748602) (lf 1597587) (lf 1597587)) (node (lf 93091568007182266614972436) (lf 1062947928283119636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136354475966616) (lf 882808886426894396) (lf 136354475966616) (lf 136354475966616)) (lf 141304358756543)) (node (node (lf 10268893319) (lf 9372026936926361485336) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 882786895388639240) (lf 68723570860085) (lf 68723570860085)) (lf 15504023779) (lf 3293455)) (node (node (lf 14966841503) (lf 6862999537914772619308) (lf 14966841503) (lf 14966841503)) (node (lf 17248559289) (lf 738671705165299724) (lf 17248559289) (lf 17248559289)) (lf 139104396091621) (lf 3342685)) (node (node (lf 2751766537) (lf 8855464099248444571744) (lf 2751766537) (lf 2751766537)) (node (lf 5436465167) (lf 6051225691885624573972) (lf 5436465167) (lf 5436465167)) (lf 16980549861) (lf 1035914785042776094))) (node (node (node (lf 1105927) (lf 1116998270033264704) (lf 1105927) (lf 1105927)) (node (lf 1515671) (lf 107760126132292) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1153029265336959044) (lf 68725987057749) (lf 68725987057749)) (lf 70927023808577)) (node (node (lf 1515673) (lf 9297969746852769595420) (lf 1515673) (lf 1515673)) (node (lf 139101174472891) (lf 1153006175592333320) (lf 139101174472891) (lf 139101174472891)) (lf 1099008066820260004) (lf 3326245)) (node (node (lf 1581213) (lf 9298239971626505338924) (lf 1581213) (lf 1581213)) (node (lf 954875284410613892) (lf 891802890870751244) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203907735783) (lf 3391859)) (node (node (lf 3020201997) (lf 9372081032898448162936) (lf 3020201997) (lf 3020201997)) (node (lf 14698602707) (lf 8117450179329202356244) (lf 14698602707) (lf 14698602707)) (lf 17249018041) (lf 1080956278874701864))) (node (node (node (lf 9961593105864873598982) (lf 1117010364661170262) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825541145) (lf 135805658841168) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1071978764487606352) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 8043618171440365453450) (lf 8855473069064303984668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808193998979228) (lf 1153024867290284040) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 925799) (lf 3522875)) (node (node (lf 88253503491431971867082756) (lf 8855446060660679245876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399625) (lf 129749620490252) (lf 5436399625) (lf 5436399625)) (lf 70926084202577) (lf 864774700667502616)) (node (node (lf 4228243471) (lf 12013142024) (lf 4228243471) (lf 4228243471)) (node (lf 16443416725) (lf 8117414153830718210074) (lf 16443416725) (lf 16443416725)) (lf 70926889492573) (lf 1116987274916986924)))) (node (node (node (node (lf 1106053) (lf 864790093830291508) (lf 1106053) (lf 1106053)) (node (lf 483379) (lf 98416625664014) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 882795692287361060) (lf 16711950551) (lf 16711950551)) (lf 9445872513900345131196)) (node (node (lf 117110136316053) (lf 1135039055815114819) (lf 117110136316053) (lf 117110136316053)) (node (lf 855787295844221082) (lf 90162369511432) (lf 855787295844221082) (lf 855787295844221082)) (lf 1585337444088922204) (lf 3211529)) (node (node (lf 14832345237) (lf 8855446054063609479208) (lf 14832345237) (lf 14832345237)) (node (lf 1441187619047702584) (lf 1062970465587003400) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726115) (lf 3342667)) (node (node (lf 3154452519) (lf 9371954901322555981888) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 891820483057057806) (lf 1794243) (lf 1794243)) (lf 1859763) (lf 1080949681804935196))) (node (node (node (lf 1409359877) (lf 1080966174479351866) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460773) (lf 84670381948954) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 999902477678149692) (lf 6376087579) (lf 6376087579)) (lf 9445881521099734106334)) (node (node (lf 7895918115861830975622) (lf 9150341751067296202780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977629) (lf 999880487445102600) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 3408153)) (node (node (lf 10671595673) (lf 7084387488397454164012) (lf 10671595673) (lf 10671595673)) (node (lf 680003) (lf 990873288056143884) (lf 680003) (lf 680003)) (lf 139104127590605) (lf 3178861)) (node (node (lf 101166412513444) (lf 9372026976508780085344) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862223) (lf 8117261028144852451348) (lf 7449862223) (lf 7449862223)) (lf 16443547829) (lf 1134993976845107230))) (node (node (node (lf 13356032135) (lf 963886877818667092) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 1062958375723958342) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 9445732872617296904260) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889590897)) (node (node (lf 50031738724379) (lf 8265006121918684200988) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557138589) (lf 90165322481672) (lf 106115557138589) (lf 106115557138589)) (lf 1892455) (lf 3244331)) (node (node (lf 1843353) (lf 9372080991117006307372) (lf 1843353) (lf 1843353)) (node (lf 1630279) (lf 891816085010481164) (lf 1630279) (lf 1630279)) (lf 140203773452495) (lf 3187075)) (node (node (lf 7315234829) (lf 12012601352) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 999880487445594132) (lf 1744981) (lf 1744981)) (lf 8255266875) (lf 1144006673658003496))) (node (node (node (lf 10134659219) (lf 1035951068926492768) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 1071986465699643500) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451359) (lf 8781650099156684619868) (lf 69825364451359) (lf 69825364451359)) (lf 141304224751809)) (node (node (lf 33537051025429) (lf 9372026939125384740892) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592287) (lf 999906875724562440) (lf 4362592287) (lf 4362592287)) (lf 843817) (lf 3408193)) (node (node (lf 88255274414894044227608580) (lf 9371972909123995729972) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 565257) (lf 1071977664975962124) (lf 565257) (lf 565257)) (lf 8657969233) (lf 1026904287253135384)) (node (node (lf 130854635823270) (lf 135804584968200) (lf 130854635823270) (lf 130854635823270)) (node (lf 9003002017000365523092) (lf 8117450182627737239578) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68726792364093) (lf 1144008871808360492)))) (node (node (node (node (lf 1597573) (lf 1035926879670681652) (lf 1597573) (lf 1597573)) (node (lf 1532083) (lf 7986610190) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 8781532974780047196196) (lf 15101239449) (lf 15101239449)) (lf 9445872510601273245884)) (node (node (lf 7822230220957885309074) (lf 1144050654123114616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 5368823816) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 17248821471) (lf 3244301)) (node (node (lf 1302559) (lf 8486529186987256873000) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 1071978764487606280) (lf 12953575613) (lf 12953575613)) (lf 1941613) (lf 3342673)) (node (node (lf 11745419427) (lf 9298276011418640646208) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478226382986) (lf 1071964470836232206) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389566565) (lf 1144000076588236828))) (node (node (node (lf 2483134469) (lf 954868683447631936) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 135800692539428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853147) (lf 8707854098070271393852) (lf 14832853147) (lf 14832853147)) (lf 9408965512754617893054)) (node (node (lf 1261038683667218452) (lf 7822194192156302082076) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311901) (lf 846761396367736840) (lf 68723839311901) (lf 68723839311901)) (lf 130307497681093) (lf 3162395)) (node (node (lf 1302681) (lf 9150449846254446313516) (lf 1302681) (lf 1302681)) (node (lf 1728707) (lf 882790193923571724) (lf 1728707) (lf 1728707)) (lf 8855504637150434525356) (lf 3342701)) (node (node (lf 7181131823) (lf 8855473108646722584676) (lf 7181131823) (lf 7181131823)) (node (lf 16040714439) (lf 6936714443421567451156) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 810740301231980584))) (node (node (node (lf 147336437276676) (lf 1080980468130512980) (lf 147336437276676) (lf 147336437276676)) (node (lf 9076653869361316282518) (lf 135804584968272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 1062958370958999622) (lf 139103322218653) (lf 139103322218653)) (lf 70926889525313)) (node (node (lf 10404369013426366930962) (lf 8855392004271011168284) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 1071946878649925640) (lf 139100905971885) (lf 139100905971885)) (lf 1108016365720846502) (lf 3457325)) (node (node (lf 303139) (lf 7084387492795500675124) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 107757508788236) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 11068532865973856010252) (lf 135800021008392) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14295916693) (lf 8191345242015231868948) (lf 14295916693) (lf 14295916693)) (lf 16980598971) (lf 864785690951942188))) (node (node (node (lf 14161240211) (lf 1135030260728823904) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 90162369495048) (lf 16711688377) (lf 16711688377)) (lf 140202699579551) (lf 9482761497348356702400)) (node (node (lf 51131384569883) (lf 6641584558137745408030) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 108857020432392) (lf 4228243487) (lf 4228243487)) (lf 991333) (lf 3547567)) (node (node (lf 99517413531813) (lf 8265006138411358617658) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 693635708220506126) (lf 876623) (lf 876623)) (lf 17248952557) (lf 1134990678310223896)) (node (node (lf 1581231) (lf 130853897093128) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248573974) (lf 999883785980477466) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105067180221) (lf 963865987097739310))))))
set_option maxRecDepth 524288 in
private def p24452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfee1fd81348e4b00641c7802b069e009c2e185d104f60a14050824f0496017433486550e4a02a43b587ab19922192392c4f70e491dae02e80a901121dac3dc80590f5f04d455783fb880a0fea3b5c5d90c7218ec23f87b109ee153c3d746eb804e0064050839b071e017465f846301521bac3de80890ed621443db8655026a11fc45047bd90c6198441f46eb904e198440b441b833616a42d6841b0aa3140c40e441b805216b400c85a9031e16ac2d3819b07360e3c01386eb082e106c23180a1197215443d0c50310b515462a8816b0eee221c044876b889e016455a45518aa2140c3bb47238052008431c863b0aa6153c2038cce8dd716a42d385850b86066c43488710dd6219c330865d0c8e21044368873060a13ac31c854f10d51bae2d4886902d616ac42b80290b5a00640c78027084602843b985518112016455543598336098413f82850aa20d6420988410ee61c8c02c82f30546173667280c286b3066c2a8828504fe0984125824900ba0d643b88857107e105c42c80590cc2195443188650186176435c829f0d1e20bc37c82f305460c5a2a8c27b050a09fc130824b0492170c02e876d102e206420b881b00b219a433086551042209c41480c30bb21ad414f86390d2a20542a9854f0dd2085c17987f9103e065c26ac5bf048d0d66013801904f60a14050819b06b216fc392808900b2276a256c6e30d1a1adc05f435984fe0934125819b095a1354420872306b2065c3ff81f70aa21564436865310e513560cd84ad003209ec2e6827f071e00ac014834f09aa1424281884b108e12bc298c4d3099a14c40c444d5803200841428417033612b427b872501121694013827b01420984127824d0496170c1ca805d00561dac2c784e109be32ac09a84d50cd2198437585d90a9e225226ac4d50f591bae33086550f42177c45044ad89ee009c00c827b050a0284127824b00ba12b409a86ea8ed7092c124805d053e105c0cd84f70e4a02242d28261049a1dac3d088811066194c1ac8879032e20042a881f68f43085432a883d017e0a8c35e822d0d221b9a3b5c24b0492017414f8019050a105c13d85cd0b86066c01486390c76153c2ac84010b3612bc0c78cb90cd220dc403819706b11c96142827f0496170c3b787790ee6105c3ba8cbf0cd219543bd87810bb2153c31c47238496092402e8831053e17942ef88730c9221c2375c7790f5e022426ac05919ad12b6013801904f60a14050838f005613dc3bc886b011210141a783ff80b22abc1fdc36915610d662d28215050a173413f8261071e00ac00c82f30546091c37486950dc208b4115808902ca059c0b587730ed61ddc20b834f197e14e426a419b80ba1f4c2e18ce30f9e339c3e483fb0f86330432a85a70fae17442ec824904960984142827b0c7618e414f87690f7e11bc2a9854f0f8208543de87cd05e616fc0cd83590f8e104c23f87c50f42022405480bf048e325c35a43598b7e02ac12386eb0d221c941ac83fe87f7339c3e48ce30f9e170c02e8029004209fc2e885850b1216742d485a70b5616b43e587d50f8a1efc32382150fae0c1431d8639053e11bc2a9854f0f821f340d485d50b7e12b412f80a7080e1f1c1e3872307f5339e67187cf0846107420b87690f8a1f1c0558ce699d306942a884e299cf05640a3815104121f0c3d087850f7609b417b8087057602fc672c3170d721d5437c4ce38b86338c3e484a119ca1f0c13f85d10b0a169c19787d50c8a1f5a672c5c30cbe194c3ea87d70b4e17642e8824b0c75338e2e186690cba1f0c3ea827f19c3169c2e84cdf8b26097a66ec0270042101c09680b699b717642cd4cd987360e540a0848299af01745498ab702422aa266ac5c5061e18ec31e859303e6097a65cc38f003200ac1a8877510b221d440d834502d632e2669c5d90c2a079430c4cd1909e19a443e4ccf8352097a666c6910d79332e44e829d1071332623f8134998f21f41cd8395109e32a433085c5113a176431b86390622120a3f3c21f0b8a17942cd41698fce05a40b3881c8fcf1f9c0b587d8998b211c0b487dc9987087411e4241843a0902660c7d50f8619843e44cbf8eea1dfc330876e997b075c28885268e431d7c3904cbb8bb218e265cc05915a532de0b081a88c3f187c2c2861a853b087c2ef829c996b163c2674cb3843e0a5a658c5b10c390c6e17a831b048e325c37a44b38b8e068425984de89a313442c384d4995f265c4db8665137532b61258257036d27264cc89c90c92272a339c11707e61192197c673060a18ea191c32f0646097a655c40506c10d8e19e83629953227c43e8655109d329e0ce84e2994b069425784de8fd31fa427a87ba8da71d5c3694ca389721492650c6a1193f1d1439546db835e05ca344c6890db51b3639986cc993b11042cd46d58eb21b52643cc870da9326e222839e990700fc64180608e47160c391875b0e9d1c1e3ab8706993314442924c978ebe1ba264ac6d30eae1a6a649c05300d519c618885d90ce132461bf81c2991f1a6c646c7570d4d322e3ab86be99131b04643c7590d51321639e87330d45320e0b98c818d3e1b2e3a986ca98ff12ec29243fb878e0fea338c5c508fa19c431d4c7d8616179414d4c7b82f6060c01844e589ca271c27e892689cb1394275892898f3067426f416d84c608540b682b50455) (q (ReplayFast.packedGroup 6 0x15443da80a90b42053c427866105ee22742ec85bf023a18641f780a08b7f099415083170df21a3c35c8059018516860a78ca88aa304ec2d042298efa209413280f3010a154411486e30d1a1adc05f80ab015221bc3da81450b4332a42cec3110eed08a61508265042a08a411681670b421fbc44e82db19a2082444940c5904a099410a81510f36055c3be80850aa20a8406286b70d1a1b8c114822d02ca059c0b5859d0b421fbc442889d0a7232d430a40c580b203122a8c79b104a01742a882c5055a332a2a8c79b104a017401380190efa026c0428b3109c72ec407e8bca835b0c5c37a86f90d2a1a3c37486b9048e06b406144538b66186217dc5b30bb2186216ac6930df906c6066809c832b03d45ba41538332066c0ca81530efa06c4066827900320e3c015834f043a00a40a482f90b66090411f82df05aa063217cc79b00320e3c015834f10c20e6c02e889d08d6114c1bb8bf716c203d45e741b184f2087428188850b6e06c411f82f905ae0b84427889d0cc2053443e42f980320e3c015834f0a06221413782d58a1213dc449888d0a5e12bc266426f8f3621841cd838f00ba22742358453158e2a2407a8ab4836300641c7802b069e218428188850b6e0e6c04a879b0a1213dc449888d095e134c2668185046a14bc3f7889d08d60b1c2298ae682a702e421784a700320e3c015834f00b2218428188850b6e142427b8893111a12bc26984cd030a14bc3f7889d0362054c3cd808708a62ad20a9c26f00ba047409e815305421ed442782f701521732166c7550d7106c605c80270032020c04e826f027a054c06287b5109e1af417b82bd062e1a4437d4195843a06640cd839500ba00ac01085b9032a107c208877d06c221bc05585c109ee22340d882cd05aa20e414bc303052d0b362dc82cd10720b562e38509112633a416a880a836306640cd8195082221bc1ca802100560d8420f877d00b213dc44685c70b8202ac2dc884f05f6227c329864905f2224c44e8ce908ba202c0cb81b10c2a14bc26ac503110906c62e3826f0b1e177c2708839049a085c12386e90d2a1ad436880c10362020c0b2824085f706640cd8411072a0084015836109ee22342e384d505f6153c31c858f09b90bee0cd819905f513562e3825709c60bee2848892832b16e410e8199033621f42a8886f0b920f240ca884f1952198444e85d90b3613dc281888d095e22120cac19b0332154443784150efa09bc02c85c90ece224c43e85b9043a09d417d889d0c8e227c18287230bca20e43bb87b50152030c35a86950dd2065431e854f0aa6223440585bf05a906562f288390eee1ed417e82170b1e172420284070c62137412f888d032a13523bbc05d0166332217dc2750b720874014801905f515460cc87670aa2224a3b3c87d0b72087432e865119a2227444f827505b2176411f83e90c3115460cc819b041e154217dc2d9047a08fc1f4861f0a5e14d40c642d5842e09bc13a821d032e0bec12386e90d2a1ad416a823f010602fa16ac2d503721fba2a8c3f91952331c1acc54f09ee22320ccc19906b2066c1ff83f9072a00ac010836109ee207c2a885c30b521dc412685d087ff170c2d6827b0ba106661ac83f90b86066c1ca838f0056009c0108019044a06642e885a90b560d543b3842301420d843d0850307fe1dda3b3c19b06b2170c0cc85d10b52169c2d58029044a00640c787810ece16242c283f90042140c443865d0c8e220c44483050c7218ec2a7855319b206a466e825e8ecf1d9c3c0c50310e91dce04480be8ecf1d9c3308503110d1d9e1c7839b08c600ac00c8355107e210c423885102d6113c1a28c188e9b1a543a685828ecb1c8435a472587360e3c08c84648dd71db435b4199850a09fc126824b06b217041fc85c303360e54015802106c2066420e86eb015613dc39288490ee2140c423472580b20e54010802b06c209343b287250ece1dc443b865511211dc625784e08ecf140c444865510e91d96284888b09c212bc28188828e4b0934125824904ca085402e84e310ee1984061888f0d6a176434a829f0c721ba441a855305e620140cb824689c7153c27146eb8ede32fc3ba86690caa1dec3c085d90c72153c27b877883330d641fc8019050a09fc0cd8265044a170c01380a1084e06643b787710e4a1d9c17b85a5042a05443b282b701161baa3b6c75b0dc51c96127824b00ba128409a419980320e3c015834f07f20e540108361049a092c13282150b8202ac392883f00b2066406186b50d2a1ba412382f905e60bdc432882f0f5611f43b5c5e50c7506660cc819710ba1ff42718ce90ab2217c32988648e4b0fe41ca802100561c9220dc6950dd2091a1acc5c303360e541c7802b004e008400c841b0ba20a1413d8359083a105c050834f10ae20643b9872586c20ffe04483fe8dd708b41fdc6e30d1a1bdc18b43598b86106c2e8835904fe092c0cd83fb0826210443386610cd21954438886d10e6176431c854f09ee21aa1fdc5c30ba209ec142824f04960e3c02e802b004e00640508427069e1bac40d88590eea02240548059155e0fec3d646eb8b861744142842704f609fc127824b00ba1bac39288170eda1954054882919921e9a392c019071e00ac1a780270b86174413d8285014209fc127824b00ba1c9441f876f011202a402c87af0f51) (ReplayFast.packedGroup 6 0x8b214bc36b06ea2f4a138c15702d1091e2e285d90c6d083e3c786650f2d081e02e8aa914f6129c07e8ab4835b087416c82750b6608fa0b4c1ad02d20314103864f0a161f5a103c0c50a161f0a0ccc5c70ee105a60cc84a7018a06641038169094217642e2832f0c760c2c187820f0f8619943e7420f841e16bc30a853904e2199441b8247100d09c6283884a841f141c280888282d317642e284a1065e18ec31b830b0a9e09c425386d1004e006435b85b30b5e02840b487cd09ce1f2a0b4c0290b6600642d7818f05ba05a430d815104120b920b4c5af0b66017429a860f02d2047414b8085041d0a5e27a8794840f06b410342718ed213d43bc424783721faa103c0c5040e091c32d86571095091e44a866510a1081e06282070faa1dfc428805904e20be42e285bb01861ad435c84f50a021a54347888f110e1ba437c854f048e329440742078332031432d87c30b8a168427a858f1092153c26f8257040d091e02e82f5032e0c5c12382a10426085c63e883a840f128431e41e980ba087c2f2829e835b05640ccc0c5033207a40d687e3052e081c0cd42978fc60a5c3ba87c90052009c00c85d9040a210c33288790a6a186c30a84cd05ae16bc40d87930136063c43a808502d6083a14bc5511102192c29882db10f106b60f48199018a198c32c85cd05fa0a5c0d642fd8faa1eec3e782db85b614d430f42978b9a031432c81e9052e1fcc103c20706b10be605580a910e216743db42978b9a031433181e90332017401480190bb2172c3f582db052e187c17c8619023a20dc29c85b30f2e063c4418821055a05ac17e45cb8b9a0c142e285d90c7207a40cc80c50b96153c34684290b62186416d87e88d1b173418285c50bb218e42a781e9033203142ce86930d1a1b462d886b78af61852349c3050b8a087413a87228d1b009c00c80a10d1a187c29a87e88d1b017416b82cf05b61f843c487db0f461f64045845101a62eda2e6c0c50cce193433181e90332172c0cd87dd1096214c29a85d90c36185417185b1085216740ad41e9818a07a429885cd0c2f214c33388808b9b03140f485cd0a161f222e6c0c5033617643318667109616fe3e185a18b8a13d42808849108e154e2a784af09be095c31c41e9818a066419381e88aa31544440864310fd154632c864d1141135601480210a9e154c0d4435986b221e432c889486b3195c331887e85bb13d440f420f80ba2f145d780fd165d07a60e581e90cc61964326820f05b90bf602e8c1317ce03f45a542f9804e00642ec86190b6216cc05042dd873a0e3c44c88950c3e176429f826f8b5e18620f4c7c90a0e083c43c419987360e3c1378465022e06620d6c6630c9a226410387f483330314137838f0736118c23281ad05ae053c0cc85510fc5066601480190cce06643ee85b30b5e18340c781e885af0b741718358835b03142e5826f08520e3c1cd8465035a053c29841ad80ba0e3c1cd84630e4a0a7423285bb05ae1f243ba8881106609c42ce82170f5a02a417e82f910860a940d642f9871e0e6c0a7846485af198c33382d70bb2053c42942d780ba0a740e5802900320be4306814f109614bc0c682d70487087412142f980ba0a7430b85b30b5e053c16bc1cb005200640c4883f0f861dbc4168817198a02241558bbe84df03141f483e507ce135408c826f0c020c9c0ad853105f2198c33387c31096214c2e283110c72153c16b42f9818a14c43e48843110219942e2831110f218e42a782f88a6319343278842852f017410f829689ab14c42d084eb00ba0c8465985bf0cc6193426a8153045113560e58029003213ac0c4846109aa1da43c287c10f7e0ac4042868d039e2cc226ac1cb0052006427581890b9a135434682c10562205226ac1cb02ce05a441084d510511a3602e8bbf17ce03d45a545cd841e1e5a2dfc1cb005200640c487c90eea20cc40d816705562efc0a9808508c21e4a2d0c19b08c2056c2d088430cca193c43c88810b8a176418886170af618e22d0c6630c9a199c42987c31096176430b852f0a02211a298c5310fc608142a8c8430cca082443c45318cc60664102820f0fd513ae10e8275047d06660cc86630c9a199c42987dd1096176429a861689ab17642978616899b0b6416f83598fba199c3f142f989ea21da16bc4f5109109be1cd838f08d2066c11482d702a508a63e486590fa9066e0cc887f0cb6210a0ccc6590cce21420a9c50709ea14040a9865910ea21e4114887682a722544438229111d03160cd819902a62094062826f0292129c43e877d05f20224430846106b10be6253887d05f20d6644e8661029e213a17cc77d0232129c132821500ba118414e8861085220e42d285510f6a02a405f86b70d1a1b8c116822f055605940b587ef110a14e40f4426f818a0e3c1cd8153094e11941f383e50332066c28484f70a06224c4468885045312bc01480190a6103160a9819903360e3c0158019018a21f411480cd06b210541a784d504de1334449815519a109be44e8661109e052c17c826e899b16bc29784cd0b1e18521acc2290332066c0a980c502aa33446548cc706b2224a114c1990336054c06282290f361684214814f10fa213c6688ca9198e1984449854f113a22342ec85b10c2a14bc27588848b4306640cd8153018a08a43cd877d10fa209402e80270032))) (q (ReplayFast.packedGroup 6 0x171c27044dd8b8e13720b6c5a302d918ee2e38c7889bf171c26f4365867a0d921b0c33d06c112d61a084b4869b0cec1a6435586760d521a9c33b06a50d4619d835087e30cec1f8458d8b1a18ea29ac33b0a691a7634e8b588d4f1d1439841e981ea01cc0f480648353136c0d4469d8efe30cc5c986a70d391e9e12f80cb0466026a353c6a701e61e9c57243f1809a0e841f884cb06a91a4625386908d3b2e4c3bf8c330d4e30e434e8bec8f530efc1cf476f887a1dba34ec0f51792129c06683e915ca00d40288427080a30dc090869c8d7f0cf429a469d80d21a7435446a78d7e2b943538bed0f4f10fc25386910f470ddc617469187421a42353cae500a200d402f869b0eae1a9c034811f02421e8a35fc117179200f40868bed00e62b9402f80510d361d5c35386bf00d20b5c08f87a3986e1e8621c849d0f3f0ef417e479587120e4423247478e661d1a3c9c3a106760f941aa478f896e14440eb85308f13188c2a64781897614aa34ec7590d391dfe1b88ae48efb01240c6469d8d3a1dee0eb80608ef3075c0324777878210e424e84828eeb0cec1d083e5009a0d3a3b8c5f708b1064e24f867c8317064c00e818a8edf10ec2cd46c18eb21b023b5c02d01411da63ac869c8ecf0cfc1cf468380ba1a0a395c72b0e8a1c0a3b1c76316ea03fc5a2476381f6041c603475f8bc611723aec5f70a4d0a6e10f830905351d561e4859a8e9f1d3c2c1473d81be003c0e3473985163012394c02503191c9622b87238d1e1c6a38fc0910d671d4c359471780e6037a14cc21f05310e5621c83948e0b129423446fd8b3632cc2f4451b8a3a146c2cd46fb8516037a376c04100c21a8c399873d194500be017839e8ba3128c2e846e98c6a121a371c5870b1e1872368c62b0ac119ce1d086728d8b177c14c46bd8172016a35cc49108b11ade1f9809c8d4b1b4c39b427386fa09ca34cc3d708b51a5637986a48d2703ec031469187ca1192347c7590e511a3614581c4893710e4315849b090d1a0e03c844501d519c601a8060891717242e2848a8c77094c2cb84de840f03d4103461b829210ba30bc7450d89175e2be85608ba318ac24345cd8bf618142cd45cb8b9e10b22dfc55100c116ee06683ed013916762fb859c8b430fb403c804b013916760ee81070a4e3214031459384460884018455380be154664285268a6b012c1d083f3069d14c601e8065190a149226ac7330e7912260268352890b12241c88484899b0e4c1cc8482895b1714185876a88bb171431d4095843a025413c823e883f057c641441980ba04d6127824b02690e5624e846886b31c5c1c342f58d4a1bcc38f42f3894e11a2171c7530d310a363ac8738805719040154217842e0a3216fc75f0eb90b5e21b812101b50a5e3348661106e14d441d427380e6036a11ec19d00c1081e039805f03d3036c0d8cc8b0d35067635286f30e0905fe64780688283060417240c581fa2eca015c0c5041a0504062839d071e06740ac884b005610742d8845d1126193c44c85d90c3218540bf82e30a7e12842ec85c50c760b5c128825709a905fe20f877b02b2212c33887b103d220dc17985b108ba176430c82a10c2a171420e889304e60e741c7879701a605fc250863b040e092c042882104520b7c0d8417f8b6211742ec86150c32171420f839d071e009c00c83df0136087416f859b0a7e12bc25082d680570504253819d10be05040ac884b00ba00ac0bf811d027a053415082e10f621dec410826d01521694044835882ff00ac0628141073a0e3c0138019029a0454050861f043a09dc2d9823d02fe06c60c0853e805706743cb885f02820564425805d05ea06c40158837043e0a742ef82d105420a7c41082f104c616941fd822c805705040ce885f05ea12840ac884b05e60a9c015877b04da081c06981470f61081e10b8763091a01745dc8bb516fe2edc1d5843307861c640a386830f621c340918387017e175c35e828d0d221bb2015c85f05ea0e541c7805d0056008400c841902860d3c1b087b1040e034c14b8bb28363009c00c81b085eb021c0ab877a833b05040ac819c85b71e6c325879e833b067406282dd0a0a213a0cec141018a199417a85c505b617641ce838f095a067425384a10c760944266861509aa334c29f44d5872a00ac01084af0ee2166c2018360899b16bc27d8884895b13bc44642d78bb217141ce839505ad0d66256822c85eb194c33280c505ba227a0a0c0c505ea050416e8270865f170c67042fd880a120a17cc3db0b350bd610680c485bb170c16dc28319c10b5e31d824704fb0c3c2af427184e221e44498667109509c666882710cc6210a138c6650cce21e2100c5c3050617420cdc5c30ba105a6066809a8283082c062c14104e203140b4819b0bb208043e488430cca21e42e284f50a0221dc2a98874845316cc1204201818a199c0b482710282066c331884b0bb216fa0cdc5310c2d05a60aa816882a704145a1414184e205a4062819b04520d642a8827d0b8a0c1416d80c902820b5c100825f043a054a100c271018a0d642a8816903360c140a082010b8a0e6c1ca8029004206a426a863d0c72120c2c7840509b90b6e18285c504fa032416d8cd90c7618f42c984d504bd0b6e1c7802b003210541a742d78b8a0e6c1ca85850b1218ec391848283d30c2c0f4422d842a) (q (ReplayFast.packedGroup 6 0x1a0440e4807900e01aa42bc2770b7208fa40ec69b00c91efe42d87bf15ca2d6401a881d01e60bf45c9885300ca30ec351869b0d9a1a2464687a3109f2d641d18515006a078c2bd8c1102be1b6c29d884f077e290c523855f0ac213642ec885690b71dfc6194859809a13241aa485790620d32429c0350eb2323c03248418616179431c47bf90821efa428c4af09bd213e0f5884b99221d4a424c66d0c311d661dd875890870e241c9853e90832d644208c1102be2b9401a881d01e60bf44218515109230ea421cb59108230440af82fd07462b9401a881d01e6212c61d857b108614fa425cb59108230440af8ae5006a207407988499726144c0f88065192a070a36dc4b70db5211e1f683549087019425b86a30d9a1b6a420c2fd107f0e8c02684c906a120f628a88269077185c1c3481d903a2e4a41cc43706b21b2406d48358a32145c418c3dd07d6166a40ec81d0f7d20be20780b690531a5402f4825881202da40ecb5905fa209440e85150746072c26488278af614fa412cb59187603cc1dd81f115ca1ba43e14821897e166a40fc5b10c3120760e78c10903718ac24045e780e603e406d429b8bce0a6a40cc617102f1ab40344815825203bc36282f2901f17ac294480b80de201e64381c2900b16d41fb480182be070a3dbc3c119351ec602187b08f67322403747b182ee024425b83d706a91eb61cc85d08f5710141af46ff8d5201aa00ac51102be00541ac46f38a221c3a341c3a70385167e1eb834e85fb0bf45ac43a78dba0d6217ecc39074e30d42cf82fd0d062e4c3798c3b03ae0dfc1dc8c3702562fb407e86ff00c51a0e17e83a7186a30e40eb87ab17260ee40318683186d1eae61c859f05fa0e9c61a8b930de630ec1bf83b9186e1bfe35184d503ae1ecc31246f387762e4a17ecc3903ae1eac3db8c3903ae1eac61c85110d46135461c859f03ae0bf4312c4fb0a510bf661c869b074e30d437f862517261bcc61982fd0d160cdc19c8013191a1a8c34481d7148229142f685f50b061bbc57287b10ea6200417f80fd0f59200661c869b074e30d437f862517261bcc61982fd0d1632340eb87530f620bfc5228a41066e0ce42f685f50b061bbc00880130d36322c35186890f6630dc16b87ad842e071a17ec431086630dc25082fc8de730e41d38c350dfe1a6c2cf83350d161eb437947ff82121f123fec4a1090518961e083bf0c491bfe37f859e8ff307c40e1459f8b3e2e4a3fac4d707f208aa312cc37186610cc31247cf88660d622cfc3a7186a30e42cf837f07760ee461d87cf186d1a0e07986828f9f075c3d985270e7e1a543d547b38bde1ecc2518c3c8b3f30e40eb859f0f9e1eaa3f9c16100611fbe21a80dc8fd30f8c2cd459f9872075c2cf87aa8fc7040c01e80648fc3012c1aa475182121d423eec4c30996166a3ecc4450ba11f5e1ec83488eb702f402d459f8eb60e9c61a8c3903ae14442cf47d58b5212bc26747b38bd617bc61e83310afa18ac33d459f8d46135434a8a41148a1494293859f0bde17b461e83310afa1eb41ac8339066e1ecc426858305ee0b5418c47ad886210cc2e88c368eb730e43ad87cf0f591e9e02487a68fa71d1c2a547cf823e1a6c64687b08f97322c21a87cb01b51d6e61c8c3b074e30d43ad81510f5a143c5208a450d461a6c26a868903ae1494293859f0bde17b461e8331094630dc219868b00260ce419b858305aa1f3c07e810317da2f2403c87c701d11f3e3c18791024a0c623e6cc8b086a037c3e5c0110d151f2621a87168eb70e9c61a8c390eb61eb461d850f0d461a7c26a82e303ae149429385ef187a0cc40ad80b915ca00d4028850300b51d6e07987c318761d6c34d47c78512071a3adcc8d0eb51a0e07e810317da1a0c5e447c580f203aa3e1cae50d3b00d402f43a797261a741dc8c370872127461c81d706fa0e9c08f812b17da07a45e486730f7f30bc1bb8ae48f7b0e8402583f306a90e9e5c983a70d391bfe37f8c388f7704b412f47b98a221a2a3dbc69b191a2e4c08f87b08f6b10dc0f447b195ca1ebe02880688f5b075c3d5c67115c9032e06380cb04bd1d861df83608eb72b943acc0510eaf07c4035475380a201aa3a8c07901391d3e21d843d0986166a3a5c5e506160a62399c12105ae002403446ff8aca30ea379c57118791ba6028869b191a01aa312c3350d15002e035800b03850e9e1d383b5077230cc61b849d08720bf20f4c03d03d117461e085d08b830f0437445bd877a32aa1a4c33306910ff62e083fc86b716f4312422b866a0d6a10ac215045508be10a822e8d8b087c362449b8782126a377c6ff0ddd005637980148dbb1bcc36e46cf8de61b3a364c6f30d911ac637986b08e1f1d6438746df8e961b7a384c74b0e111c563ad874e8e271ccc3b046f18e661bc2342c7530d091a2e3ab868a8d031d5c34045838ea2160a1c3c713070d1c4638883868e1f1c3c1c3470d8e2a0e1a345c70d070d005634580148d0f1a1c00a46858d0a0052340c68100291d161da8c928e63171465d44898676122231fc5c7194918f62e38ca681db017407640e980ba03a2077c05d01dd03c602e80f086cf0cf41b3435f867a0d7a31bc5c50c6d0a7e10f829e8c73171431f43d58b8a18e2075c05d01d50cfe19f83d4869f0cec1a745a38b8a18f2040c223010108fe10e823e89c3) (ReplayFast.packedGroup 6 0x1da46634381870200441c18d4905161b1c6a5c689038d352614580ff01bd351e03e812701d5351611a81889a87045419582ee9a8303f406d4d3f9942018a694c5131a5134f626384c10b3534ee6678cc69a73123c1d583c29a6f0eb41d58c54990b0e2c6424d358bee143c2a94d3389b20d8a698c3ad0ad20f0a017c05d08920a4c0174237831a062c0b182370b350e1e28881d505160e1c38686170d12037c0078cc8905312fc262876f08c51cbe22c88290e5d2e1e5c38bda9a5f01fc19f4b87875e2e1a2dec33d0b7934b6304853c985f0e94617477384ce1dca441c0551105221e04f80790b5a09ec443809c9a571ccc34d4d298c461522693caf906f2312a692c439077a1202691c0fb0e653486016801d01411dae024876b03211ea619e87a8805f00bc0774d1f87420d52440c0ef110203aa68ec02d031d346e21f87fe9a3304843d74d178202017a68ac1d900c9344e1d0834c9a23046c04f4d0f8fba3436026835499f70aec16082b112bd24be49782ad11720a8c45e42ad925e0a9c15689309273078c65a493780e600f467d80de925f22ec49782b7126d1cd608c82ea815f02bc4a08935054624e2057c0af126e0abc49840af85520ae44974097812e1cd2056c0af015a00c2685c11707e6012c0514d0980820182683c3af00d5279e1b9837913cd33d66798cf515e5341608c8d038c16119a399cc8b191a0ee43994d018af232d267fca9b15ee07a45574cfd816200c267dc6170d42019239ac5b904810b7e16f8734832f065c18d4cf9875e01b267bc053076a01ba67ac37706e2310a679c37306da33c61bc8af091df13d44774cef89de1414284892699db171c2e2855c99d7012404d4ce980ee026a673c86319cb322416b4ce199c2338c28484fb1245338e67089290a06270a670c5050a1613fc4904cdd8a1e0eb4345417f80a205fa66cc4b706a5175e31585d699af047c2414cd38206331c650845688db10cc1d5870e8827104c1b0446788ce0e2c2364ccb8ed23234665805e88f3188c23c4281850206da668c4450256120a2f3c4350bcd1cae395845a999f0bd41e14815902a03aa665c00100d1332628881c6998f00f4081805e8a8b010402f453d8a7a0e342a24cc5834a137a2c9c44501d9067e0188593033e097a660c5db0bba0e7a65fc4d3111e133a65dc017004a06425f6c03f09762fb265cc0a90ee532d628a85409957176422e46b988661ae25dcc121086e2ee40344ca98872329e1e0839e994b1dbc2fe8462993700fc0ed8060992f076c25d8c82985f12946174c938bd6118a648c68b0e6e149a597cb2f0f8932161cc853e98fb043421f84648fd30f6c1f3884e819f0fd43f440c9819e032412f481b8782206a3e3c6d50ed214440eb870f00c210c400287c701dd035e36a87690a22075c387806300c2035c00281c698f30e1c64f8454987b042409587c490b7073c0af885a9877323c3ac4c3980e610d400a46cf8d9e1cfa61bc62b0909107e0e7841e986b057c619c1af039e320a617c60708c5304e36280f0982313240f18355106a14fa603c03517db14945f3cc8500c12f2621a870e907301cc41c4bc5807a01825dfc5150ac12ee6358835882e7057c0b947d38fa61c325d9c83b01bd2ec6257859a975f110c2208a469727014c1da806896b310241b04b4b8a22070a43bc0ef10ee03aa5a2c5e506160f52597c30901dd152e289854a901707c44054ae58892111c523c4bf098a166a522c3e5069d290e24c8462948316bc26749db876e1a2a450c279047d227e21c889d8932119244cc11100f203ba44ac22502e91bbe0be80308b071bbc2c148938812097a438c3a310e12246026838b0892111c3ee8354911f012c1d1888d87da0d3a445c51103ae071c64a80629113321c03648878092330a437c33d10dd221608f80689107015c12f427384e601a2440c309053121fe200833e90fb01a4647805e8f6f145402e87b690ef0c2436248718992209a437c5150f5106760ce87d683d304840f4486387720484036484f8a32145c2cd48218b6e090a3fcc07301ea0b5a3e1c189031a131c11f47bf839e1e8e289815f0ff11dfe3b7859b0a320e7a36dc33b07460e7a355c403067d16861dc875285fb2b943d18ae516b22e4c410887d182206bc61a8051006a1efc17e86a90d561da417187c300b603f408180b917da16845e442fd95ca2d645c9877f186621f460882fd10fe21bc2bd83bf0a2a0e8c0288b590d461b3434486db10c6073c427853e90c70cf41d1839f1486291c25f84c510e2005c1a78863106230dc224887690e30cf45218a470b7a0d8461b83cf0772166c034844910e11b6e1d1803500320d440af81cf0db521fe3ac8c3a90fb2b9417e883f0f4521e6198832d065d21de5f688658772219243ac40300f60cfa410cae505fa0e943df8a43148e0ddc61784a70d220f94236843d08760d3430688208efb00b40c640a58efa08fa04fc0a50036027a434c3a5098e130443448738bfa166a438c12117d921be0e7867090db111c2cd47678c1a17f43b787670b3521ae024818d005a0272434c76f08d211942fe82f890cf0c1c36248278a2a078c41345bb809616ea432c12100d11e4e02684c90f25218e19d886186a20d3c1cf84bf098a0f2c221859a90bf180c2cd400b8d461a6c3448c8d001521763b4806290b7)))) (q (q (ReplayFast.packedGroup 6 0x7044f24e2d821238b26d0c1e11b413906095879e9c7f07c43c44ca387721a2a5f3c377162512e61b981d7097201041bb8be7194538f60f082109bcf2f9c29548a19bce1a8a443c887085d16de2db88a0907710dc41d87f89c7704a41894ca38a222c4c2b88ca29c73143c2b285229c6f2e2c07a8b849c6b12546e24df7846a37da719c2d101dd38c6016801d014538be2538e069ac3033408b83e91ac2382a716c0790f4d37de6fb8d449c57159c2878e298be204042a94e27820201926d3c1e105f91ffe21f8d47022e012402e843f0ffe01e46d346ed8b86171433e44b98972158c28881d70dd938960eb867089730dcc198837706d22bfc28881d7095638944f989ef0972328c29485650bd6355c5884e2580822f9a6abc3bf0cfe19ec2e7862d11060d846ab83629c47220c2de4dc383c2370a710c5cf04bd387e1dd8e1d83e2002e00580609c3721b40784e198d8a1d2c33d4e17849a07da135c10704d50b260cb82c89c2b047c0ad41c1851603ec0e0881c85f30f9c17c4113887e044c2344dd5846a3752709c0f500bd384614581c09a07046c6814e0f895619ea6e9c10d1ba53836195810b02b5382e25383e908cd0b3e18182cf0d8909d606684a7022e119c0ad8275013d381606683e91c09382608185ef0aa51ed65fe87b518c90d061a08163006130de10e80a0892f127c61b435b8a0223aa16fc35b05be125a703c11908cd127624e84390b810ba62f582e89c0b045c04e4e03819a380608a8235013d37fe2e1842c9ac3358404f4dfd835e05ca6fdc50f1afd37e6147825e9bef00b46754df58a1e0ecc3454df3860a168a6f7c3df1bdd34461f48d109be3136c1b34def80f621fa6f6c163096937ae31885e89bd300b40c84de789aa14aa6f2c6d51695063e10e8221031d064e31581929bc7043c0774de18a2207444004ddf886a03fc1c34ddd805a0622688c2351a21373e1b98dce9bb714440b98dd98d9e14a26ebc07d01e1375603c810f19d5374e21f80ec9ba30da41bb8afe9b9f0da45b44dcd9b961194308876e9b9711a423383e70edd226621f88988ddf061c377477d80361df26e4c21d044206426e3c1b50466062a650cca100c9371621a80fd08b1370e11a811518830c9c1774c0b87160e642a04bf397e603ec0838c0a97e72fcc07e8c409b8303ec0808aa8982b073c0e98c149b7f10d42198ac898ef0eb41d58c7687530eb41d48b069643123c24a8b2088ff0794309853c88fb11f423f84289b7b171c1b34d5f83ca357a3bfc3a50efd36ee1d2853b0732118a1c9c389072536e621b868a9b6f0ddc58649db8866144c4ed4da1836a36826dac43508662ffa6d9c223043e03ba5c3c3ad170d36c6255815a9b5f01e40878049046a028a6d6c5b7019a2282436c44910d936ae1c583990a8536a638d8d389b4f04a43f987a69b4b333c02f4da38806166a6d0c2310315330e2db8cc29b3f0b9c085829e9a6b16142c784d281671724059825e872b0e94309811907291e261db87889a5308d40c5426b83ba34d20cbc26b032d216e01f885a97730ee45dc455b848e156a444c1f1111106c607e81b099f70edc69442ad99f60ab20f4c43703d124de07a89369973099c65c4bed83b62fb2317c4a30c5d0e0600983809b3b011468b469383ba1a4a417c055105d1f5e02287d69acf07946b34d058952341243fc44110fd2236025888c8fb304ac3ec47c981f21f2213ac2d904e9025e13c809687270e4c2a040e1991203826afc3a51abd0296052818a9b3710fc08684689b331cdc2944479892211e26c9c0491b2529a608481291afa0c0c0ad427d84fa15724fec9fd14d135160248d44833b01040ce8cc69b2f15dc6cac4950785364e11a87f3019633aa4fec37913f91c7e38f869e948710e45214d9182160a3c09480e89b1f04ac222810b01d536362198cd295df1a5466346d7948a2bba365c6cb0dad362e1d284649867057c25e8c3287630cd421983b10d15362625b834c908f012c4234c3d888a30f26c3c43f021a1a426c2c43308b529161bc82fc90b30e8c42c429b87422912073c0e70535360e20284269b030ee40344d7f8866276a64bc15f192d13761de83c109b92ece1458513176535f603c80e88fe70cf402b87f29af7040c0808ae6899f134c1d184ce880f101c241455b8b4612b418282ea8aab15542ad839e84eb09d46b0c5b31985175602e8d60842f175410b4d79861e168a6bbc65f063905fe0bf869c9873022466941c5808630e20e0c6d3191607140e08385001e037a444c3bb11121e8a6aac3bb1aa935d63a3871d0785350664081748f3712740ad41b1886a35040d880628f0b1e14283879a8d6f006401386b684bb09740fb49398af624e26b9c2770b6e06041204d6b9ad6036a425c69b191a1a8c344884a9ae309ec11f4d6f84f616b46614d6d873a0e3c0f18540841f083c3cd4d6b86fa01a26b4cc3b0d39359e1ce838f1acb15fc30485409ac706fc3454d61860e32ca6afc6130a813576006806a8a971d1c2a5462f8c5e04bc2434d5b8b5208026acc6110b35355e20484db04bd34661dc8d188f570ef43d54d559aaa01aa692c4051a49352621a8d488e471c8c22c4c3196ca074c6184729802e1ca26aac6af0e8e15326a9c6dd0e91354635186890f7d353e0e787bf192a1f8a6a6c1cf00c11b1e64687588707) (q (ReplayFast.packedGroup 6 0x26944c48649134d08a611482ea93cb041c68a49cf929e27244cfc94f139d266e4cf89c9129e266a4cfc64b0ca619144cf49cf8cbe273a4a7c6650c9e253a4cdc64b0c86266a4a7c65b139924f649e894f0c922542232c1210bce32245c94111887e044423249d98892378a103c03d040d1c16303870493af0f9474284c5097e1dbc61749d1895e0d8a430c33b002e0084430492f9a6a14ea463c041066610d446348d187e62272463c68b0d3602c21d3c3a706b120ce2de8017053520b61eb87eb819a360a3edc44108860e641e0862b0af2340429f855d0c062ec23e3c6091a0108be1338089045d1f0647b88f30c9a238a156c92f055a1f0446282a5118d1f0615a82ab11a11cf639e87c11326194c4dd47c18ca219a44d0473d8cca198c32589968dbb012411a81908b3f2d6c59880f9167912d628b84b48b2f379435440b181fa017a040c3d1016202022c4c0511b010e9e36486dd0e7903a64f38075009a15cc1bc829b13ea03a44f282218a221672074c0750442087c10e832701d207846e080f303221e3c4ec438387ae122206ac3af01ae1aa428881d70ef6018c0028001000e01a406980d5074e33221b7c769075e075c3bd8063000e03cc3e340d78ed21dec00380d685d3045c06682e881b71b0406d407580ea279a1a5c3af0ea50ba61f4809e852f111410f82231d6109563098e06842704346d9413f8a2a0e9465440e9843e087419381e105c901d603a80e91476275c50a825514e603f44fc869d0d361ccc53a8c8d027e05440a481390426162412484050eb210b42428a770c56066a12ac34b053504fe03a834b043a088c09f8ea7145d04fe109807501d228ec4eb8a1501fa27e434e869b0e6629d41de83af00a23234034811f0d42327c64584350696087c10e87c909421014241838b069e0a2c1eb8a4908b60c9c17440e980ea275c1d7834b0676094c12882490442095410f821d04460174018804f052e03a46d9811f027e29cc034809b142a1aa41c18a30852f01d41a5805d13f20cec11082230062013c06889d7075e094c128824904aa087c0798109021a28545188a730d3a1a6c6468069023e03c4749838b0b3e3632109c07514ae0dbc4fc40758696275c1bc8ea113c20e8c1d7833b0b2e1624110822302be274c01f81cf00c21a8c34d8689191a322c3df8eab0af601d4018804f00d607ac75989e506a212dc6a08cbf13b101d64e989d10426087c02e89dd0fd62794721828b01f6071c3ed878d040608141c281510f8220b406f8833052e01d40cb47eb83ca359c3f585771405275e1bc89d68697087c10e8033009a3abc1a58a05144a28640e780610d42327c0f283271d520b9c1728a230bd618240858a271c6a285a1a5ceaf1d2a0d2c1bc89f8869701341a581eb03e23ace1298249036e079419382110af60de44ff434b9d6609241d18589043e08742bd81e5064e32d441e82e50c120d2c0a48151033610ba759c3af009a00cc10f821d03ca0c9c17280f300be1a8c34d8689191a1d4c75589e09d6304ac0784eaf86f2012c026803313a627844ec89e51d5b076411380611cf31a8c366815f1cf23502755c9d70f7e27fa754c21f043a184c08c82ec9b1b123c6c64ea787da028a752c51117d93a6e02681e71d35332e38d8ccb0e313a4e10f822314763a4c53a417582be010c0ba4ea38e3234c2750c1e31d353a7e0e58e769d3b074c70f4e9b8442087426481909d33075c0f44e97874a21ba33dc62b093e19ea4f5c36d13d53a561bc89d29d2711140784db3887e36ca13cc09d04f2028a722c1d31c893a461b98af6901f12dc40784629bc701e41498de29d1f01fc3ee44b18962137a746c4c91d170e8c4234e898aca149a743c57f1d09324e1d083f1009a347c25b84c30a461dbc6494e85894a181c1d28dbb0fd214ea089c3a50225216e039885a9d0715b469d4e81896e1ef273fc4b702e539f607d8d15807e34522a5c54b0e3939ee27e816e9cf3140c0b74e7789f614240b94e7583a2075c5a64531897614c20bac22702e92f0601f803d178139ce0af8d418202089c6a08064946328c4517825e92ef089c4bb4b57839a2d5a738c3ad07562dea737c5410a7a145c2694e6d81ea2fba735c5c9085139a625389b689c7138c07d8107176d399e1f48c2e853303c4075810b05310c26184829e8227184c089453183b6143c2b285309ab318046ac4cdf8b16337a732ce65196624ba732c8b901de22f436282b91185333e66780609b83045411a82e487c30f8403d809c987f370455f80f51559037608a86131c15036606c80dd001e30261c281c697e32fc407d810718112fc65f880fd187d398e730877c8fff045c3ff4e3383161df47194e61836a06cc12f4e5f819a3442681c3e91a05068e03f80ee833f067c0d1825e986f074c61b4e5d8422395e1268e569cb7074c17e4e5981fa1cca72bc24b03ed2c860ac821096372c8458a849316353956016801d1a4205240514e5386fa0dfc39e489d8872045c44e4ca18082041c6508e518be61ae26c1c4a11b05393e6b7842e9a5b07946964e1f8a26387a725c0790212026a61bc1cf15a1170648b891d0ca6243a099c1330b8107ce0f98e4a8f8b088c61b410f821e1f1270fc0411c3d393610e82210311392e0fa825e9c930ca41084e47820e03ec5fe4e4593b6041c40e4e4393ba) (ReplayFast.packedGroup 6 0x28262198ca29387143c1d781d703e2002c002800113862d2a503c3d71b110dbe2478d3a863f01e41b74291846a012c71880a30dba351403d80770fba398418f829105c903860908d19086e038206dcd19024210dc03980db0d511dce3b988fb0caa23923b9c64f0cce23a226dc05709b60d8a3aec51103aa1d723b2c5150af6357a390c1db0ce11c2625d89208dd70e8c42c84c907ea0f8c36e884f02c6150c2ff859a8da301f47314647878215e436842df889e191c16f46bb8cda32aa35ac27f033508be11786eb0ee516b6221848087fb0b8422943c58d6a1aec390870907fa0dec1e2834307ed0f1e2d68d7084f716b413d8240816b02d467e40c181560f1c04483fd0eca03024f5c5e1048e15024f3c3ad0ade36523e8c7d101d227864f38a4c93a70cc433d49cf8fa2147c03a8a4c8767144c1d983588fa30ddc3e8807513dd263628783bb06b11f463e884b913a525660e78e1e921b07c445bc03f039e002a3e8c4b9141d1a66219848f0e5d087e64d8c8f0b1106de2f5869881d3087411180e91a16084c3ba89c1131a27bc50e8a3d145628d401a805102be073c07a82c700e6019452e869b10661a0419a8a5481d3270410f821d12b206dc3e88a4501d228644f78a5903ae144433886a309aa22dc29285290ae217ac2fb8a7105fa0cc40f082e6916f12dc27d8dc90b3a369a3e8c9c1131a27bc51e81af02be073c64184b709760d441d18a18836f270445b82530492087c00b804d009616f40db898d13de296450e8a3d14ba28ac0d7815f039e10cc1dc87e31906212c34d84fb0fa2358c486498d80ea15cc4c6495992b227bc1b88a54938f34ac03049a38c42273c4d148b7916e271c4f0851f00ea28f40e78a0e93c3271c50c88b713c2075c50349e1916e074450c49c793c2286445b89eb138e0dcc0eb8a08938f22dc0e589c693d7286445b81d7141d278628f8a45137f01d44df495986f227aa45bc959116e28744f78a0f13c228f44ffc7bf190e1d62374c6e90ce1278645b8959143a283c4f7803513c2387c52689c7809a271a4f0c3bb03c628642878e1c93a70dd44e94959916e01d428785631d2a01d40748958916f22dc4ff88b706f229aa4e3c20d1c99270e6438d06916f15ec2b1857d116e270674a8a0e916f22dc4f389bf93de0ddc52648b7943222dc074898d8a2225661bc8bed13c122de53889ef0a2200d43388bed0b7e1a8c51e85f109aa013417e852503c212dc6e441c5866a0ed40e248b5916a22dc28488f2916b142c28288b491f32614279c1b912b108f6020823d0691138e27988e509c6238a279c4f311f2197447944f38cc613ca268ce6f09a10d3e1a784d292530c1422e49279852073c5b849258bc63272491cb3f16c203e459948fd946233d241dc37716150e5e1cd83970061174e1dc883a86030c0407e80f916750c065bc80f517c50b7e2e9847506020b7a3f0c3a30fc122c645888b709f222d227ac8f309fa23b2277c4f509dd23c60b1859a91df2b1c54480fb15cd23861c4838b090d1d8e3b188c691a71b5c463849305f907060e981c08b3f015c1df8df089ef13dc32b864311ed13ce32c88f489c7195c279416182c206320a9c1530b3e138c0818e6c8b3f054c2cf48bf8776143c4c648b3917e234c15988e0830b06141a944f791ea23e432588fc89e723e433188e689e313dc67784f30a162492276c4f111de22cc27688b491df141c47744f1916e23cc27888f089ef33bc4e384f7125113d627484f4923f07545aa4153923e054c59680ff166d054e07b8152923f040427145018a0213a428184ff124d140628084f309ee248a280c91f0a162702277c4ef137e14144e044ef89e613bc4e144f589f613fc4e344e589ea13944e18501138129d6287859c94e71bbc661434f899e0d3a531c5ef0d7112be2b98c98834f0d7c1b084af034e166c42884490a3a1ea2430c121040d10c6646868b00d210c466b45e18bc218da258c3bd0b7a218402b84b10f55295e19989da92cb0f646694935844e05c2498c573140905de01c805a82e305dc00281709017144c4054921807237f2280c4f1124513d649884f51242139c49244f58a0213d44df49318a0e13b427c891e913b0fa444e48d58a2a0f0436d43e799ba3a8a18ec3ff085d0b1e3fc8c891a310b1625084451c810b061f38a42838b014c0e242bf816203f469542bb85760afc16382c112d50afe15d8941058a24c215dc2bb057e0adc49a43198cda091a122c31d048a0c62462c65313790ac615882ab05860b0446a42b185622314163896485630acc15888ce92bf0b0c159895e9493193c329892893930a9415e82b512c9266e39e894f8c4227244a7899c91a30e8446846218c42266a522c04d1d4128ee01e8e1284eb0fa413a4a3186e637424d2c4c1134928be03c8b2e845f16941174a2780822f02512c57f1a591276097849c9447045c7054a1980ea298a11bc1151b25063e0c78236942f0e8c6084a05940a0bf250ac07301f2339a502c37915d51d4606683ed1b05050e21f804b07e6346c33981430ea1280e02580cd07da1d424fcc3351be9175e1e085d693eb18d4190831293530cc470749a582c612d626c84b48e0b15fc3038c0b0e09231e5228ae88ebf144c463427d8aba09f43af498d83ae38724c4c989134a263432f89a8934b1914329898a9313))) (q (q (ReplayFast.packedGroup 6 0x11ee46688cb0cae233a239c1011a290d961d083e506990c6602e843f1d2d0a16085812b0b250996111888084a703341f481170f8909363198bbe8447088c03f8d3c824f049c6eb424988662532062cbdd09222f5a055cbe309262f7a019c943018a2f3a00fc183003e006400b84c10a5a14dc29780ab0066128c126824904a60cbc27884dd03320e7c23d8360849b09342ff852f030602ac0198365003634f430d84f1083a21fa126c285015600cc251801f0032132429b85af0c3233041de88fc8067099418c80ab091a0a140248033099217ac25b89550b1a11cc1bb824d16151636543837716bd099618c826488e7311c5e68473189110860d281990ab90c66024803309920c641bc85eb06e61082285c373150511ce21981030e5d093608183d9086609321b2c5c70b1902ae055837906ca02ac0248033002e13242f588fd06e616f4210ca83155e2bdc081869886cb02ac18cc28509920de41b98af4815702ac14284c91076311a055c0ab04cb01242648bcd06ee2aca126c72b0fad02ae29b80490b5e1324142870307ee16642c883c90632061c0c18017098214bc1b2861b11fa0d5c5aa8cc510a209344aa80ab04ca142428286771231099633b8b3c81572454489850b125a11cc4e5897d084209944578059015524b633b89aa922724ac2398912922b142428289150cee24b248ac473122a19de33b8a2b065d25566db8c4886cb0d9447e4703802e13242f584b712aa1f5c3818c9f07b223f41bb85bd150e2c340818d8492ab00cc00b84c9149a29445af810311fa16f462489bf1a7a17e44aa49bf802e006c201833f07220d824aac43316be17ac627894d89221cba30dc5c7003e0064260852d0a6e13741cf8cc1088234f2142c52f094e060c14284f10b8e17f426084c9139e0be430d88688aaf0be443f44e189c2155c4a5864b128d0a1625385fd0c0e130426485c3065e09241428d3d05f2109c20188fc884b170c212458d8b8613c22abc6510cc62552270c94d12a219344a243198992147c4df853709c217642e28183098214b42d7852f063234f2270c5d90982132429685370b5e147c27086350c5626fc5a144e18a5a14dc0c184c10b5e14bc27084f10cda0cbc125873089c3171400f80190b1a1374492839e863317642708319048e18e459f84f089c3012400f801916aa138430486070cda13c42ab839f088e04740a988b489c317645a182570496138419784f096ab006400b83bf06c20f3c4374b439956007c00c85c507aa249465348d591aa0e8c1a84a2b9c7a28ac30e4b3f84ae18b426f4b3d922e142c4d94b3b86660d62230c461103d022e1fd808a966f177c30e43c583ae2f62055c0ab078a030a33bc6770d690b5616a82449667356c29e4b3187ca119a597c88306cd2cb62d586b495d72edc04b8b42834b15740d2856094ef0e8c264853e93bf00fc0ec80608343097c7308cb7034206224dec57707850f6e30383a50afe078c74385411816131c42783db185d21ce15788b88c87190c439474f8b9237fa148c291158905a669e807b02d11bae304823503ce350a339c7bd0ce60fc43a7443d887a33042354451887a11aa148c291137a2b1c0838abf012e2aa454a8a7708a22b3c24a86eb157a277601f81cf095d1bae4ef89dd03ce0dcc3758ac091e317fc307885909920f8c4788a5c88a30a444de8ac7020e2afc04b8aa901e618241958451157a08d40f382ee88a300fc0e789bd158e041c55f8a77152a0a4404b8aa9095e11444478ac1047a2ba625b8a2494ef0a444de8ac7020e2afc04b8aa915d22af453b8ae9039e2af2574c23503ce15dc56786091a8529de01f806113771a8c3668e76895f0ebc667429181e6025c55489bd158e041c55f8acb03ae12bc53b89bb157a2b2c4ef89dd064e12e40f08dc31582370414885df07ea18524ddc573137529de2b981d714ee2af44ddc03f137529de0f082351a860cac6e085df13be277425c8ac105220f8c2e687dd02c61b72257c9bd158e041c55f8097155217ac2f78acf095e072c0ed8d43046a2af2257c5eb095e12ec6e18abc895f12bc39f86951b86326c55e49bd812e2aa418e8acb097214d4560431d819a129c1748a2307d2181c18e49418a2216fa32dc9b3136a196c4c8473587ca38ba04bc09701ea2b140418c3f128600f407989bd074a184c1ca8ac9064e079417787350e0a08b41ff84ad159e250456649bd958a2b2c2b989df13ba12e456083a10d220f9421d843d1c5e343c2f58abd03b626ee25d8de68cf70cac33d4953878e10ba4a1c10301ea2b1c04bc95306f203d4080808301e60bf42538a39146a0c9c4dd89bd18020e9430981e5072a255c7038c410b0e090404b8942937b26ec5f484b90e42076c5fa86a307ca13547178d050bd630143c0c5710f0126ee2538a39146a07844dd8c0109722fd41d0804d07ca255c2618d1e93770e9430988691b5611a24abcdcb1b9a0f6c6ac435f8b92171c1af495382060de407a8bfc928704d40ad4941894e124c31189bb137a196c4cb422d8af632d2045c08b045924fe2968537073d190e4a189410c8624fa4a1c64f0c92254a439c9571286196c4aa47c58f8a1dbc1d283e110e611aa46acbaf11a929c628881d10a4929760f386dc94ab16cc11f4889839e2222518c4bd02e528ae0f1857f042121d64d288750b35) (ReplayFast.packedGroup 6 0x303a2bcc1cf16ad0c8e096882e84ef0efc1af84db0af212ac19182770dd914b611381010a591c9624784330e4a34e206fc0df0e352a562f5891293af0eac1d78ba290b7088c42d40c7809208d408a80c719d1274e3098734926f367c620404382be0734113804313ad216e1d28219821a086233dc5790c1219ea16bc0ff05ad20de5268452902b29e454a8a97153230fc549815f007e0194361cc950d851ed629e8c8518251dde32788f68d870a2c60489368a5b14b404843858f6a2f5207bc04302be0a2c0e680f700e60e1210cc43f102905d610c817489fb2b94078421990e230c20bac57b0a2a05d46af821882eb08640ba8d87186105d610c836d05fa05d45a08be903b200fc2bd85150d862e2c3bb869b1a1201945fa809711a22ed20bac175043112762ec881e82eb1b0c44e817486d33424032803f182d05d628a83a50d860db417e857b06d21274659817486d30cd45a88b351656010c039828b02be073427e4175948a00641b682fd01f6396c40e80650d461a6c34f86cd0eee1acc5c28b8f00e60da40ba8836903b00fc01e8bc28eef0ed43bb46c38d860db41b88ac48d870e945a1836d05fa323c1b682fd066a014c361805306da0bf419a80fb1cb62074612885b17ad20764e9873300062072647cb2b1cb62cac5d38b85191310dc47846c396a22db459a84370d85236e06686dc913b0e9444e45b981fe2d02235c66311b5090e1d282430b7218342354c87812e03ec5da4c7f807a389a63dcbe910ca3092478c28b126d1b760f388f1005a1b7259ec1071ca23012221c443167927c62488b7284330db410c83711615211e56b8be9184a1ade01a8754843308644478c3085930e8c4238515078233b421086311bde291a10ccc4b06da1adc6188871043231ec081805306da0cd41b88ad710b62b1210ccc310d6e312c43883a30f6e31fc663869b191a1d143508c9f00a600f419a82190d461bc436683b5020621f41b68c8702460ec4644837113e2323c17e81d9044e39440af81bf059205ba647c51503ca233c1168b130bd61ae2644c36d06e22b5a643c36d06e22c3263fc36d18f70dc45594c4b86da0dc454347ef82421fba572c74b177d1ade1b68371153d0da61b68369173110f602e807900610fce02e8ae5073d0f8608b80cd009a0e841f983e10d6e129c2e18795087a343a608c11f03d6175a4a1c0cd18210d0655681071569033e02e80ce837712944a140cf80f203a402681e1046a033c1a084c31975037e360876901fa10d45e480b100c606ec00180de91df0a4407e88ee98630d5c47e4c2f819a3752478c235022a33aa1fac583042d033e4ec80cf1b5d0f8e42c83f507c6213c1d184c911e121760e9885c8aaf155c2cd4c1d8c26046c0f3823505da0bbc181829e8b5b20c431885ac98230fb47004beb87ca324a5f1c0491c09295e5448a8314ae2a2a5efc4a119a12f06085829301d92ede00d8d1c97270de453f4837851620da088c3a507d204445a146298c5217e44d449698cce25a23fac4950aea12ba236c46d1b511dde1e08053191a1c1c0358b9303d6047c2af87f50eed2ec62ba8493095d2ebe34d8cc696f3041c72846478a2a191a391c433091e1c8c69c4b6595ee1f6457e4a17897629c23d8c51103a2285a343caf7072a2b8227ec05301ee0e1634383851a9505d6113817509fa1ec2361c04301ef03dc039815f05161a14361871693a7014c4e94b558a222ee25a1c89d04ea04d46b04b3f95ee30f456044438782110a3f3c1e71a51043e2e280791c361d2c3f38daf0796043a28ec311177d110e221851d073d1fa63f48462858318341604b3d878233b464e839e966315ec59847ad83c239222ebc7ad0bad2cc60f285ff196924fe2ba84951b4923c60f388f10a850cee19d893e887b0cec21e419f8676067a05ac33b016902b619d80ac94e70cec53947b786761eda09fc33b027d1bbe19d86ee8eff0cec3bf455586761552526c33b1981291619d8ca8947b0cec63d439f86760e7a018c33b00611a962888de10d4a285a515cc8510ed1e8e0e687a2942f15cc63f49d79cf605d24cfc511039a267a4e9cce510c9273e658842e9033279c2f984950e451fbe40c87ee88b310cc247845893570e046ef499f9bb205d24afc0f701b525560e681749287182c598485f8af2275a3b8c4c90a791a06083877084ef17e442f421b821235f210cc21904361a02120c5b904ee09023aac121077203f443e45b58b6a1d52496c7cd0e3124961e28b34924710fc6c5491f84ee0604661491989e218fc6704849807a025c03244258b9210921fdc075147905b61fd816c81170adc04545c38b8639aa2d3c5d90b4e212248acc15039a2d4a226c44d0d1521fe021887e8fff07743ff4731948a1cc2489c57d13a5233e0f28d6487670cd41d948cd8b8a2492395c2bd12bd194e329872a8e0700f438144db877e136a440c2a11cc91bb63768d568fb70e2c3ed487f83b235023ffc03d1c511f1601e8e088e63013450b4705874a1c12395c563133d084e10987fe8e07077471540d3854e034a2e3ce750b8d19de054822e8c37129c01945c796ca073c60e45af8ae215dc62545999862075c48f40338066248a069c0d317d516361888730867b15ec676433b86760cf447e40d985160362296c00f02dd13760e88dda89472d0459a80f916d5)) (q (ReplayFast.packedGroup 6 0x223c1a68bd3096e39ca09fc57b02ea2bfc0d7851506ee310c1d1813f05fa079429f8173896e107a09fc175039e057c57f81af0072041c03286a30d9a05cc0b78a31096e089c6218e8b17a50386436886e801f003c3b28019047a003c09f8b5f00322cac17e83191682284c5438a0f096a2db414580e100e614d459a423d801e1d9400c82fd001e0c641df85150af61f44676823d096a09dc0ec803f035e2a7c5628b0d01f6271a13bc019001e0c6417e823d04ee0bf40ec803f01f6019435186cd02e612dc1b2427783b200fc13b86cd0d46019429a8c8684ef057c0b9816f096e089c3de8bb4847b1f44007857b00320bf40ec8319027e2bcc5fa8b9901f6057c1b4869b10961ccc0f582c11891086e48d86491239003e09f8019001e2d7c1df85150af633b43e887a9027e00640078b5f150e2dac5b68b2b04362d0468c81210d521b042f3888f1669003e09f8019001e2bcc0e78a9f007e0efc28a857b19da1f44030823d0f522c3211ec69b1616086c72c8ac4843715ec3e8822c801f073c00741b780a21d52007c019027e0efc28a857b19da1f4400787a9035e1f442bd83bf1732311c02886710d3e1a841718c9f02ee02e42028277189e2f7c5fa80fd086a360c25083d7085a116c22b85ab033609fc141865d0cc22442007c13f003206bc01f87d10af61454030869b0d3e1a8464682e3193e086c116800f023e08f40db8c651a322e920dbc57b0fa208b401f80610d42327c35186cd0a2a36d407e8e7f074606da11ec57b0fa208b400c8b8b17fa2ffc028888f059205dc08e82fd0172218459e400f807e018434d8c8d047a003c4478384801f0e8c01f80610d42327c6da80fd0362003c64184b7036f14ec0db834c847b2e2c2c48bfe845b0e8c1df851519da01741f986db0a760d441a680170b620d8c26c886c84371a7c171869b191a1a8c36681af007e1f442bd83bf1732311c6248051086621941dc858902ee01ac5fa811f03d62efc1168c4f095a124410d815f179a30e40b7413f80320d146198019047a0c64562876505fa2a7c07d8e7d0d3604fc3998b0c827f04fc01085bc847b006411e834586ee2a1a11ec01918662c2c00c8345039e12f40ce8ab3105a08f21a2c019097a2a7c58681cf033a2acc0238d09047a1a8c1eb86cd019a0d3c08a815f06890d3e0668d090d360bf4650834f16262b142558109110d09de2de80550f561364202849f1036110413b422d8a2a15ec1df855f09b22efc26d8ced095618b419885d101921bb4336842c803305d400c822d06f22b52116c019045a2e4a285c1eb058108b6116801906f20c6455e89e30a3e01d43b28ad1152e03ec1b98ad3096a30dc56d8d2b00c500661bc817500322a14116876515c6057c47e888f07ca2ac44008d128033142c1bc89d5077e08b428f807506e6006454144b58eca15ec28a813f087212d41608027098a12fc2ea85568a170efc1af822d06320de43b2850b06e630dc01f851f00ea018434d86470a6a205461f87330efe124c33d450b8eca15ec01f83190a3e01d41b9850b15ee2b244638c370a6a39f40af86c3156d1dfe42f8ace8c8f2a6c5608d2315c1142e1df851519da0c6409f8439096a0b0401381eb0baa142c26284bf0aaf155c2fe8dea8a1721fc560401986ca0a6c1f284c5097e00644df877e858304fc01383bf0a2a33b41d28bbf0abe18c426c82c10aad12d609f8029004e0efc28a8ced074a14ec30685fd096a155a116c175045a0de456a83bf15b229fc4f1851f00ea14541b98ad30746142c56d8a97111e0b245558d8d186e0f5c0f4834d07e62af2285c9e30fb508b628f8075045a142c323837906e62bd44478ab5007e0b247568ae68c8f0de4285822d105e191c247867b807e073c03089bb095d191e1df85150af633b401f851f00ea0dcc46a867b077e14542bd8ced0a3e01d43d48373007e073c25785770c8d23561b9803f0a3e01d457b888f05922adc4638c37198e089c73c467b892a1ea4323cafd16ca191c33d8ac103d621fe0e08ae0905f0de4285822d06e62a6c4178aa30756123c28f8075111e0b245498a99198e34ec640804290c30cc46d84801896e21fa2e8c403081209da1bfc1cf007e018435187690d9a1a2438d880106fe39dc1e1450b8a160de4544450b86f208b42e88a8b0a1620be1df85150af633b43edc51f00ea1ea62de8017004223522e8c50b14f208b41d1851f00ea22341648a7b150204142e88a910aee17cc39145d18a3e01d41648a810746223453d81050af60cc425586ed0bd6116439383a3077e14542bd8ced119e2a041a78a7d00ba0fcc3d4883d0a76177422381f90c06166c26c855e869f03fc39942c987460efc28a857b19da0794598883d148e12fc26283dd137e0d3a116c17515ca05d44178373045a218401f837902ea147c03a8b0315862bc44f68a9d086a02c41d7857b0ed20b2438d8ab1040e047c2e88d97161117462e8864703f21f6a430c17515ca05d42198cf3111e0de45588ac310c22a72116c3730459225658187d916110d161eb8345112a027a116c22d02ea2d0a5a7c1ab00b52d0e5a183a319e52d0e3db8379160508b60ba822d15cb0de4580422d82ea33c424783ab02ea00fc1d1888f06f22ac40818cc71a761a6435185eb0d9a3a7c116482f86f22a12004c00910f915e62bc8b4f03a6) (ReplayFast.packedGroup 6 0x29c0fa8321177e1d2c107c2ad015b0de41b98ae0814f01f4059816902a6003c26383bf0a2a15ec67687d103c621c40b28cb3070a083c35a823b02f6060c73081fb014e2efc65589291ada1644056880508f60ac445988b9045e228a23dc6d708f615dc452822f11bd08ee0f1857b005208ea24ec88309b6224c3b040298a6e007c1378a4d0052062211dc23b06470ac44618873117508ee36b84e30aee13b459088f30ab213da107c153096e1f4415688c70dae08ec0da817b030639846ad8883041e0c1605a83608477054c10881eb04760c8c18285771a710e1600780b3077e14542bd8ced0fa2269424e85f91a7a127c0da8e6111060e1224fc01f03c60624012802906760f3c1b0449d866215ec3e883f389561bb2191cae717962d6c1638bee82d3003c1df85150af633b43e881e30092026c0fa8bbf0c6605a204dc0490fa201dc04d84db019502ce03e83bf0a2a15ec67687d1001e078c413853d071e0a7405983f3023a01246e3849d00ee1fcc191825e893b07d409789f4881b06cc730832381960c8a1f9c0b300fa003c2bd81e30a7a209c1c783bf0a2a33b41f982c1093a054c206449d8fa201246e380770fe6099409687a687e702cc00781e307e5115e207812d0ff90fce65d85bc816701f4007857b03c614f414e83bf016604740a9845707e60bc40fa8321177e0ab431685a70dae15dc46088f3119623ac46c826984d205b222bc153023a10361e38a5507f706d40d443f3801e15ec0f1853d077e145467687d1134a32ec0c58e61070b0efc28a857b19da07f45df85d91956180c1b4c59b081a0d82059c57b001e078c29e83bf009202cc1b481f505822efc0a481911a4218b424e43698166003c0f18dc70092209c1c7857b077e145467687d100ee220c3f9825f01960d6e09c882485f71cf465789b30c9e2642059c00f03c615ec29e83bf021e02cc160c57b03ea2efc31682fa8167003c1df81e31b8e01242bd8827071e145467687d100ee09943f980b2852b239432588e8835322c427a850706b5043e0248de9021d01de0248023005a01dc73081890466097c0f981a884cb01243f9823d84be220c20480cb016d043e0248ceb1976028c20a836080fb0efc28a857b0fa2003c4d2807d0f6e111461e80e3098e03c401185bc81e304ac22283bf19da03ac70d874b02a22382071c5150af633b40f1853d05920c6416082950ef902be11e80af0e5625ac155898280fb01741df85150af633b43e8800f03c6269408780f10632099400d8023005a01f4730818d0f86131c111832d10da084419d836901c60e121b4c00f077e043c07883190fa214542bd8ced04ca01f473081e3003600b43e1832d042201744d2818d098e21b419d82230b6e008c1b4815b01ca0e162f4855906c50da600781e30fa2043c07883bf0632099400d802d0a2a15ec676807d1cc2063402e89a5098e21b419d87c3065a21c41e3814701da1d2c33c8345069f0de41b98afc868b18844d1894f0ca6195c4d0431983c615ec125822d14aa0b0e0c0853c84cb0f1c1df85150af633b443889a50582131c2db886d04ca04e40a882990b220b0a132c3bf0a2a15ec676887104ca03ac2c881470587201421742c183c609dc09c87b481e30efc28a857b19da1f4400789a5049a0b24263886d0582003c1df87d10592093402e85150af633b40788283836a220c51e40f18a2a003c4d287d1077e15ec67682c9098e21b425b824d0506043c0f188710632003c1df87d1059201744d285150af633b4263886d0676093414181e3027205440a780f11c320af41bc8b1a857b0d1415e8973056a265215ec2c3057a259a1a2c93312920ae449d4319918e0eac079813902a2053c11d80f11c3208443a586d703d6124c2e083050a120f0a182c71b0e321da46468d070002014402f8a808593093428a857b19da078c29e8c8503160a54160c1f5025213f214ace610d8a049a126c5150af633b40f1801b005a01f403f8189032234f40da8e6103e60932141c00f021e01741df85150af633b43e881e310e2269413b84b7098e21b419d82651a8e03bc075874b052a047c0d2856119be07ac19681471c320a0c15d888105822c6c1648493091e0dd462942c98592074c5ba42c9892a2f945be819d18ad0b0647382c311910a0e46386d70756124c11d8cf9191a1c644de423b972a2e445c0819d1651043e1df85150af633b43e8800f03c6269403c8109047609dc0fa8129098e043c5df427f83c614f413b8a55036a1df213bca2b0a7908b62bd81f5045908f618a89c9015d08ee03c80490fa2078c10d80a3013610541b0802500aa39840c4422d977e0c1410840b3877e14542bd8ced016607d428e40b38166220c3b0421b80f2017411d823310da28bc43b88830dde14f20bac12f0c6a121200cc21b121d003e007801902ea3084116831917d22d4456b80350a3e0fec2bd8765171e0bf472d805101f6019434d8c8d1c22142c63d422d845a003c00c8c2316a22b5c0ba8c21077e28fc28f83fb0a2a079411e8c17074620f41f98b8f00a21ea4423422d8af6003c00c8c2316a20bf40838ad7006a2e3c02f869b191a08f460b8019001e2b5c0288a3f02ea308428f83fb0f5208b463d423d801e006409fc37715ad003e00c8175001e2bfc01c8b69027e316c1d287650af20bf41bb8c4307ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40d289af13222514134896e82db05b44a341a58cca13e44c7416d915626c44c9897104da05b20cac3ff0402062a062c515011a14cc1df8561034a33b401485370bfe183c00789a51b4207d43e8888306d2097a055c0ab0946025c0628bd48157060424a849315d60654055408d8af602320c0c3011692025c5de408d801e00a40f3853d011a0604118821d077e1454676822d0939086e4db89b50c92264204ec1a91312169410a876d0dee1b9c666821b013a0aaa046c00f011a00a40f383bf0a2a0aec0fe856085770c9c173830b0bca077a15cc3bf03ea07cc4418304811b003c01481e70a7a0efc04d83a3045a0234402859103bf0c9c49b409d9aee083a046c4db077e003c01481e7045a1f4429e84b70a2a33b404d83a3054205940878261064a0bbc173813901e6042c0a88149053e1bb42f2809d131206a42d282150dca1b9c36f8ccd03be02341a382af979a08f61bc8aae83bf14f425b809d035226240b2851f055e08f449e81df00be1a6c15882b581ca2e64624873317e90ac61bc84931d210abe00c85090557241465c88a8821f220c5ac825e813700a408a857b013600a4007823503ce0efc29b810e81370efc28a8ced0052003c0f3823505de0bb4181809a85530c8c27186d6850f131c4d283bf0a2a110c1cd82871a790a9615682fc850f102c241409d869e0272141c01b1bb9038602e80e0812b025417e427f803637a2126c50509f623b2056c0ad05f908fe1e783cb085108f6334865d114e240c4c5867712d508be32d822f137219944ca423b92f225a44b7422f8cbe197432b8992843722b433b8908841f191432e8996835306a410789730cd225aa107c6450cba25d20d4c97b120225b44be82df12dd064e1a78be7189d05e60ac8147062608f20b4c3ef013d0126024805d00f21fcc716414b8b9236f209ec13d05720abc4bf413d92c20aa44b3413b80aa2092078c2ab1301039e15a82a512c5038e1df855900620f241b340b791e613fc47540b381660bf203ec311061a1582018c5b119b500a61df800f0af6078c014807d006208b416082c280fb00a4007807d077e14542bd8ced0fa2078c43889a5078e02dc08e805d01c612dc263818109d621b40a88211067619fc04e899b0ab213c2071c1e30af6321407140b780fa0bf404a8029078e003c0f188710af60efc03b84b7098e06042db84eb042202dc276822f0ab2218404e83450a6e20da05bc00f005215ec438807d03c601dc0c084c709d6084411f84b705fa02541e383bf0a2a33b43e889a5028e02dc29b80e708a608bc52640e7832619f409a841910da155205bc67f09c602765b98c6b17ba06746274095812a2dac0828b34812b041c0808bd480ef0f1c0f1853d04fe29540a983fa806300a400783bf0a2a15ec67687d103c601dc0668233110600c404a857b001e078c0c08139077e145467687d1029e05a410840958fa20efc28a857b19da003c1198883019a078c03b8049104e0e3c3f9835b04bd00c63e883bf0a2a15ec676800f005208cc44180cd03c601dc024807d05fa269410d809d1966104c05980310dde08ec6b687970f1a17e42ec82db0e7100c63e883bf0a2a15ec676800f0466220c0f180770092209c1c78095006102ce72385b916d500a603e82fd077e14542bd8ced0fa2003c0f189a5005207d41908bbf062218b43a58633055a0524059811d049a0b242638e1a8167012409d853d08c21daa014c00f03c601f41df85150af633b43e88871134a02cc05b84b7098e00a408e805d049a21b4437833b01e2047417e814f0272054470d82bd1c32029c0728c471892124462740e5907606740624029801e0bf43e881e30af60efc07280e70d8a00a410582ac81cf078c2bd8c0b027a039c0a9402983c61b140148331055904f60f1857b18160c8c65980e7849a03aa072c2fd028a051c15686c51966039470c80e7057a0aec09580a703a6220205bc0b3001e078c03e82fd077e14542bd8ced0fa214f464280e303161b1408e8e61055a0cc40fd8bbf08ae32aa059c00f03c60efc28a857b19da026c3e88077029e04e40a4820f036a39844418824814f2dac4f88b6c813321b4075409582f206a203ec3bf0a2a15ec67687d1001e078c03e80b3098e029c08e8049016e024c04c817d03020254119822d110629cc1cb8d6d10ea17e42ec83ff034a097c4128409027a10a205bc00f00fa029c08e804901660efc28a857b19da1f4405b81f5177e0524319813b9a7a01ec1ef80a0816f003c03e80a7023a01241df85150af633b43e881e300ee02dc196813b0296220c41281f3034102de00781e30fa20efc28a857b19da01f4053811d00ee012405989a5041e06d40d98e610506220c0658d6d014210340fe80b684770f7c69e40b78a2a15ec6768bbf1956189c09c85b5016d083e02487d1077e08440c481390292009472a8413050e05a641281f2814f003c2bd83bf02d2029c0fa832106322efc3a5820e814f01f40b48153001e02cc2bd82b100fa003c65980a702d2054c05984c7077e14542bd8ced0fa2269410783310d6a08ec73081fb081e04b45df88cd0ff9083e00781e310e2083a053c07d02d2054c00780b30af6029c158c181078e22d20b4c57b001e02cc0b481e30fa20efc28a8ced030208b4119849c845f1e143cb40a7801e078c438857b077e) (q (ReplayFast.packedGroup 6 0x31345cc81fd0c4607c44ae40f5801e01142b580c586ee2c42022c56b1899009601481e3001e15dc012860f0a6e06546d0838b0712091c2f58201036607f415882fb02a2051c0ab86dd008a03e41e1871d0e321d1c116814b06c6135c0d080c500f608fc575825101ea33ec5ba425186ea2ad211fcc8d047e0dd452b423f812e03f45bf87591551068607680eb1a8e0b44147801b034108b602a8cbb05a20c4c1af825e8403078c3078537032a0e341c583890bfe003c12385eb04221f9c394818b03d601141fe8e33030e37b426b80ab091a03e41e1854b018903e61be8b8718ee259473840c587861c6c34780c516ee2ce45bd8b4701f21162062cda5012e2f8407e8bba81570bec05580c4830f33140c340258c1e14dc0ca838b0712003c1238d37004a08042598362840309341e1871b0d1e1da43078537032a0bec0a3838b0bfe17ac52e822d047e0ff40768200849b12542498c50847f0b940a8823785620bea116c5eb05a60b440c8801b05620bec1e181470e3603ac3b4868f040300cc05b86b901c102be26f8186804b17fc01180251976297416883fd01de02ba0c3c14b1b460d9a0bec5ff0fce062c1fe8e33015f00cc03dc8f30eee2362014c0af00f60e940f18c0b005105ee12d885a816b07f448c407d841613c203dc1e3046e078c1c9835f0a7a13041c980af001e01ec6b68321016901ee057832d0642220c6b6853d098e1304605800f1be605ec03e818702fa13ac0aa843d00f6213c37e407d815e05ec03e828306420cb46b6853d098e13040a28159029e0264132815319660aa203ec6b5098e01f2057c1e3015d060e2d18637049616140cd40af8a7a131c264817b001e060c100891f03260d1442080af0159060e29e84c70982003c1088cc50306092c0cd84f08307003c29e82111af2131c264822d030505ee0bd81e7046f14f426488fc845b385c0cd417b82f6079c1c9835e82f705ec28c81e70a7a131c427839d098213241c9800f1b860c9c11680b503be38f40c38231198a07dc441836707a21fca0bdc1e70a7a131c2648dc3064e05ec116c3270a7a092c0cd822d042235cc15d8182845b092c12c832719aa060e1a2819282f7079c2a0838f0a7a13041c9800f016a08b471e40b582f606d431d8e61030602d4597422d83ee331402b8362843b0e4413e420f9af60d020fdc57f0c51069e15089148313197c10740318b8a00c20c0ce9b07c505360e886a4825b01740d340e38f5212c2060c267018102861dd880a8137275c62e83b91741024e5db8093078d01ee03d83df0dde0282040c1070e5d01f60f1853c80cf252c49d864912910086280854f19c1003e0078871004223f2014c14f02b211a2013c54f06c5008601083a5001e209c01383bf0a2a0cf2013c021001e131c1d289a5077e145449c87d10bfa1d9c3b78d3d05f2009c355402180ce12840148067077e14542bd8ced0fa2003c4d280811662209c49c8d3d098e0a1c2058441088601f4240802700420cfc0718327025a398471e4081801e00a403387d107160efc28a857b19da079c4d280810a7a368430785ff0b36102c2cf848302ea1eea040c3bf0a2a15ec67681e7134a131c29b8081050a363c14982228103370c193838b077e33b40408327077e18d4318829f0b360bac2058139090502061c5838f077e2384240855d027202041ae809a808b00ec022804114f5043e1df84db06be043a033c067064e00a20a0cc49179a2d7c5fa82c71731038605b8b9b179e2bd45fb82c716c102de57b869d16c5026e37782ee80cf003c01481e700ce1f1c43889390fa2026c05b802b032502de4d283bf0a2a15ec6768827098e03845988d3d1272079c3e3886f07960efc28a857b19da34f4201801f03ce1d8401280b7028215840fa82b9053e08c417240b785c205340c482dd0855026e00789a5077e14542bd8ced0fa2019c41384c701c224e40148b3103ce1f1c04d80b701e605042b081f5053e07ec1728235030107ee28a857b077e003c0f387c7104e24e407981410ac207d44d28ced0fa2131c0708b311a7a09c443783d305f608dc055414183ce32ac2568141045902de00780670052079c3e388710326026c2bd80b7018b0af410e40b7801e1f441df85150af633b4033882700522cc469e809b04e221bc0a4823e8137003c1df85150af633b43e88067104e24e400f8029166234f40f387c707fe356c0c48403004a0d82046cb4116d62cd450a8b2a80cf003c01481e7077e145404685ff0a6e14cc304806705b224a40c581fb0ac1019e014808d0c1e0efc28a853319da17fc00789a50c12031465582510b36079c1c583a30a6e0654256807d00ce100c0a880ed013602dc155861a834b128c13480971c6e014455940b7849a02da033c029011a183c1df85150a6633b42ff800f134a18240628cab04a2166c03e84ad03ce14dc0ca809b07460e2c0338403034a03b40558193057b0af4479866711b10af6334846a834b0524216416d988e124462440678052023430483a303260efc007802903ce023430480c519560c3c299860f0a2a01f417884ad0a6e065404d83a3071605b417080ed043a00cc033898509e62512033c577034a128c134890712b6019c71b42ab8ec2013c1b982698946025c71b804117ae2ed43aa8bd4843b2394471866511ad05b615082e50292) (ReplayFast.packedGroup 6 0xfc61640d983a60362077c3a50c2607946af8c0b0fd101163208045136e0c541238d79045e2ccc10840e79aea1e22069c9b71be6091c062c183045d02b64f58950813f287400e8b8e808b26dc6f98990803319043e8801d003202dc0408045013e19043e8801d003202dc1d282fd16a22cd41138b6d001e2dc43118b5f0c82034c25e856b138a20844be409f808a003c00c86410fa200741b98b6316ce124c2b78b6316ce188c1d2864101a639a2040c4a70221011602280ad1b6e02b40228081013e30cc54f409f815a011404080c5076e188c04f40c5801e0312040c6410fa2007402280ad027d011605686410fa200745cc8c49001e313431183bb182e011404040ad801e19043e8801d00320dcc05640d38bc218dc123892e815b02b41bc8af6816f0e94309811903ca302c17940ad892615dc05680b7007e034c0ec84af01cb0de454d40d386f22b8205bc37915a502d61bc8afa815b0e9432086131abe11fc0f283270bc213442d48344813f15ac040c51303e21efc6a9854c80cf17cc0404047848e26da01dc3bb02be144c0f881cd0d0500964ff8ba4803f00fc6d240198fa2190400c801d001e007c17e80250076011c199837716162c345888e45150d00ee56b8c2516a2308c01d81070be60922012cc4716be05b462485f308660094040401f8c821f4400e800f0aee00641b98641003e34dc1e1871b0ed21a3c033809d13be02b204ec3791505019e6068c1b18322de45a64019801e007400c806706ee2b5c5888a9f12b22a1a033cb5f15e6305c5cc89ff1899006600e801900ce0c9c007824700fa027424683731a6e0f0c38c8c8d013e0de45418a9b15f602be0f8837e81572444524892a814b31545cf8afb1a322fe204fcc1f171a1d64569409d801e15dc022856b16222dc46198c2880cf0c9c0f28019001e02aa00fcb1b06ee093200cc00f00320e8c0f283270a7a27ac2a084c5068a14640cd83ff0496077a00cc01d0542003c0f283270a7a12dc69a8637068a0ffc2d48d5b05de134c0cd821101e6045409c81510292042c2ca826103d60fdc0d4809f003e289c02f869b056a006403381670139027e2bb82b10435023642c8a770bb6207a03ec73d05f601f43338655139501f617d873d133a19344cc407b8a6e293413740778216068a020c10b01d900a62ef82d10c31009601a804115e5007e0468b6c803b00943c9819300520094306861303c6007c03b820b065a062c3be80a5035a00747024077803e0094253814f02aa1d3c434401f8052009430983a503c6003c055801f0a7e145c03b863b09dd01de108818b0efa395c5f18a54803f003c0f180ab0c26091c00f84c1013e01f417e807b0422247c156845f09c21cf403b407b801e02ac1238e5700f6129c39e407d813e130400f800f03c602ac2bb807d042206d403d409f8c2617f414e817b0d8901f600781e30aee130400f80ab0c26219c72b807b8c1a184c0078247094e138417d88d300ee36b452a83e90b86094a03bc23b01ce03c2012c83f032600a4012807703c621e41968327001e082c0c585b3014a12cc03e40778052009443c8327059e078c007824704de177403b8159028a053c07680b30f820a54331865111f501de43c82cf048e056427081ff0aee0ac447c402583c6003c01480ab004a02d4108863d09de027c05b4025801e00a412381e30156009405b8c85108601ec17e80e503c6210c00780f902a20bf40f18843001e162c2c785df055a01dc11980f504221ca4662836280f7091c0558577015e034c17d815100f603bc07cc4530c32062c65d85870c760d8a077c14702a2162c2c785df01da054c6e380ef01eb06cc0fe863b02f2008c1b140ef8422331427240d386ee2c6a057c247049a0bec0a8814700f602bc14e85df10ee114c13f40af81da02bc3b140b7801e091c0f180ab04de177c2ee80b705fa034c072c4e105f6074c05340d385fa078c0078151028e0ab4076891f0166084431f84ec816f15dc15882fb02a2051c03d80ed0ec60dcc057c0af0c4626744c380d3121502be5f98b66804b003c014824703c602ac30785ff004a027c6d0853f190a210c46d851701ca06cc0fe80af016e04ec02780f501f201ec0778268816f003c014860f0bfe078c04f8843048e02ac012853f0a2e03940d980af03fa368405b8147045903961088729030d02de0078247046d027e01485ff0c1e003c12381e3015617ac25b801f098203942468151028e055c04f80b7028203142b5807b034a058c52d8a2d033a284a0a0c4c114a22bcc0b18140816f15dc1b98d3707861c6c3b4868f016d027e11a8dc119d6027c725829f079a096c69e40b7898202dc0a58163844602620a5ca53141634ec51440e181d603b41688282816f00cc05b845901c1039617d82b102da039408a82351b820334725830902b5039607280a681570b7472e832e804b00a430781e3001e091c1c4838b0a6e36840ca802501ea03e446d80ab02a2338c0d980ef034a01ea055c537001e091c0f1860f032a236c6d0838b071217fc0d081b303fa04ec05580ef9a8e058c16880ef01da008c094814b04bd058e65d82e5029637e209dc2e105a6052409c8cbb0626052c057825f02c604ec00d8190834317fc00782470fce062c3be82d107fa03bc055417d98d2124463740f983c6003c123817d1892))) (q (ReplayFast.packedGroup 6 0x11c05140c9877a16f420284a10f560d7c00b805710a2137c1a8858f07161e7c240812f07aa388c06485ca81c70e8c071415980f2027a071c3bd06be038a0abc51103ae1dec005869b03d6323444285d6813b0f041af809c82ab0f5c66c852882a303942fd860509861f744368831080634ba04cc3bf06be042c07284c3099621b404c8bc11d1d03960268da106a2043c1c58040816b2f0403f87dd03c2111402086d11b1d02960f08df6813b136c1df84a1080a1eac0ba84d9019216b46c14033813a00cc1bc8ad31536029457d803f1aa23532052cad3001e2be464d86a309aa2be43d88ad280ab17b410b8339066e160a019c0330fa2029404e837915360ebc5708107016a2bec0048af900aa217438d40558ada078c1d7836d15e227a44f383c31a722bf42468af70afe03342028def0b7a0ef40fd842d00ae015469e85cf04be321431740b595c2003c57c8599010e26ac59f40a5813a00cc0528379155e2a6c66387690e361a6c646836d15e20eb42b68d3915ee16f40278756814b0de45578ae115f62a6c01e800f075e2be42cc89ab0fea021c5b28ac0806700cc04e81e11b860c9c2f58dc1051230bc1bc8a9b15820ebc07e80a515f2003c3758afb15fa144c49689e6814b14440eb888b0ae600142df4033813a02940728151014a08f42258033198e1a6c01e80b506f22a6c57c8ac1075e14440eb893f086a1f2c67f800b18222bf2072c0a501ca05461bc814f9536270c57c40e582a2029411e836d016a03941d783ab172e0b145ce40e5998e1da438d803d06f22be449f85731a722d92052c0a501ca042c0a78151820608f20a7c151198e1da438d89e70d36144c1d6837915fa15fc304856d1a761e6422688f481cb003c05a40a5889600cc0528513075a054466386a30d361a246468155086a053c3458013038607c4072415595821d645c44151970635a4557414f886a144c1d68cc70d3632343e6868b0372003468380e4814b003c1b681e115f62f446228bf90d3a10d434d8207191a322c08f87c9173e029402883af06960ef42508405037e06e424184cd08620e2c3f288cf092a31620a5c7b90d361de20a2c4bb02e105061998e44827f354402f413b8292055c47140098ae629d2001c0fd0362000c0044111875e21f207cc3a1101e347a07acaef131903c611c816881db04846658d3881a71ac467b40c583aa26aa061cd3105ea326a053c511014e1dea060c115111a012c066894307da16ec1c48353085e008c3ea8362817f14846e240b78aca09aa056c1d7010f10cc24780868157348c34d86928153052423340a7800e11b204fc1150b7502362fb81050e45021e0838d3f0d010106094828f0081021617282a480f712dc1c14075894a340a033c60b0e69016630e8cb109960d52022c1e30ee100960148025008a0064007864100b2188c30983a30f2615ac03a8067015a14e41b2407585fa2a1c5958d8702222d044af8b3480cf00a417e80190c82076404f8ad71b0e04445f482c71785016630982fd001e2dc43c98d871852300c01f81d901f6019434d8733175501160078641004a091c014801900b2188c2b580450922296c3988b0b184606bc495820b05ba01f202cc00f0c820094123802900322dc4634817d0866019c320800f00b221e419384e105fa02340ec8c2880b3003c320807d107e0b7461485c1035e2c42012c01901d2003c03a8623004a021402280590b8a01ea02cc641139a198432c899d00b2272a012c0750c4600640148641001e021402280a70922296c3988b0b004a308a042c56b00eb00640748029001e29bc03a808500f605f2042c019001e02ac29e89450992249a03ac00f005229bc00c80e900ea01ee1f283a3105236ea03ac029001e2dc4634817d086601d4033c1e503c60bf4614803f00cd01d600c83a30c82003c4f5853d0152132426286b5124e138202ccb2d0d6a13146dd402980f6188c2498028808f132466140458c82034a014c56f0a3e01d4320800f008a011c123801d094e05644ce815111ee190404282b7054e25f44c385b30051011e2b7800f008a0db400c83a30c8220fc02380590b46178412b8cad0a762144278405982b20d12023c18307fe108c20e8087082e25f445789a71ab626b44958059018101163208045008e02aa043c41d069901ee2bb80190756124c320800f00f6072c0f180870156080c10282470a72245c17d89af07fe25bc05b816b16a5021e03d81e3039615dc00c8087094e0eac249800f016e2ddc5ae85f3018502de1e1871b0ed201845e2803f111e2f1a055c641040a031410d407b8aee00640438493001e01ec3c984a7015501ee00780190926021c2bb83a30c8227ac05b85eb011a00ac06180f101e62fcc03d884304ee293400d881f06a901ee24980b70c82023405585eb00f609bc0a383910bbe02fa061cb7716ba1c8c082888f167102fe07880f301da2fca055c0ab128902de29e84c9015625140ac893c8157069c60a8b5c815306244628994810f15dc00c800f016e20fc15083a30c8207944f583270c46124c0228085933a05440ab814711ee22bc485826d05ee02a418b86f9059a030c05f8083010a021c4be89a704f6090402c80aa816f15dc1d58493001e02dc1bc8a8e816f003c00c80b7111e03d469d8379163103d60078379157503c61d58da50e46) (q (ReplayFast.packedGroup 6 0x1c06a80df01da028c59140ed81da0ebc051877502d503be2898e3e81db028c54640df8fa20de400380d50d7e037c4e18abb1b0e2b3404b8a3b0d361ccc4198b1e81bf2a3c0f8814d0eea29fa06aca8901be03545508ab5007a003c58b85730a22075c2df84af0bd6123404e8b1b01c715f419886ec81ab2a8406f800f162e280c54485730a222fb456c894301a9037e5508a8901c6037c58b8ab5007a2c641d6851303e2002c0e7883f15b1038e06f888f162d037e58c8aa113862a2206aca8915ce2b1c055809d1629033e2cb806a819315fc25280ee8187126469240af8256374a056c119094e10944ab879513a1029e420855b0c120baa02ac60900a9028e1f2829b06ca26fc25384bf098a0f941d18425194a291a04cc7dd031d023619585cd05d500ce44d8247112d00260cb86bc800f00cc1bc8009000d01562bf89a8808f17d402a401f81fa10d40234007803e029c1b6800f150a2a745618b05000e12542478b091606244c2f580d503ae14442b98550800f2b0c21a83af001e2c140468b03013215d458480d50a221a541ac8007001a055a04cc099158502361d781211cb2023405140a786da007c0538495091e2252053c01f001e2c1454e80af0ae60ebc0078b051a760f0c558831f0e35007e05380af017e007c1b680ad153902fe1b68b06803f02bc1d4836d13da2a7456180fd003e1254584857f0e622b5401f813e803f0db40618ab106da3a342b6801f15a9029e05780a706da2c1c54e80ad06da2c1c61e8ab1198e1da438d89e716121a8c34489ed0afe1cc405f40c3998e1a8c344836d107e02fe3df8ad4815f0db454240a787520db45838a9d014e2c0a056c9c31609029e2b6813a8133054c1e1800701bd002601983790011021e39684d50eb9011e28981d305160e041d340458976267a014c61505260b92004c7d1001201140148047010e02642b985630aee2c94053809d1639029e19380a7157212ac06040a7820600f434c85eb07e502660148573164502360018727017d011e3e88009008a00a40238099011a2a9405180ac811b027404680a3075e112c0538dbf1592144406a80d703ae2fb434d871b15b61ee41e181e10fda15f458d40a793ee14445f68adb019e2adc081878f01c9028e69c871b0ed2029a046c09d13f60ebc58e808d091e34e438c8e591596033c4ee8adc813301140148aa71646030c1d78a01091e34e469d871b0e322aec3b48e5919362b340678ade808f1f44004804500522a3c53c8a8d008e027454540478fa20ebc2198d390e361c641468c8d0f720034432806914fa047c04c8a1714fd011601480471262027401480450ae62a92022c045010e15cc05181070ac62c742bb8b25066212ac37685eb0d3200f45018ab8810f15cc54640478052011c53c8a99154a077404380ad813a2a8a023c047013b02740644047875e112c0238a03015a2a0455f88c711de03b2056c3af008e280c05680a303ba021c05740a3820e0ebc58e80a3159502b65468a8b14fa17dc07f8722808f011c54088c706de2ab2023c0470442023655c836f1639011e5468a8b011a29ea022ca8f164602b458f4029801e2a9c5478029008e07941d783a3001e158c2bb8b27119e1824512850d008a12dc56f841f039e00fc0d5800b03d63922023c00f01860ebc0078a01091e34ec55d818113ba2b7a014c00f151e011c2b1800f0192003c576810714022c7c247843300522c9c198888f157600f439785eb09561cc44d4867f108235bc09e4047801e2bb408383af008e2b3405180c2808f003c5768107008e030e0648b1e808f05a4392810900f20f5c02340af918e2c744d58ac880131f4407181630012030c1d6816d1b7e02bc2478ab71546331c28981f10d361a2c6468d5c815f0eb40ba80af107e3a0c0bc416d8012030c085816d02f6123c58e89c3154505ee1d6817502f234ec2b4817a82f3270c55c416d8896079441f80af091e2c6c55b8adb0afe040c2b681cf118102be0b680af02eb0eb47418a9282db0eb47418aaa8187223c4a180c1091a05b455280c3152d05b61d689c302d72b740b3c5131219054e1e1871b0ed202c41488da481c71f4453c80e3151a15a40a98a8b02c7151c06440e38ada054c0718a8a82a70eb409dcd390e32047664681f11aba276a004c44b02c604ec0a983ad0a8e0474004856902ce2b2c5528a05014605d2004c3ad0a8e059c0b58d3b02f2123c004817c82d72ae40048aac82cf151c064816a823b058c09d8a8102ce2a342b68a810896054c53e843510322a442bf8a7b00e604741d68799176504ee0b183ad0a8e04ec0b6856900122ab469d848f02fb0324463416d82da05ee2a38ab90ada05e666387690e3634e40bac0c9163905b6162816b907e15b4225820f075a05a455b8aa31a9e2b6a0b4c48f0e4a34ec6d283d7007e2164555413b82c62a0453d810502762a342b485f70e460b14545413b950229ec0828547019220fc5458a7f0866089c40c8a910afe12ac2b6848f0e4a25bc1eb813b12a5059e53e83ad0189058e0b1844b1406059c00488ef157e10d40b4848f0ea2231a0b4c569075a0f9c0038da482cf15a45408a7d0bee03fc39187511515058e50183ad0896223c5528a8d140a2b2c5f880a30ea22c72051cd2302421a6c393800300be116400082b30fdd011e02587e104f2) (ReplayFast.packedGroup 6 0xb6401a831313c2033410480c714d2043c534810913c208cc127832d0092056c0c5811f043d031e11d84ab018d08260628239061e003c16c803504120c4e0078d26825f00d418040c7860208da04dc3b5013502963e88115064e031c052815b025e3982187c0c502e90c2e1998b54818b003c185404f809e031217dc3330f9d09ce50482fa8013003c1858d2706160abc16c823d00120c2c028830f0d36323464583130476040c47e8405058a0814139811f092e0bdc11b43139916323447e82c50f42081404b811f04e50c3e01b877a847f17ac2f78913046d08f618581748013002418582ae80130c2c11c82d9061605d41638205047a08fc1dc803700a214443bd81d704121a8c34d869f0dd208ec26a8c8d14120b8c08182f705f2162411b829f023e048c25583310216383400487908413043425383b900a214443bd81d70d461a6c34f8689191a0b8c2c4811f1ba60a2466480130f7211c423b820910c202e402d85090a06301a104c237095a16bc4a58209136d0c363128cbc826304c4203430b86ee0b6217dc73705f50bde28881d705ed01160228200861317dc17643058be217dc12940b582561f4405a43038a22075c2df43018a22075c2f785710b7d0b0e10b82c30bde15c44a040d78772080406b8d1885fb014435b42fb8bde15c429142f98bee18942ce42f78ae21f1212bc5710ffd035e06b86a8843b0ccc5dc41998842117410e825703310bd625d82f383a2248202cca4d00b1033e4ff826c800b27fc0c44001877607c445f81d7000a000406742f19d3a0a7a16cc2d904fd0bbe09085d30ff200343d942ed897600e40d784dc823b0eec08e4059809a0162131c1d905d9030644780c081b303ec06c408b84c6022a012c46f004908761cc821c80ef111c03b412d86be04b2176c03d0a59022e17b808a85cf30ec05842e5818a0a7a0c8c2470c6e178c231418d831a215c0c842e1812e09240da85d302421e0a16fc449178102d622280b51b1d0b76436804085b707c437442d984de12e412042d390a6060a0e6c1d303e2144c346406583ba0192042c1cd0109028625b80de810b057c0504007800e0212059c007016502560038094859b001c40e42c9800e36d2161c00712490b0600383c4857b001c25142bb800e249a15cc0071c6d0ade0038a36856b001c51942b3800e29b2158c00713dd0ab60038a648557001c63942a9800e27ca153c00714710a960038a66853f001c17e429d800e283214ac00716e10a460038a108517001c5b74287800e29aa142c007143d0a0e0038a6084ff001c543427d800e2d0213dc00716e509e60038a6e84ef001c52f4271800e2882137c007161d09b60038c2684d7001c62f4269800e31b2132c00718e909860038bd884bf001c1bd425d800e2daa12dc00718cd09660038a5884a7001c6354251800e3192126c00716d9092e0038c708493001c5864241800e2bca11fc007149508f60038a4e8477001c6234239800e312211bc007189d08d60038b988467001c528422f800e2f5a116c00717b5088e0038bd48443001c559421b800e2cd210bc00717b9084e0038a2c8423001c626420f800e31ba105c0071621081e0038c68840b001c5fa4201800e2ed20ffc007171507ee0038c0083df001c60141df800e2fa20e1c007146907060038bfe837f001c5fe41b9800e30120dac007158906ce0038bfa835b001c63041a9800e31720d3c00717a506960038afe8347001c61041a1800e2da20cec00718b5065e0038c628327001c585418f800e2c4a0c5c007182d06260038c24830f001c6154183800e2b5a0c0c007184505f60038bc282f7001c5a84179800e30a20bac00716bd05c60038a1282db001c5c2416b800e2eaa0b4c007174d059e0038b8e82c7001c5d24157800e286a0a9c0071741053e0038a9e829b001c595413f800e2ea209ec007175904ee25e80de822300f40e040ff8da62d2a073c25904b9038e3678a7081bf1e8c3658954808f326c351868909aa1a6c0ed851102be22dc66487b90a5207bc02340d5940e05c205fc62b018502a60f8886281471c043eb40758a221ee46cc403f88720e9406187a11cce0fa401f404f85160754729403f8b1a290a003c373000d002e08c889e800f0de4051800706da2bc2003c37901461f440038af500162a0c54d800f15f215cc01f8aaf007a013c2538af70a22075c2df8bb10bd6038c57e404f807a16f43d082c5009e047c04b8110807f003c57c89e901522bdc01f8213158202ac72f8ae0807f15cc569803f03b612bc5d8848d15fa03341f482e900ea393a054c3e90fd5002e54180a915362bec2b683ad017e2b4c0f1851303e20c74557803d0016074c570868702321c1457e849301cd02fe54d83ad02cd02a6541814f15f5028e0038379014602a43e880bf06da003c06f8573153a0ebc2888d8701a902fe0038379014602a405f83a901fe037c3c9836d150a2a740b38ad481ff02fc1b68a8513862a7206fc36d160903564f68a8515862fb456a83e1156200f404b8a3b1b4a1a8c24684d517d502a61b68b0081470de400387d101460efc00780d505360f941b284a70eea005c1b184d90faa10bc52080a881471f44003837901aa037c0518a790d7e0a6c00b877506ca0f941d08d87015a30fc5498aa7154a14c454b40ed83ba31fa06fc7d106f2)))) (q (q (ReplayFast.packedGroup 6 0x92a01bc1b503be06e40ed8721097615c4450402785520a9c13b82c70425005e00b8d23045e24d40c44017840224d40ef40158012270400b809d004209f40d08335076a014c013825d086a0054010827d0436002400b89c1013a06840298027057a097421a83b5066a00dc13f4027938202740d08335074223441f2821b00160a7c07b877502f5005e0048027002e008412e827d049a0ee401c82e500470fb40258353019a22341df81151286027c07880231a66133a01cc27f049a008413e801704360af406d4027804e002404d80170042097413e81a105920cd4029801585ca250c04f817b00e209fc01c8014804f005c010802704b9005e00483a1111a0024126802104fa048413f83e5094e0e844e0800f043600a41df84db05360d943ba801702f60d8c05681af09b21f5414f8821148210bc1138467026e0a0447f402998960682013c21b04fa093423281a08043003c01382c5018a002401384450782128409881090256334420084870c6200846c38a03005200d40448009006a01643ec81d70ce21a8c366803500d1022602c83c1088a04ac24587d901d2003c02680b51cc21f741a98299058602541eb8071176e331c112871e80b30f04222812b09161f641298059016a15c414f8305060500a601383c10942002466883f90fb20b140108d871406064c0c7822103ae06942f787e3076a014c351869b09aa1c1c115857109d214aa013c00901d200846c38a03001e009c166802904d20ab4141826104b609b41dc810304de331c0bf86a30d361a7c08f81230d9a1bc464682e30b42038402881af02ee02e405e80890c8212ac198857d1c1a1bb414f85eb03b2089c0b782cb02ba0c6a044c25b198e1a8c366843304ca1244669808902be073c0b740e1801e00a4062c26f00d70dc413540298042009c0eb8009005212ac198857d140603a403586ed0bd60b34049c0610d461354043c511061901ae01080270012361c501802f059a075c3bd86a30d9a0dc438481a28053009c00480211b0e280c166805900d600a203ac217030e089c099406b859a1dec35186cd00d30c0428881d7030e2fb427d892080b3094c0c085711d4900c61b8819c805309240c98221031e10cc08185ef1299009e00480e90042361c501805d001e01340138269054a098412d826f077200f4081817f00be047c34d86a1191a327c2d081eb0052099425583310afa0dc413583bf00d61bb42f580591b0a0e341eb856106a6189c265861c8053040c01e805f0d42327c219804d09222de4669829f07ae042c16f889106a63a3c0754027801201340748d8700ba003c01383bf09b60d7c01484ab066215f403586ed00b20e2c1c6803106a6132c59b861d024e189c2b0867d0b9e07ca018cd870dc615f419884ab01d20f741f58031166e158433e812703ea3882014c0270012361c501800f00520a7c04a85110042075c0048d87140601a403180750d46135417c4029877e0d7c0748d87021600a4072810f0996130c16e40758a2200840eb800901d2361c501822304a615c412b8c07053e12dc0724069832603141104027804200246c38a0303ae1444013857d005e19c435184d501360dc40ce82f9053e042c034402f832600bc0d24069806a19c43b48068805f09241108433007a040c06340278a2200840eb80091b0e280c0078041066a00bc01a8671004e0b0c34d83b105ee092a017c02f032501060cb81a705ee0672017c2490082063a013c37103250086013800904fe361c010817b001e0a2c12e87d904f617bc1764021878204ac2508445090e18c46688401091604240988297016a1f74730874b0532164c0498020804f003c1458c4b1382068401384ab066215f437685eb005e05ec176827e805f312c00481a1004e0cc425589c10afa1bb42f58171077e361c12e824d08660ee4501800f009a01ac14f809503aa021c03a8013005e21340a2875d0e6e1cec3698c9f1992116c15183d7030a208a017c05d1b0e01641c681d5086600ba03ac7b900ea1c9c25b838308b500be2f5802f0afa12ac09c814901c207e42b0862d0c4e1aec4e740e18fca1e9428284750fe2169c3fb4087810e1e640964087805e1e2c10185090f0d01ae19884ab0afa0544376406980a21a5c354806900d6047c0f588610f5a02e45a7402f89f601d2013c009138205c462581a104f615c41268d8704ba12442f7827f0a220bb40bd8041004e03cc0858a63010e0a7a013cd871406003c013861f012a1e72013c3bf1b0e0c9c0178029021e364414781f51c76008c013402983c20c9c6d08231099600a4620402f805e21ea020c4910bde10cc1dc827300f631e2017c04d077e01041c58891005e0d42020c1e11a8e0104730810f028e08c40708c40828b1fb40964133835e0512096c511192104262228132818f0cd41da814a818b0bdc0c74037806e01cc28886f30e220d6435486850d9201ac0de8716817f05f41768220805f01741ee83eb0822146c1cf802f025a0662024c6b105f5002618788fd009203141208035001230f410280bf047602c43508c9f086a03f418980cd047e116c1eb8d82817f033417483e9017e030c3d083ff08f901260628009019a0c3c007823906260b640288035018e012410240c781561d54432829f04761aa468887691936062a024c0c504720c3c00488fd001e) (q (ReplayFast.packedGroup 6 0x14401e83a3002e1a6c34f802d191a0b8c14f837100b6274c01380bb017a081c163858902060aec0f782ff03da042c20d86f503ca0c9c18b88bc802b000c017801902f2005441f82aa802b0064017800302f2002c01e877b03ae1a8c34d84d50d12021c28881d700060acc4fe83710eea009c00a8206805f07c4004402d8d3e1acc35186cd035e0764015c22701aa098a00cc00903e2000c011800a80130024000802b0032002c1bb8d268057002c00483bb0ea61aa43b48cc70032000412d8a191b0e0dc40fd826b058e027413440098032000c00582ab0972002401582c70b4207bc3548d870ed2331c103402b897200240018279001600f41078027076a1d1437486a903ba076c3b4829f02f2017c05a8096804f06b410782870139002600482108033002c00787d10032005c34d8c8d0e8a16840d6820f013a008e1bb8210802f003c6638207002e0a7c6ce847304221e4c0bc401980160eec3a986a90ed2331c1bb8019047620fc00dc9ff0301006600583bb0ea61aa43b4803d002e345c14f4017872a002c253811313a6025c2a28205058e08e2005c00b002e003c1058241003620fc0c189d30031006e00b8241001620fc0c1829f0016005c120800f0416006c1f280a11a25006e0c1800f041600666a7819280170084137850f0a8e005c120801b0326361c1f284a70742025c011818f0e060a7c19381190e6a184400582e1048e092409a862303360062011c017004209bc120801b0326361c0da83a107ca143c682829f03ba03b40f486a30492135452185eb1d11006e010801b1a9e060a00dc017004209bc120850f0fa20eec011809d0492006c0da81f105dd006e00b8021007a151c137802306ae02dc14f83270aca040c085801b0f321e4412f85810e16190416a401b804209bc011801b01e9008e01e802104de005c05b829f0482112c1548083034a008c0da80b5005d008e21a89f9175d0086001820a80331dcc46e4017897209bc1a188fd002e006c01083bb066600642b181f10a261f4c34584e90145006e21a8433036a0b141244019802e0f641a188fd004200f400c81b507761d7a00cc34306660b141248019031e276c7228701053e2ba41a440178fa2008404182a90326129c1d28017022604344918219053e006c016810103a6008c09d82d28047078c434818c802f008428981f10666020c00b81b5053e174c1ca824880430d0c004820a802f088408881b4802b0be42f685f5191a00d40288a090eaa16240098339066e04941fa81c68007003c0018009002a09bc50c809d00d50056010800f000607ec0048269002a0a2c1378051006a1d5429a825a802b003c0018269004207ec130828b058e09ba001c009000600ac3a88015004e0a7c0ee8021002e02cc01180370ce21a8c34d86891916013c01840378326069421a8335076a0e1a011c023036900ae0158021002a00240018027053e077401c86a30d12005c059869b1916013c01b40278012000c2508017002a008402080cd022a027c03881d7006e009c0d883271c29010600a81d70006002400a804501d2027400b8037004200e4013843501fa1a8c26a8041008d00de12c809d006d011e0c18193044207140d24045802a075c00489430056008400a80170006011401c8047086a03f435184d501d20274020c035018e021c54a8040808f096404e8030808b00244a1802b0006005c00a82b10326088404e80fd086a00f406381a4805700240018021004f070c0da809d00470dc40d940038006005414f81dd0042005c05980630d461a6c3448c8b00460704027825080470054001829f0156000c00a829f03ba008400b81bf036a17dc01a80928007009c00a800903ae000c124802306e206a2001c02b02420ee40048027002e00540118003006f00c40c9402b8012009c4a182a1002e005401081c1056e0ad40df81df07720b2425d8046804f005c00a8021004e0a7c0ee802b00721a6c6458037015608ba01bc0731d323524128402b802a009c14f8021040203b435184d5053e008400b81bf0bee00540ee8086804f005c00a8009004e0b3401b80e9005608bc021c221036e088a015c0151d3206240ed802a806f005401380210402077c0ed84bb10921a8c36682f30369009e00b80150042002401380e9006e08bc11082fd044500de00a81d7002a07a4015c021002e0944164801510921a8c26a8097007a0c04063824b035212ac19580870bd615f43764027838208040df81b503ae014404b803d08660ee415a82b710921a6c34f86a1191a0b8c64f8a6303720cac2c485a1024607ac0f6814b03c215f472487df03561d6c18d40178012005c468801507420f94005829f03ba008401c86a309aa290c2f584a7004e02fc01b8073059a1a6c6458c8d0d9a227c079804300a235ac08f849b00ea00ac522850d04ad010e0c18043060500de02281de804f0a7c0ee8439009a014a00bc0090742223400483e5094e00540108037053e009c02c80ab03ba00e435186cd0d36092400b818880b3077401c86a30d9a1a6c0da81df002f06bc25d8016804f077401c86a309aa009c00480e9074201341f88d0d09861dbc029c51101f100e64248671044100de01080150012009c07483e507421cd408c86010c1617ac348843b1a1e00dc16680bf012e017c351869b09aa1ccc0eb81890f02) (ReplayFast.packedGroup 6 0x143c002824d000e04841dd800d00321aa435686b10d822f2435382fb002200bc0ba82d704f60a7c25580c0803300c4432400d803e0004145850f000a0934003812101a20eec225821b057a179c41c8617001a205a009c001000a0934003801f077607c428980130436223c01081748027007c0f88001000a093450a8007800209f4003817b000200b411e804d005a008c00f80010516159400c81eb00ba0014126843302e227041dd80031cae039c009829f0216078401981f71cc2067c0b0807f09861f74149808c806707840268129060e0b7c03b81fd0131004e2fb81d50eba04b439b801301fd00b641f8001004d00660008019107e009e0ba837704fd00660008005049a10cc00f83bb051600644c686b103e2009a00cc0010516008c19884ab0c82001414e8291003e0ce419b80190bea17b42fb87150dee09140f887fa80330004006828b0aca09341dd802d006607c440488030cea11d4406806f09fe0064354402d805a00ce0f88810805b00b40f88812805b19bc0f888088047007c000828b0aca0014126800304f6160431185ef0066000414585ef000a0934248801f0c461594287843307761c3413987470e261524273866a800f000413e8165000200141268433003e0eec00181f10a26057c011829f021600b40e581d1000e0a2c19380a700aa09ec311856b01de1d043a186d50e1e1a9c0e48813105600bc1448e57023e35f4114402d8a2607c41dd8683001a00b2003c22502be007c28981f10002001412684330776000c0e581d105160c9c62080a7000e17ac304828904f6072431184910db21a2464f86a70e1a115435c802f10aa169404540318002014413f402d8a2607c41dd8806804f1d4c13f4023803e1e8c34486af03e20004002824d08660eec6ae803a80430124431401f8006000414a4019851a38e2002c001000a006413e82c51b9d0066000827f000a01440018001052a0eec19981f10a262f2437f4005800a002400089c1013a005e1b881a08013000413f400582ea000600080050032002400b889d0325005e00c80050002005c2a38009003e00fc447803c803f00140048001113a0064018400980120884010800904420064111800510660ddc1574019800a002400c801f04020884162802186e2069a00fc009003200841104019804600640da82a9002e0eec002801f053e045419384a1019a056c052811f1112060a011c021000a30f415380cd0942005c1dd81f113fe1ba40ef81d3014a0a7a010c03501621a6c3638016803330f4002400180320004002800904c209bc01088d11a4d008650c836b04d612641f48425087210142de879f0186109c02b8311019500060008037002d000600b8021000209ba010c019004200d400b8005187a0b9c0fd40218032002413040198002005e010800500060024116820b006a11bc01388d1187a081c0f7843501fa223c06382aa802b07c406983b2800b001400c80151a321aa436a802d0046005c0208039039a0a7a01cc00902fa3464354876901ba00e2020c0050032005468c86a90ed200b401180171cfa0a7c02089d300710106004803906ee037415740158046005400c8041002d00b601180150032005c016804193fe077a016c019002a00140168023006a346415f86a903021da4390825b111e001400c8035057e00f61bb823a805b00d400480430401008e0028015003200d402880170012008c10080d7057e098428982230f2608741574023800a005400c8017005a008c1f68d691c0602ca01bc00104b5008e01a83bb0046346421b82bf0d6208ec2898b3a804706fc0118204805b005400b83e9006e00040fd8e8d005a0bc4102403787d2001400c8d1902421aa436086d501b2380c14f402d874a046c60e861308a1001600b8009045e00140c4803704a200041348e8d04723a740164037802a070400c803505ce005a002c017000a006200ac019002e005401b800582ca001201bc009002a08bc01b829f003206246d783ed06ee08e201bc015006e094400c8035002e041c61d805e802b00dc00a40399c4a033a01bc0170012361c253801b055e00dc08982f0806f002425c82608037043421f889905d2288c51782d10d89005600c8017001200541118a0304760bc40048223185e006a00ac019006a005c01b829f020e005402f40378032014400b80090fa200e408f803d006e188c02081f10a2627fc0008d5502fa09842b1801c8083005c00c8c2f140627fc011818a807b006400b83bb0a8e00240858861019a0b6c0858329039600f201cc01700320eec2c486ad0d4e00bc01b83290d521da433881cb02fe03cc2a38009007200f616080a700a900e600b80190776162435686a7005e00dc35487690ce2151c03c89d9185e280c6c8863900aa008c2e340378012085c5018023046d00be2198478803300241108249002e00bc09081b5140609044ac8e9d0032060a017c00104de144c0f8800904420eec03688890d62060c746824105f63a740c9802d81ba0a7a011c3bb0a2601243ac4017802e0086010800300450066617829e802f0084001803500a2005c00c8755041d0066001801900960a6c1034019801208b200bc1ef0012280c1164015823a1a6a005c0b7053d0026001800b005e00540d78009192e0aaa004c003005e002c00a81af02ca0acc4fe80190012))) (q (q (ReplayFast.packedGroup 5 0x31fc25c86a30d42008c26a8c9f0a5201ec6c24027853e009c005800f000e002408384b90ef2008c351869b14061a24645804f0041009e00180350011004e005800f000e000c0978008801700cc001801b001200ac1bb800b00461a74081810701fa007c14f81590041002e00480350866143c351869b0d3e1a8426a89f91afe00a43598c9f006e002c0048377004600342198035000a0ca41508013004e0cdc19c84ab0182007c08180390bea17b43a686e10dea14c41228845089e02440478267042900e625580c1003e040c287845b07ae15942918553096e076c2448016806f17bc2b38cbc8057001c0018031107e000c00d8009000e00cc0158031000a005c447801f0ad6073c3f186a30d9a1d1c49084e919f500ae0018031000e00ac30487d1004a00240018037002e06bc0b98a24806f0e8c0f384c910b220d42a1402b8066001c004801b00060a7c01b8023005620fc00b402b874606bc4f281d90d461a7c36686b3111e00ac00f4037801200d40a0829e80670064016c03300061f4404e802c8067008c1bb800280630ddc011402f8972008a016c371001900a60088dfa8003000415c402780020a12012c00104e1008e0008234804300040ff401f800205b200dc00102d500660008168802f00040b340158002058a009c00102ad00360008152801300040a64007800204fa002c0010279000e0a78001800200a40008005000609344198026800b0004002825c8007002400680050002000c12e81750d7e005a001c00300020a5400680050002001c12e801b04f9001e00384370666263435880a8801b000413f800d000a000412e80131b0e0ddc0ba4013800a000412e84a7000e000c14a846f0a3e09f4090801302ea0f941d08015053e04640dd873504f6064430885670c4616044858327026a066c03e4015800209f44af827e8027000413e827f00a20c2c003400d8002086a003c00700020a2c002800104ba0e94001829502ca129c009827b001a047c13a821b002a09340908623004a09f421f810d1b36361c0898243048e14bc0ba829f097a25da00ac00d023e004c002800104ba129c1d28003002a04346cd8c7d015e2d141678485082a1e6a00ac001001a047c002825d0f42068419a816504ea086c1ca829f006203dc13e400d8002004c002825d00060a540068395053e00c40424013800205c400182951382001412e86071d0e032451184b7053e037c10d400d8002093413d80050002097425380250ac6000c14a83bb01de1d2435887af04fd001e0038001005a0a2a003c00102f50016000801f000a093400381210866003400a81a0801b007c00080130516) (ReplayFast.packedGroup 4 0x154c00f80fb002d00460058015074212a463e80210006003400d8009006a03ec032869b1916006421b83b70a1e36e400886fa801f002c1f280148003002c00a81190376003400d8019000a188c00385670016005408c83a10012129c1f28d870322160447b888d000100360048013003e000c01a800d000a003c003851103ae1dec35184d500160054001857106ee14947408022802f050c0104013801e001c001800d000a15c400980170976038c17a4013801e001c017800f000e00340028571001600541f885110ffe075c14f832703c20464009873f0d2a361c42440138ae2149429384b70bd6065417584ad0c85003600580150952003c003800900321f44012800306ee008c009867300ce007c14f81d719120032009c009002e003c00384bb186a000a006cd870041002e00480290046009c015800b1286007a005c00b001e001c288802d00320024019869b076200343508c9f0d4613540148023005601340eb8013000a15f4219802706561f4408184ab0dda17ac0aa845a8067002c00780070012075c33880028057002c00780070012075c0018035002e0184005800f000e000c35186cd05e900a6005800f0972001a013c29f004e005c005800f000e0c240014027805a0064005800f000e0a7c2fb8027003e041428881d50012)) (q (ReplayFast.packedGroup 2 0x2c00a80010012129c12a829f000e007c0e98004800f00040058015094e09543e880250102045c06683db03c60074434820d10d500160058015094e000412a829f074a31f40108019086e23c400440018012001c017800d0036001c2878003001200d4005801500020a7c0ee800f002200142b385f10e06) (ReplayFast.packedGroup 0 0xb400580150002000c1f280308003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24452 : (runProg 6 (evenMask 217) (s24452,get4 s24452 0) p24452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h85 h88 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4394,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1236 88),(R Z6024 u68 68),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2197 108),(R Z7374 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3194⟩,⟨⟨Z455,Z4670,Z455,Z455⟩,⟨(R u91 Z1428 91),(R (R Z6720 u68 68) u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2429,Z3317⟩,⟨⟨Z688,Z5243,Z688,Z688⟩,⟨(R u27 Z1572 27),(R Z6850 u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2662 52),Z3632⟩,⟨⟨Z924,Z5659,Z924,Z924⟩,⟨(R u37 Z1882 37),(R Z7042 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2906 u104 104) u116 116),Z4118⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6140 u71 71) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7531 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3211⟩,⟨⟨Z509,Z4730,Z509,Z509⟩,⟨Z1500,(R (R Z6742 u68 68) u71 71),Z1500,Z1500⟩,(R u108 (R u80 Z2468 80) 108),Z3376⟩,⟨⟨Z739,Z5404,Z739,Z739⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6877 u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2768,Z3716⟩,⟨⟨(R u91 Z977 91),Z5751,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1936 101),(R (R Z7137 u71 71) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2953 57),Z4190⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,(R Z6501 u104 104),Z1357,Z1357⟩,⟨(R u101 Z2313 101),Z7721,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3264⟩,⟨⟨(R Z589 u44 44),Z5098,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1517,(R Z6769 u68 68),Z1517,Z1517⟩,Z2574,Z3443⟩,⟨⟨(R u80 Z809 80),Z5462,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6924 u70 70) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2803,Z3820⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5854,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z7205,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4266⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4610,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1394,(R Z6617 u104 104),Z1394,Z1394⟩,⟨Z2374,(R Z7774 u104 104),Z2374,Z2374⟩,Z3280⟩,⟨⟨(R Z644 u5 5),Z5163,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1545,(R Z6829 u68 68),Z1545,Z1545⟩,(R Z2644 u116 116),Z3563⟩,⟨⟨(R u65 Z859 65),Z5591,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u100 100),(R Z6995 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2856,Z3891⟩,⟨⟨(R u88 Z1132 88),(R Z5974 u68 68),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2150,Z7281,Z2150,Z2150⟩,(R u121 Z3142 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4407,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z6062 u70 70),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u108 Z2205 108),Z7385,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3199⟩,⟨⟨Z475,Z4690,Z475,Z475⟩,⟨Z1447,(R (R Z6725 u68 68) u70 70),Z1447,Z1447⟩,Z2433,Z3326⟩,⟨⟨(R u80 Z698 80),Z5296,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1591 91),(R Z6855 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 (R u36 Z2666 36) 52),Z3656⟩,⟨⟨Z930,Z5721,Z930,Z930⟩,⟨(R u101 Z1889 101),(R Z7058 u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2934 121),Z4130⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4466,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1328,Z6196,Z1328,Z1328⟩,⟨(R u108 Z2272 108),(R Z7544 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3240⟩,⟨⟨(R u27 Z518 27),Z5038,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,(R Z6748 u68 68),Z1504,Z1504⟩,(R u80 Z2477 80),Z3384⟩,⟨⟨(R u80 Z753 80),Z5412,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 Z1647 88),(R (R Z6890 u70 70) u71 71),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2778 u38 38),Z3743⟩,⟨⟨Z985,Z5816,Z985,Z985⟩,⟨(R u37 Z1959 37),(R (R Z7149 u71 71) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2974 121),Z4210⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1378 91),Z6522,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R Z7743 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3268⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5120,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1521,(R Z6774 u68 68),Z1521,Z1521⟩,Z2586,Z3449⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5492,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1737 u38 38),(R Z6931 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2827,Z3825⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5869,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z7240 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4286⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4626,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),(R Z6621 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,(R Z7806 u104 104),Z2379,Z2379⟩,Z3284⟩,⟨⟨Z665,Z5177,Z665,Z665⟩,⟨Z1549,(R Z6834 u68 68),Z1549,Z1549⟩,(R u52 (R u36 Z2650 36) 52),Z3572⟩,⟨⟨Z896,Z5604,Z896,Z896⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z7001 u70 70) u104 104),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2862,Z4058⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5992 u68 68),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z2156 108),(R Z7312 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3155,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1249 88),(R (R Z6071 u70 70) u104 104),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2250 108),(R Z7514 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3203⟩,⟨⟨Z484,Z4706,Z484,Z484⟩,⟨Z1477,(R (R Z6730 u68 68) u70 70),Z1477,Z1477⟩,Z2438,Z3337⟩,⟨⟨Z704,Z5369,Z704,Z704⟩,⟨(R u91 Z1598 91),(R (R Z6861 u68 68) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3665⟩,⟨⟨Z934,Z5734,Z934,Z934⟩,⟨(R u101 Z1895 101),(R Z7118 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2940 121),Z4147⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4482,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1344,Z6224,Z1344,Z1344⟩,⟨Z2276,Z7694,Z2276,Z2276⟩,Z3251⟩,⟨⟨(R u91 Z554 91),Z5082,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1508,(R Z6755 u68 68),Z1508,Z1508⟩,(R u121 Z2525 121),Z3390⟩,⟨⟨Z763,Z5432,Z763,Z763⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6906 u70 70),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,Z2792,Z3754⟩,⟨⟨(R Z1010 u24 24),Z5840,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1969 37),Z7177,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121),Z4238⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1383 91),(R Z6540 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z7754,Z2342,Z2342⟩,Z3272⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨Z1533,(R Z6795 u68 68),Z1533,Z1533⟩,(R Z2590 u116 116),Z3508⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5505,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1761 u100 100),(R (R Z6951 u70 70) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2839,Z3841⟩,⟨⟨(R u21 Z1102 21),(R Z5875 u68 68),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2106 121),Z7255,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3100 u116 116),Z4299⟩⟩,⟨⟨⟨Z406,Z4642,Z406,Z406⟩,⟨(R u27 Z1403 27),(R Z6626 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2386,(R Z7811 u104 104),Z2386,Z2386⟩,Z3293⟩,⟨⟨Z670,Z5184,Z670,Z670⟩,⟨Z1553,(R Z6839 u68 68),Z1553,Z1553⟩,(R u52 Z2654 52),Z3603⟩,⟨⟨Z905,Z5635,Z905,Z905⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z7014 u70 70) u104 104),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u52 Z2870 52),Z4086⟩,⟨⟨(R u21 Z1164 21),(R (R Z5999 u68 68) u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2160,Z7350,Z2160,Z2160⟩,Z3173,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4438,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6114 u71 71),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),Z7525,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3207⟩,⟨⟨Z504,Z4718,Z504,Z504⟩,⟨(R Z1495 u85 85),(R (R Z6737 u68 68) u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u108 Z2462 108),Z3353⟩,⟨⟨(R u80 Z713 80),Z5400,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z6872 u68 68),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u101 Z2734 101),Z3689⟩,⟨⟨(R u27 Z945 27),Z5747,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z7129 u71 71) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2944 121),Z4175⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,(R Z6264 u104 104),Z1352,Z1352⟩,⟨(R u101 Z2304 101),(R Z7709 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3259⟩,⟨⟨Z565,Z5089,Z565,Z565⟩,⟨Z1513,(R Z6761 u68 68),Z1513,Z1513⟩,(R u52 Z2553 52),Z3434⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5452,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6915 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2797,Z3811⟩,⟨⟨(R u21 Z1044 21),Z5850,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1973 37),Z7183,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2982 121),Z4250⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4594,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u91 Z1388 91),(R Z6606 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z7768,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3276⟩,⟨⟨(R Z639 u5 5),Z5144,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1539,(R Z6800 u68 68),Z1539,Z1539⟩,Z2632,Z3522⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5568,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u36 Z1773 36),(R (R Z6984 u70 70) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2850,Z3868⟩,⟨⟨Z1112,(R Z5962 u68 68),Z1112,Z1112⟩,⟨Z2135,(R Z7269 u104 104),Z2135,Z2135⟩,(R u121 Z3132 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4658,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2406,Z3312⟩,⟨⟨Z678,Z5190,Z678,Z678⟩,⟨(R u27 Z1560 27),(R Z6845 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2658 52),Z3616⟩,⟨⟨Z911,Z5647,Z911,Z911⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7026 u70 70),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2887,Z4102⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z6018 u68 68),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2170,Z7360,Z2170,Z2170⟩,Z3186,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4395,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z6026 u68 68),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u108 Z2198 108),(R Z7375 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3195⟩,⟨⟨Z459,Z4678,Z459,Z459⟩,⟨(R u91 Z1429 91),(R (R Z6721 u68 68) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2430,Z3318⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨(R u91 Z1580 91),(R Z6851 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 (R u36 Z2663 36) 52),Z3637⟩,⟨⟨Z925,Z5661,Z925,Z925⟩,⟨(R u37 Z1883 37),(R Z7043 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2929 57),Z4123⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6146 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7540 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3219⟩,⟨⟨Z510,Z4906,Z510,Z510⟩,⟨Z1501,(R (R Z6743 u68 68) u71 71),Z1501,Z1501⟩,(R u80 Z2471 80),Z3378⟩,⟨⟨Z742,Z5405,Z742,Z742⟩,⟨(R u88 Z1641 88),(R Z6881 u68 68),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2774 u38 38),Z3718⟩,⟨⟨(R u91 Z979 91),Z5752,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1937 101),(R Z7140 u71 71),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2955 57),Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R Z6502 u104 104),Z1358,Z1358⟩,⟨(R u101 Z2316 101),(R Z7733 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3265⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5100,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1518,(R Z6770 u68 68),Z1518,Z1518⟩,Z2577,Z3445⟩,⟨⟨(R u80 Z810 80),Z5463,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1712,(R Z6926 u70 70),Z1712,Z1712⟩,Z2804,Z3822⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5857,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7207 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3029 91) 121),Z4270⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4614,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1395 27),(R Z6618 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,(R Z7775 u104 104),Z2376,Z2376⟩,Z3281⟩,⟨⟨Z650,Z5174,Z650,Z650⟩,⟨Z1546,(R Z6830 u68 68),Z1546,Z1546⟩,(R Z2645 u116 116),Z3564⟩,⟨⟨(R u65 Z866 65),Z5594,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u100 100),(R Z6996 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2859,Z3959⟩,⟨⟨(R u88 Z1134 88),(R Z5976 u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2152,Z7282,Z2152,Z2152⟩,(R u121 Z3143 121),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4410,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z6064 u70 70),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2207,Z7386,Z2207,Z2207⟩,Z3200⟩,⟨⟨Z478,Z4694,Z478,Z478⟩,⟨(R u21 Z1455 21),(R (R Z6726 u68 68) u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2434,Z3327⟩,⟨⟨(R u80 Z700 80),Z5309,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1592 91),(R (R Z6857 u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 (R u36 Z2667 36) 52),Z3660⟩,⟨⟨Z931,Z5723,Z931,Z931⟩,⟨(R u101 Z1891 101),(R (R Z7060 u71 71) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),Z4131⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1329,(R Z6202 u104 104),Z1329,Z1329⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7545 u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3245⟩,⟨⟨(R u27 Z522 27),Z5039,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,(R Z6750 u68 68),Z1505,Z1505⟩,(R u108 (R u80 Z2480 80) 108),Z3385⟩,⟨⟨(R u80 Z754 80),Z5414,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1648 80),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2779 u38 38),Z3746⟩,⟨⟨Z989,Z5832,Z989,Z989⟩,⟨(R u37 Z1960 37),(R (R Z7150 u71 71) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2975 121),Z4218⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4538,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1379 91),(R Z6537 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R Z7745 u104 104),Z2329,Z2329⟩,Z3269⟩,⟨⟨(R u80 Z603 80),Z5123,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1526,(R Z6776 u68 68),Z1526,Z1526⟩,Z2587,Z3491⟩,⟨⟨(R u80 Z815 80),Z5493,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1758,(R Z6948 u70 70),Z1758,Z1758⟩,Z2829,Z3830⟩,⟨⟨Z1095,Z5870,Z1095,Z1095⟩,⟨(R u121 Z2096 121),Z7242,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052,Z4290⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4630,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),(R Z6622 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R Z7807 u104 104),Z2380,Z2380⟩,Z3285⟩,⟨⟨Z666,Z5179,Z666,Z666⟩,⟨Z1550,(R Z6836 u68 68),Z1550,Z1550⟩,(R u52 Z2651 52),Z3578⟩,⟨⟨Z898,Z5606,Z898,Z898⟩,⟨(R u36 Z1822 36),(R (R Z7010 u70 70) u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 Z2864 52),Z4062⟩,⟨⟨Z1148,(R Z5994 u68 68),Z1148,Z1148⟩,⟨(R u108 Z2157 108),Z7343,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4419,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1254,(R (R Z6072 u70 70) u104 104),Z1254,Z1254⟩,⟨(R u108 Z2252 108),Z7516,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3204⟩,⟨⟨Z491,Z4710,Z491,Z491⟩,⟨Z1483,(R (R Z6731 u68 68) u71 71),Z1483,Z1483⟩,Z2443,Z3339⟩,⟨⟨Z707,Z5393,Z707,Z707⟩,⟨Z1603,(R (R Z6862 u68 68) u104 104),Z1603,Z1603⟩,(R u37 (R u21 Z2716 21) 37),Z3666⟩,⟨⟨Z935,Z5735,Z935,Z935⟩,⟨(R u101 Z1896 101),(R (R Z7120 u71 71) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2941 121),Z4162⟩⟩,⟨⟨⟨Z35,Z4486,Z35,Z35⟩,⟨Z1347,(R Z6261 u104 104),Z1347,Z1347⟩,⟨(R u37 Z2278 37),(R Z7697 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3252⟩,⟨⟨(R u91 Z557 91),Z5083,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1509,(R (R Z6756 u68 68) u104 104),Z1509,Z1509⟩,(R u121 Z2529 121),Z3415⟩,⟨⟨Z766,Z5436,Z766,Z766⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6907 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2793,Z3756⟩,⟨⟨(R u88 Z1016 88),Z5847,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1970 37),Z7178,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2979 121),Z4239⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4550,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1384 91),Z6548,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z7758,Z2348,Z2348⟩,Z3273⟩,⟨⟨Z621,Z5129,Z621,Z621⟩,⟨Z1536,(R Z6796 u68 68),Z1536,Z1536⟩,(R Z2591 u116 116),Z3517⟩,⟨⟨(R u80 Z819 80),Z5506,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1762 u100 100),(R Z6957 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2841,Z3854⟩,⟨⟨(R u21 Z1103 21),(R (R Z5954 u68 68) u70 70),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2109 121),(R Z7257 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3106 57),Z4302⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4646,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1404 27),Z6662,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R Z7815 u104 104),Z2388,Z2388⟩,Z3300⟩,⟨⟨Z671,Z5187,Z671,Z671⟩,⟨(R u27 Z1554 27),(R (R Z6840 u68 68) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 (R u36 Z2655 36) 52),Z3613⟩,⟨⟨Z906,Z5636,Z906,Z906⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z7015 u70 70) u104 104),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u52 Z2871 52),Z4090⟩,⟨⟨(R u88 Z1181 88),(R (R Z6000 u68 68) u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2161,Z7351,Z2161,Z2161⟩,Z3174,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6137 u71 71) u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2259 108),Z7526,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3208⟩,⟨⟨Z506,Z4719,Z506,Z506⟩,⟨Z1496,(R (R Z6738 u68 68) u71 71),Z1496,Z1496⟩,Z2464,Z3372⟩,⟨⟨Z716,Z5401,Z716,Z716⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6873 u68 68),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u101 Z2738 101),Z3690⟩,⟨⟨(R u27 Z954 27),Z5748,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R Z7131 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2945 121),Z4178⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,Z6282,Z1353,Z1353⟩,⟨(R u101 Z2307 101),(R Z7710 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3260⟩,⟨⟨Z567,Z5090,Z567,Z567⟩,⟨Z1514,(R Z6762 u68 68),Z1514,Z1514⟩,(R u52 Z2554 52),Z3436⟩,⟨⟨(R u80 Z806 80),Z5457,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6916 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2800,Z3814⟩,⟨⟨(R u21 Z1051 21),Z5851,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1974 37),Z7186,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4254⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4598,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1389 91),(R Z6608 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R Z7770 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3277⟩,⟨⟨(R Z640 u5 5),Z5145,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1541,(R Z6801 u68 68),Z1541,Z1541⟩,Z2639,Z3524⟩,⟨⟨(R u80 Z826 80),Z5569,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1791,(R Z6986 u70 70),Z1791,Z1791⟩,Z2852,Z3875⟩,⟨⟨Z1114,(R Z5963 u68 68),Z1114,Z1114⟩,⟨(R u108 Z2144 108),(R Z7270 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3136 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4659,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1424 91),(R (R Z6714 u68 68) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2409,Z3314⟩,⟨⟨Z679,Z5191,Z679,Z679⟩,⟨(R u27 Z1564 27),(R Z6846 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 (R u36 Z2659 36) 52),Z3618⟩,⟨⟨Z913,Z5648,Z913,Z913⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z7029 u70 70),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,(R u88 Z2889 88),Z4106⟩,⟨⟨(R u88 Z1232 88),(R Z6020 u68 68),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2193 u44 44),(R Z7362 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3188,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4402,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z6030 u70 70) u71 71),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u108 Z2201 108),(R Z7376 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3197⟩,⟨⟨Z471,Z4682,Z471,Z471⟩,⟨(R u91 Z1430 91),(R (R Z6722 u68 68) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2431,Z3321⟩,⟨⟨Z690,Z5294,Z690,Z690⟩,⟨(R u91 Z1586 91),(R Z6853 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 (R u36 Z2664 36) 52),Z3641⟩,⟨⟨Z927,Z5689,Z927,Z927⟩,⟨(R u37 Z1885 37),(R (R Z7045 u71 71) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2931 121),Z4126⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,(R Z6158 u71 71),Z1307,Z1307⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7541 u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3234⟩,⟨⟨Z511,Z4917,Z511,Z511⟩,⟨Z1502,(R (R Z6745 u68 68) u71 71),Z1502,Z1502⟩,(R u108 Z2473 108),Z3380⟩,⟨⟨Z744,Z5408,Z744,Z744⟩,⟨(R u88 Z1643 88),(R Z6882 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R Z2776 u38 38),Z3722⟩,⟨⟨(R u91 Z980 91),Z5812,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),(R (R Z7146 u71 71) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2956 57),Z4195⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1363 27),(R Z6503 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),Z7739,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3266⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5115,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1519,(R (R Z6771 u68 68) u104 104),Z1519,Z1519⟩,Z2584,Z3446⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5490,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u36 Z1726 36),(R Z6927 u70 70),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2805,Z3823⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5859,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2064,Z7209,Z2064,Z2064⟩,(R u121 (R u91 Z3038 91) 121),Z4278⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4618,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1396 27),(R Z6619 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,(R Z7803 u104 104),Z2377,Z2377⟩,Z3282⟩,⟨⟨Z656,Z5175,Z656,Z656⟩,⟨Z1547,(R (R Z6831 u68 68) u104 104),Z1547,Z1547⟩,(R u52 Z2648 52),Z3568⟩,⟨⟨Z883,Z5596,Z883,Z883⟩,⟨(R Z1815 u100 100),(R Z6998 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 Z2860 52),Z4050⟩,⟨⟨(R u88 Z1136 88),(R Z5986 u68 68),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z2154 108),Z7286,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3144 121),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4411,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z6069 u70 70) u104 104),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2211,Z7512,Z2211,Z2211⟩,Z3201⟩,⟨⟨Z479,Z4698,Z479,Z479⟩,⟨Z1470,(R (R Z6728 u68 68) u70 70),Z1470,Z1470⟩,Z2435,Z3331⟩,⟨⟨(R u80 Z701 80),Z5359,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1596 91),(R (R Z6858 u68 68) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2700,Z3661⟩,⟨⟨Z932,Z5724,Z932,Z932⟩,⟨(R u101 Z1892 101),(R Z7085 u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2938 121),Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,(R Z6204 u104 104),Z1330,Z1330⟩,⟨(R u108 (R Z2274 u100 100) 108),Z7555,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3246⟩,⟨⟨(R u91 Z541 91),Z5040,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1506,(R Z6753 u68 68),Z1506,Z1506⟩,(R u57 Z2490 57),Z3386⟩,⟨⟨(R u80 Z757 80),Z5416,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6901 u70 70),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,Z2784,Z3747⟩,⟨⟨(R u52 Z999 52),Z5834,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1961 37),(R (R Z7151 u71 71) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2976 121),Z4226⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4539,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1380 91),(R Z6538 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,(R Z7746 u104 104),Z2332,Z2332⟩,Z3270⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5124,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1527,(R Z6777 u68 68),Z1527,Z1527⟩,(R Z2588 u116 116),Z3495⟩,⟨⟨(R u80 Z816 80),Z5503,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1759 u100 100),(R Z6949 u70 70),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2830,Z3833⟩,⟨⟨(R u21 Z1100 21),Z5871,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2100 121),(R Z7249 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u108 Z3094 108),Z4294⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4634,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),(R Z6623 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,(R Z7809 u104 104),Z2381,Z2381⟩,Z3291⟩,⟨⟨Z668,Z5180,Z668,Z668⟩,⟨Z1551,(R Z6837 u68 68),Z1551,Z1551⟩,(R u52 Z2652 52),Z3595⟩,⟨⟨Z901,Z5621,Z901,Z901⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z7011 u70 70) u104 104),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u52 Z2865 52),Z4070⟩,⟨⟨(R u21 Z1160 21),(R Z5996 u68 68),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2158 108),(R Z7345 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3166,Z4355⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4422,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6090 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),Z7520,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3205⟩,⟨⟨Z497,Z4714,Z497,Z497⟩,⟨Z1489,(R (R Z6732 u68 68) u71 71),Z1489,Z1489⟩,Z2449,Z3341⟩,⟨⟨(R u80 Z709 80),Z5394,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,(R Z6869 u68 68),Z1606,Z1606⟩,(R u101 Z2729 101),Z3668⟩,⟨⟨Z936,Z5736,Z936,Z936⟩,⟨(R u101 Z1897 101),(R Z7122 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2942 121),Z4170⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1350,(R Z6262 u104 104),Z1350,Z1350⟩,⟨(R u37 Z2285 37),(R Z7706 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3257⟩,⟨⟨(R u91 Z558 91),Z5084,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1511,(R Z6758 u68 68),Z1511,Z1511⟩,Z2537,Z3432⟩,⟨⟨(R Z776 u71 71),Z5441,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6909 u70 70) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2794,Z3758⟩,⟨⟨(R u88 Z1026 88),Z5848,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1971 37),(R Z7180 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121),Z4242⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4551,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1385 91),(R Z6570 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z7761,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3274⟩,⟨⟨Z622,Z5136,Z622,Z622⟩,⟨Z1537,(R Z6797 u68 68),Z1537,Z1537⟩,(R Z2593 u116 116),Z3519⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5507,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1763,(R Z6982 u70 70),Z1763,Z1763⟩,Z2847,Z3861⟩,⟨⟨(R u21 Z1104 21),(R (R Z5956 u68 68) u70 70),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2112,(R Z7266 u104 104),Z2112,Z2112⟩,(R u57 Z3112 57),Z4306⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4650,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1421 91),Z6678,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R Z7816 u104 104),Z2392,Z2392⟩,Z3301⟩,⟨⟨Z676,Z5188,Z676,Z676⟩,⟨(R u27 Z1558 27),(R Z6842 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2656 52),Z3614⟩,⟨⟨Z908,Z5637,Z908,Z908⟩,⟨(R u36 Z1831 36),(R Z7022 u70 70),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2873,Z4094⟩,⟨⟨(R u88 Z1183 88),(R Z6006 u68 68),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2163,(R Z7354 u104 104),Z2163,Z2163⟩,Z3175,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6138 u71 71) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),Z7528,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3209⟩,⟨⟨Z507,Z4722,Z507,Z507⟩,⟨(R Z1498 u85 85),(R (R Z6739 u68 68) u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u80 Z2465 80),Z3373⟩,⟨⟨(R Z722 u70 70),Z5402,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6875 u68 68),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u101 Z2740 101),Z3694⟩,⟨⟨(R u91 Z971 91),Z5749,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),(R Z7132 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2946,Z4183⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z6370 u104 104),Z1355,Z1355⟩,⟨(R u101 Z2310 101),(R Z7711 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3262⟩,⟨⟨Z579,Z5091,Z579,Z579⟩,⟨Z1515,(R Z6765 u68 68),Z1515,Z1515⟩,(R u52 Z2557 52),Z3437⟩,⟨⟨(R u80 Z807 80),Z5460,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6921 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2801,Z3816⟩,⟨⟨(R u21 Z1053 21),Z5852,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1995 101),Z7187,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4258⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4602,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1390 91),(R Z6610 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z7771 u104 104),Z2367,Z2367⟩,Z3278⟩,⟨⟨(R Z642 u5 5),Z5147,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1542,(R Z6803 u68 68),Z1542,Z1542⟩,(R Z2641 u116 116),Z3525⟩,⟨⟨(R u1 Z833 1),Z5583,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1811,(R Z6990 u70 70),Z1811,Z1811⟩,Z2853,Z3880⟩,⟨⟨Z1115,(R Z5966 u68 68),Z1115,Z1115⟩,⟨(R u108 Z2145 108),(R Z7271 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3137 121),Z4326⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4662,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1426 91),(R (R Z6715 u68 68) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2418,Z3315⟩,⟨⟨Z680,Z5192,Z680,Z680⟩,⟨(R u27 Z1565 27),(R Z6847 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2660 52),Z3619⟩,⟨⟨Z918,Z5649,Z918,Z918⟩,⟨(R u37 Z1879 37),(R Z7030 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u88 Z2894 88),Z4110⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z6021 u68 68),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2194 u44 44),(R Z7371 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3192,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4406,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1242 88),(R Z6046 u70 70),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2203 108),Z7383,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3198⟩,⟨⟨Z472,Z4686,Z472,Z472⟩,⟨Z1446,(R (R (R Z6723 u68 68) u70 70) u104 104),Z1446,Z1446⟩,Z2432,Z3325⟩,⟨⟨Z691,Z5295,Z691,Z691⟩,⟨(R u91 Z1590 91),(R Z6854 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2665 52),Z3642⟩,⟨⟨Z929,Z5704,Z929,Z929⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7051 u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2932 121),Z4127⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,(R Z6166 u71 71),Z1324,Z1324⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z7543 u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3239⟩,⟨⟨Z512,Z5010,Z512,Z512⟩,⟨Z1503,(R (R Z6746 u68 68) u71 71),Z1503,Z1503⟩,(R u108 (R u80 Z2474 80) 108),Z3382⟩,⟨⟨(R u80 Z751 80),Z5409,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6883 u68 68),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R Z2777 u38 38),Z3742⟩,⟨⟨(R u91 Z982 91),Z5813,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1958,(R (R Z7147 u71 71) u104 104),Z1958,Z1958⟩,(R u121 Z2973 121),Z4202⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1377 27),(R Z6504 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R Z7742 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3267⟩,⟨⟨(R u80 Z592 80),Z5116,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1520,(R Z6773 u68 68),Z1520,Z1520⟩,Z2585,Z3447⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5491,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u36 Z1727 36),(R Z6930 u70 70),(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2806,Z3824⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5863,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u57 Z2067 57),Z7213,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121),Z4282⟩⟩,⟨⟨⟨Z317,Z4622,Z317,Z317⟩,⟨(R u27 Z1397 27),(R Z6620 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2378,(R Z7805 u104 104),Z2378,Z2378⟩,Z3283⟩,⟨⟨Z660,Z5176,Z660,Z660⟩,⟨Z1548,(R Z6833 u68 68),Z1548,Z1548⟩,(R u52 Z2649 52),Z3569⟩,⟨⟨Z894,Z5601,Z894,Z894⟩,⟨Z1817,(R Z6999 u70 70),Z1817,Z1817⟩,Z2861,Z4054⟩,⟨⟨Z1139,(R Z5990 u68 68),Z1139,Z1139⟩,⟨(R u108 Z2155 108),Z7309,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3150 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z6070 u70 70) u104 104),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2214,Z7513,Z2214,Z2214⟩,Z3202⟩,⟨⟨Z481,Z4702,Z481,Z481⟩,⟨Z1476,(R (R Z6729 u68 68) u70 70),Z1476,Z1476⟩,Z2437,Z3333⟩,⟨⟨Z703,Z5366,Z703,Z703⟩,⟨(R u91 Z1597 91),(R (R Z6860 u68 68) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2703 37),Z3663⟩,⟨⟨Z933,Z5732,Z933,Z933⟩,⟨(R u101 Z1893 101),(R (R Z7087 u71 71) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2939 121),Z4146⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4478,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1331,Z6222,Z1331,Z1331⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7689 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3247⟩,⟨⟨(R u91 Z546 91),Z5053,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1507,(R Z6754 u68 68),Z1507,Z1507⟩,(R u121 Z2516 121),Z3388⟩,⟨⟨(R u80 Z760 80),Z5431,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u88 Z1650 88),(R Z6903 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2790,Z3749⟩,⟨⟨(R u52 Z1005 52),Z5839,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1962 37),Z7174,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2977 121),Z4234⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨(R u91 Z1381 91),(R Z6539 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R Z7747 u104 104),Z2341,Z2341⟩,Z3271⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5125,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1530,(R Z6778 u68 68),Z1530,Z1530⟩,(R Z2589 u116 116),Z3496⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5504,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1760 u100 100),(R Z6950 u70 70),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2837,Z3835⟩,⟨⟨(R u21 Z1101 21),Z5872,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2102 121),Z7251,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u108 Z3097 108),Z4298⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4638,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1402 27),(R Z6624 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R Z7810 u104 104),Z2382,Z2382⟩,Z3292⟩,⟨⟨Z669,Z5183,Z669,Z669⟩,⟨Z1552,(R Z6838 u68 68),Z1552,Z1552⟩,(R u52 (R u36 Z2653 36) 52),Z3596⟩,⟨⟨Z904,Z5634,Z904,Z904⟩,⟨(R u36 Z1825 36),(R (R Z7013 u70 70) u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2867,Z4078⟩,⟨⟨(R u21 Z1162 21),(R (R Z5998 u68 68) u104 104),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2159 108),Z7347,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3172,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6106 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z7523 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3206⟩,⟨⟨Z501,Z4715,Z501,Z501⟩,⟨(R Z1494 u85 85),(R (R Z6734 u68 68) u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2458 u16 16) u44 44),Z3352⟩,⟨⟨(R u80 Z710 80),Z5399,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6871 u68 68),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u101 Z2732 101),Z3670⟩,⟨⟨(R u27 Z941 27),Z5737,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),(R Z7128 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2943 121),Z4174⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1351,(R Z6263 u104 104),Z1351,Z1351⟩,⟨(R u37 Z2291 37),(R Z7707 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3258⟩,⟨⟨Z560,Z5085,Z560,Z560⟩,⟨Z1512,(R Z6759 u68 68),Z1512,Z1512⟩,Z2541,Z3433⟩,⟨⟨(R u80 Z804 80),Z5443,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6911 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2796,Z3810⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z5849,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1972 37),Z7182,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2981 121),Z4246⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4590,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1387 91),Z6590,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z7762,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3275⟩,⟨⟨Z628,Z5141,Z628,Z628⟩,⟨Z1538,(R (R Z6798 u68 68) u104 104),Z1538,Z1538⟩,Z2594,Z3521⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5508,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1765,(R Z6983 u70 70),Z1765,Z1765⟩,Z2849,Z3866⟩,⟨⟨(R u21 Z1105 21),(R (R Z5958 u68 68) u71 71),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,(R Z7267 u104 104),Z2117,Z2117⟩,(R u57 Z3123 57),Z4310⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1422 91),Z6702,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2398,Z7835,Z2398,Z2398⟩,Z3303⟩,⟨⟨Z677,Z5189,Z677,Z677⟩,⟨(R u27 Z1559 27),(R Z6843 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 (R u36 Z2657 36) 52),Z3615⟩,⟨⟨Z909,Z5642,Z909,Z909⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7025 u70 70),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u52 Z2876 52),Z4098⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z6012 u68 68),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2168,Z7356,Z2168,Z2168⟩,Z3178,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6139 u71 71) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2262 108),Z7529,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3210⟩,⟨⟨Z508,Z4726,Z508,Z508⟩,⟨(R Z1499 u85 85),(R (R (R Z6740 u68 68) u71 71) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u108 Z2467 108),Z3375⟩,⟨⟨Z724,Z5403,Z724,Z724⟩,⟨(R u88 Z1634 88),(R Z6876 u68 68),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2753,Z3696⟩,⟨⟨(R u91 Z973 91),Z5750,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1904 101),(R Z7135 u71 71),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2951 57),Z4186⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4518,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R Z6372 u104 104),Z1356,Z1356⟩,⟨(R u101 Z2311 101),Z7720,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3263⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5093,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1516,(R Z6768 u68 68),Z1516,Z1516⟩,Z2573,Z3441⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5461,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6922 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2802,Z3817⟩,⟨⟨(R u21 Z1057 21),Z5853,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1996 101),Z7204,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4262⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4606,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1393 91),(R Z6612 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,(R Z7773 u104 104),Z2371,Z2371⟩,Z3279⟩,⟨⟨(R Z643 u5 5),Z5161,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1544,(R Z6804 u68 68),Z1544,Z1544⟩,(R Z2642 u116 116),Z3531⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5587,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1812 u100 100),(R (R Z6993 u70 70) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2855,Z3881⟩,⟨⟨(R Z1121 u24 24),(R Z5968 u68 68),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z2147 108),Z7278,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3138 121),Z4327⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4666,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),(R (R Z6717 u68 68) u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2427,Z3316⟩,⟨⟨Z681,Z5195,Z681,Z681⟩,⟨(R u27 Z1570 27),(R (R Z6848 u68 68) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 (R u36 Z2661 36) 52),Z3620⟩,⟨⟨Z920,Z5656,Z920,Z920⟩,⟨(R u37 Z1880 37),(R Z7037 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u88 Z2900 88),Z4114⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z6022 u68 68),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2195 u44 44),(R Z7372 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3193,Z4390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24452 ok24452)
