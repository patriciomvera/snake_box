import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s36192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980598971) (lf 8191345248612301635616) (lf 90117)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 7822203205952626606120) (lf 14027399365) (lf 14027399365)) (node (lf 134706081079493) (lf 1044949474772582480) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 96217938911367) (lf 70926620958785) (lf 999906875724562474) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 954870334661230632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 8855337969871575646252) (lf 14698602707) (lf 14698602707)) (node (lf 136905372803301) (lf 78068547141646) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805780629) (lf 3227941) (lf 8560280149878373056580) (lf 10805780629)) (node (lf 4362543129) (lf 1116999922857476160) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 9150621013826612281444) (lf 14967087323) (lf 14967087323)) (node (lf 110621361578709332567638062) (lf 738671705970737172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191075032088930599054) (lf 3490133) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8855193843688383250456) (lf 1581121) (lf 1581121)) (node (lf 53332690051153) (lf 882803944261713956) (lf 53332690051153) (lf 53332690051153)) (node (lf 2007267) (lf 1153006175592513562) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 14020102025498824900700) (lf 882795691481841700) (lf 1335431)) (node (lf 15503581351) (lf 878297595049787416) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 7084387486198430908456) (lf 1925327) (lf 1925327)) (node (lf 108203214782563847118798886) (lf 5903624714399380570126) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 141303956250849) (lf 1071984262045827114) (lf 1204243)) (node (lf 62126769446953) (lf 878307491996762156) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 9150611976940543574062) (lf 14832803989) (lf 14832803989)) (node (lf 1925227) (lf 1062927584633159694) (lf 1925227) (lf 1925227))) (node (node (lf 981871590655615122) (lf 3178801) (lf 9445669823322025230406) (lf 981871590655615122)) (node (lf 67623924883483) (lf 1035944475614822484) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718556749) (lf 882803942785318926) (lf 68725718556749) (lf 68725718556749)) (node (lf 9372026984762366017710) (lf 1071938082557001748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 4362346525) (lf 3318163) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 6641584557038233780252) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821471) (lf 135803645329450) (lf 17248821471) (lf 17248821471)) (node (lf 8121131093) (lf 738678303040503840) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11074183301) (lf 115457138711704186634616894) (lf 8191237164420267802660) (lf 11074183301)) (node (lf 1044936279962468516) (lf 878297595318222876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 9298059825442386935848) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755045) (lf 693632411162066958) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3547567) (lf 990906273405468720) (lf 46732801187861)) (node (lf 12416622757) (lf 1026927929101942830) (lf 12416622757) (lf 12416622757)) (node (lf 9076798001593970114710) (lf 9298239982621621616704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722662957) (lf 9445624756539425865742) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537361557) (lf 3359035) (lf 8707908152260916215888) (lf 10537361557)) (node (lf 12953428125) (lf 1117015865977405536) (lf 12953428125) (lf 12953428125)) (node (lf 1135030266232520860) (lf 936847138716516372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926084186217) (lf 9445669795834234535956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 123708011454617) (lf 3211625) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276696404162) (lf 8412724189696705167388) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6913040483) (lf 135804450734128) (lf 6913040483) (lf 6913040483)) (node (lf 16443416757) (lf 1044923081459843104) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 598041) (lf 70927023841377) (lf 9445732855025110859812) (lf 598041)) (node (lf 1941677) (lf 1035935127282958366) (lf 1941677) (lf 1941677)) (node (lf 1712209) (lf 9150611973642008690728) (lf 1712209) (lf 1712209)) (node (lf 66528037642281) (lf 8191075022739054264334) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2080579607) (lf 3408153) (lf 1071984262045827120) (lf 2080579607)) (node (lf 1564851) (lf 878307492936286266) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 9371981927318366765128) (lf 16711852185) (lf 16711852185)) (node (lf 139104396091565) (lf 8781695092272004923406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 52229017165839) (lf 3162439) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 1135039060579942512) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195679) (lf 135800423841824) (lf 123710025195679) (lf 123710025195679)) (node (lf 141303419347177) (lf 738675004505620506) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 8855446048566051340318) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162274341) (lf 1112503470323793988) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249018101) (lf 8191237162221244547104) (lf 17249018101) (lf 17249018101))))) (node (node (node (node (lf 286727) (lf 16846250171) (lf 9445723845626832846880) (lf 286727)) (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 8855220874082240544808) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9003074085041039229124) (lf 1112519963803762768) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113261375897743) (lf 141304359002337) (lf 1153029265336860714) (lf 113261375897743)) (node (lf 35737416622121) (lf 1026927928699289640) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 8855464070661142249516) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835899561) (lf 990869989521440782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 32437673631771) (lf 3408169) (lf 8707863109667572662340) (lf 32437673631771)) (node (lf 12953526453) (lf 963880284506996808) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 9372063014101892137072) (lf 14967070931) (lf 14967070931)) (node (lf 132507192090799) (lf 8707601874500905631764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8191210140077751713934) (lf 3424599) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238511067168) (lf 7084333434206809341976) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332689952801) (lf 999897534573559844) (lf 53332689952801) (lf 53332689952801)) (node (lf 2023635) (lf 8191237158922709663770) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 141304224653533) (lf 882795691481890852) (lf 1597603)) (node (lf 2751782949) (lf 900827138058944536) (lf 2751782949) (lf 2751782949)) (node (lf 128657491869890) (lf 9297996775047603634216) (lf 128657491869890) (lf 128657491869890)) (node (lf 128108608643271) (lf 7231790287708884205582) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 9482770506747171700960) (lf 999906875724562480) (lf 1812127763)) (node (lf 434227) (lf 1035935128222482476) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 8265006135112823734324) (lf 134705007206597) (lf 134705007206597)) (node (lf 109412288176133265261609002) (lf 7674728318260832927758) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1286173) (lf 3375413) (lf 9445732873716808532038) (lf 1286173)) (node (lf 12953542837) (lf 1144030866671910996) (lf 12953542837) (lf 12953542837)) (node (lf 105181121531399715726983196) (lf 1112503466699915278) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9372022478413690945710) (lf 8117450179329202356244) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6509830169) (lf 3490145) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 7822176177757792567324) (lf 1614019) (lf 1614019)) (node (lf 141302345490593) (lf 129754385449002) (lf 141302345490593) (lf 141302345490593)) (node (lf 8389566517) (lf 8117306070738196004896) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 122887) (lf 141304358887647) (lf 7674737337554715590692) (lf 122887)) (node (lf 32438613270563) (lf 1008913529384468508) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989263) (lf 8855392010868080934952) (lf 6375989263) (lf 6375989263)) (node (lf 62129454243913) (lf 8191048001141289992206) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83418980840616371656237060) (lf 3227913) (lf 1071971067906097200) (lf 83418980840616371656237060)) (node (lf 16443154597) (lf 1116999921649516590) (lf 16443154597) (lf 16443154597)) (node (lf 14430150809) (lf 9372081002112122585152) (lf 14430150809) (lf 14430150809)) (node (lf 110016824881924623630630988) (lf 8707800029585975410702) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805813397) (lf 3350935) (lf 9445804936808404729936) (lf 10805813397)) (node (lf 16980025517) (lf 1144037459110920259) (lf 16980025517) (lf 16980025517)) (node (lf 53332690034775) (lf 1112477079225761818) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926084186161) (lf 6051252716781923729434) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1008911880453079192) (lf 3195245) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 9371954881531346681884) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 135804584968240) (lf 15772475619) (lf 15772475619)) (node (lf 974935) (lf 882793492458635296) (lf 974935) (lf 974935)))) (node (node (node (lf 122891) (lf 70927023808577) (lf 107756703318058) (lf 122891)) (node (lf 61026184060967) (lf 878296496611885096) (lf 61026184060967) (lf 61026184060967)) (node (lf 101553901350691461298487368) (lf 9150620980841263448104) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 108807456308923179341512744) (lf 9445453619753585475598) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3195163) (lf 1153052355081388080) (lf 10268893319)) (node (lf 1564823) (lf 1026927929907249210) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 9372062992111659581512) (lf 16711753881) (lf 16711753881)) (node (lf 1135039063399415980) (lf 9445804900524521013262) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 88521357615255) (lf 3162443) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 1144052856904466556) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 1112503467907874848) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153054011731837160) (lf 84665616908314) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 55528894341157) (lf 3391859) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 6641602578033813061672) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132963) (lf 1112518863486812228) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249018041) (lf 9445615759235775758368) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 548883) (lf 68727732019293) (lf 9445732852826087604256) (lf 548883)) (node (lf 6912548903) (lf 3408255) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 6862999535715749363752) (lf 745551) (lf 745551)) (node (lf 9003074083391570215076) (lf 1062971569863491678) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 663567) (lf 141304358969537) (lf 990906273405468714) (lf 663567)) (node (lf 62126769446959) (lf 1116985074618007563) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 9150449847353957941294) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132506789159081) (lf 1071934784022069262) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 85232590831888008332066826) (lf 3195179) (lf 9445777908613570691140) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 1080973874818842696) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 806229005224329230) (lf 16846119067) (lf 16846119067)) (node (lf 140203907735727) (lf 1062930883167993876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 35736342749213) (lf 3195229) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 8265006119719660945432) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313249) (lf 1112518861339328548) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056371) (lf 8117504225823265783834) (lf 2056371) (lf 2056371)))) (node (node (node (lf 303109) (lf 16980549869) (lf 999889283538354212) (lf 303109)) (node (lf 7046766629) (lf 1026927927625547800) (lf 7046766629) (lf 7046766629)) (node (lf 6241755205) (lf 8412580081105698816040) (lf 6241755205) (lf 6241755205)) (node (lf 131407143297191) (lf 8191020979543525720078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 9482770504547611443392) (lf 1153029265336860720) (lf 7748434236364146507923)) (node (lf 1482931) (lf 1144021519279570988) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 9371846814931498893376) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040943843) (lf 8707745986390446866446) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129505521685) (lf 3506485) (lf 8560280156475442823248) (lf 51129505521685)) (node (lf 12550840493) (lf 1080981571400237142) (lf 12550840493) (lf 12550840493)) (node (lf 123709890978005) (lf 1062947927880466446) (lf 123709890978005) (lf 123709890978005)) (node (lf 62129856946257) (lf 8117459186528457113620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106113677910173) (lf 3391845) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8855193845887406506012) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 135802839924784) (lf 141302345474257) (lf 141302345474257)) (node (lf 16980582645) (lf 8781388857392947822624) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 10134610055) (lf 9445881521099734106334) (lf 8191291207615796346916) (lf 10134610055)) (node (lf 1417261) (lf 1144021518205829148) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8412724196293774934056) (lf 16040730831) (lf 16040730831)) (node (lf 57731273269289) (lf 9445426598155821203470) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117110136348821) (lf 3211535) (lf 1062970465587003440) (lf 117110136348821)) (node (lf 516135) (lf 900827139937992756) (lf 516135) (lf 516135)) (node (lf 16711868617) (lf 8855446071655795523656) (lf 16711868617) (lf 16711868617)) (node (lf 110016824868412175078228012) (lf 8560280120191559106574) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14832378013) (lf 3522881) (lf 8707908158857985982556) (lf 14832378013)) (node (lf 1135012671697354924) (lf 1117018065000661092) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 69825498701855) (lf 1112503467505221658) (lf 69825498701855) (lf 69825498701855)) (node (lf 111225898279995991999184944) (lf 7305631313796454940698) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 9150620974244193681436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139264581) (lf 129750358917168) (lf 57731139264581) (lf 57731139264581)) (node (lf 2023639) (lf 999887084515098656) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11544002692) (lf 70926889590897) (lf 122052099309610) (lf 11544002692)) (node (lf 91277957943850287122137102) (lf 810740296400142376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670280) (lf 9372062974519473537064) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 128108608659657) (lf 7305649321597894688782) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429708439) (lf 3326235) (lf 8707755023276515573828) (lf 14429708439)) (node (lf 2023575) (lf 1135014320964337722) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 9371981940512506298464) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 69826572574823) (lf 6051252713483388846100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88521357582479) (lf 3293515) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 6420223625954293252120) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 1062947929088426016) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153054011597586640) (lf 882790193923751962) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88255274414891845003001860) (lf 3375481) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 8412490009113151242280) (lf 7047028805) (lf 7047028805)) (node (lf 130307497681061) (lf 936857586157355078) (lf 130307497681061) (lf 130307497681061)) (node (lf 8523849851) (lf 8560181050895361425440) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204357) (lf 14020102025499227619436) (lf 8781713116566119088160) (lf 1204357)) (node (lf 11342766215) (lf 107215269134347) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 8855247895680004816936) (lf 876635) (lf 876635)) (node (lf 57731273482279) (lf 1153049059969204328) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 401441) (lf 141304224751857) (lf 1153035862406725674) (lf 401441)) (node (lf 4362477613) (lf 1144021519011135528) (lf 4362477613) (lf 4362477613)) (node (lf 14295916693) (lf 9150485876150976970798) (lf 14295916693) (lf 14295916693)) (node (lf 8855486620552901755048) (lf 936826793187737614) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87421711769747) (lf 3326251) (lf 8191291226307494019142) (lf 87421711769747)) (node (lf 16711622825) (lf 1144024269602144328) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 98415820488718) (lf 68725718605909) (lf 68725718605909)) (node (lf 140203773485231) (lf 990873288056373268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362346527) (lf 3342685) (lf 4362346527) (lf 4362346527)) (node (lf 12953526433) (lf 8855446045267516456984) (lf 12953526433) (lf 12953526433)) (node (lf 15101321437) (lf 16576282666) (lf 15101321437) (lf 15101321437)) (node (lf 9224480056518695862450) (lf 8781587012478017601562) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 4630814725) (lf 2089087) (lf 1153011673150652452) (lf 4630814725)) (node (lf 128105521160357) (lf 1135014318682636312) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 8412616109902717845544) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266164902) (lf 9445399576558056931342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 3293443) (lf 1044943972181000240) (lf 46731190509587)) (node (lf 1482805) (lf 900827139535339566) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 9150593972437638709312) (lf 14967038163) (lf 14967038163)) (node (lf 68726792478821) (lf 8117459183229922230286) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10805813403) (lf 3424567) (lf 8560289163674697580624) (lf 10805813403)) (node (lf 16980074669) (lf 1026943873429831776) (lf 16980074669) (lf 16980074669)) (node (lf 123709890928797) (lf 98416223191060) (lf 123709890928797) (lf 123709890928797)) (node (lf 62129856913457) (lf 8191291198819703324692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123708011454623) (lf 3408231) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 6420241642551826022428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 114361222430768) (lf 15101206689) (lf 15101206689)) (node (lf 16980549861) (lf 891800691847544864) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13356032135) (lf 9408965512754617893054) (lf 9445669804630327558180) (lf 13356032135)) (node (lf 59926672416805) (lf 900827138461597726) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165199) (lf 9298167911833444024360) (lf 13893165199) (lf 13893165199)) (node (lf 66527500738633) (lf 7231844330904412749838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957885309074) (lf 3277077) (lf 1062971565098647600) (lf 7822230220957885309074)) (node (lf 1564857) (lf 1035935128759353396) (lf 1564857) (lf 1564857)) (node (lf 16711950549) (lf 9150611991234194735176) (lf 16711950549) (lf 16711950549)) (node (lf 139104127639781) (lf 8707863079980758712334) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1302559) (lf 3227973) (lf 9445795937305731367006) (lf 1302559)) (node (lf 4362592315) (lf 1117019164512288870) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 806234503990509600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 132507192107217) (lf 8560009910810986151962) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1017911383462019235) (lf 3260783) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 9372080982320913285148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971973) (lf 891820490371940420) (lf 59930430971973) (lf 59930430971973)) (node (lf 13872528070710259515448) (lf 1153009474127396896) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 11544002692) (lf 70926889525313) (lf 140746078683178) (lf 11544002692)) (node (lf 130854635823270) (lf 878304193193394216) (lf 130854635823270) (lf 130854635823270)) (node (lf 131956429430984) (lf 8486285994806401679404) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789404841) (lf 8560027918612425900046) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797333) (lf 3490079) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 3825639465) (lf 1008913531800387648) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 9298276029010826690656) (lf 6376104027) (lf 6376104027)) (node (lf 61030076833839) (lf 7674566191972782178324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 122606218076303) (lf 3244369) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 7895963151853741735960) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 1153057305031344160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1007699) (lf 999883785980215322) (lf 1007699) (lf 1007699))) (node (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 6641611585233067819048) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132901) (lf 990906279244038224) (lf 130307766132901) (lf 130307766132901)) (node (lf 8523833403) (lf 8560226086891635212320) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 155653) (lf 17114816747) (lf 8560280130087163756576) (lf 155653)) (node (lf 8412526040113757855906) (lf 3391869) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 8264925063722461151272) (lf 128107132035269) (lf 128107132035269)) (node (lf 134706081079461) (lf 1062963873282097232) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113811198697607) (lf 70926084087873) (lf 1044942872669356074) (lf 113811198697607)) (node (lf 26941189365801) (lf 963877533915988008) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9371846803936382615596) (lf 14430134419) (lf 14430134419)) (node (lf 132506789388489) (lf 882783596853936142) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416458905) (lf 3309861) (lf 8707854102468317904964) (lf 12416458905)) (node (lf 8120705081) (lf 1135014321366990912) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9150666049822886068324) (lf 14832853203) (lf 14832853203)) (node (lf 110621361578709332299202606) (lf 7231862348601457147924) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8191210140627843104918) (lf 3539285) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 9150341748868272947224) (lf 35738356162593) (lf 35738356162593)) (node (lf 70925010329693) (lf 1112496871106445348) (lf 70925010329693) (lf 70925010329693)) (node (lf 2007251) (lf 7305793443383040573466) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 139105067180253) (lf 936838887815594020) (lf 1597575)) (node (lf 15503515783) (lf 878300893584719896) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 8264979106917989695528) (lf 1794243) (lf 1794243)) (node (lf 108203214755541699262988326) (lf 6051198666989325418510) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1543675923) (lf 141303956250817) (lf 891820483057057840) (lf 1543675923)) (node (lf 7583703081) (lf 900827139401121836) (lf 7583703081) (lf 7583703081)) (node (lf 16443416773) (lf 9371972905825460846638) (lf 16443416773) (lf 16443416773)) (node (lf 7449976939) (lf 1071934784022118414) (lf 7449976939) (lf 7449976939))) (node (node (lf 981886983952629915) (lf 3211569) (lf 8707854103567829532742) (lf 981886983952629915)) (node (lf 11585104751532957909034) (lf 1080980471888609364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718556701) (lf 1112496869630050318) (lf 68725718556701) (lf 68725718556701)) (node (lf 8855513644349823500462) (lf 1153002877057630228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509830173) (lf 3342687) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 6862945485923151052828) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 122057803939882) (lf 15101321377) (lf 15101321377)) (node (lf 8121131061) (lf 7231862355198526914592) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13221666949) (lf 141304358985967) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 127555698237606) (lf 878307490923020316) (lf 127555698237606) (lf 127555698237606)) (node (lf 7449731143) (lf 9371846801737359360040) (lf 7449731143) (lf 7449731143)) (node (lf 57731273498697) (lf 7231817309306648477710) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 999913472794427440) (lf 83417800140907063963435012)) (node (lf 12416622741) (lf 1035935128356700206) (lf 12416622741) (lf 12416622741)) (node (lf 15101255893) (lf 9372026958916594040896) (lf 15101255893) (lf 15101255893)) (node (lf 68727060930605) (lf 8117504219226196017166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1286299) (lf 3391803) (lf 8781695128555888640080) (lf 1286299)) (node (lf 16980123821) (lf 1135030259721961539) (lf 16980123821) (lf 16980123821)) (node (lf 1135028616763703452) (lf 1112503467102568468) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 62129722695761) (lf 8191345242015231868948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 864779649745649816) (lf 3309929) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 954873085387358340) (lf 8855446047466539712540) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181492323) (lf 122052099334192) (lf 7181492323) (lf 7181492323)) (node (lf 991351) (lf 1062937480237760544) (lf 991351) (lf 991351)))) (node (node (node (lf 598057) (lf 70927023841345) (lf 8707908128071660404772) (lf 598057)) (node (lf 1433647) (lf 1080971123556745246) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 9298185926231953539112) (lf 6510223433) (lf 6510223433)) (node (lf 62129453998121) (lf 8560009904213916385294) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5838675991) (lf 3490073) (lf 1153049056546455600) (lf 5838675991)) (node (lf 1466535) (lf 900827140340645946) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 9150666034429723279432) (lf 16711950537) (lf 16711950537)) (node (lf 139104127590573) (lf 9445777878926756741134) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882915343) (lf 3211591) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1144046259834699888) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862871) (lf 882803943993278496) (lf 140202833862871) (lf 140202833862871)) (node (lf 132507057856721) (lf 7674584209669826576410) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 8855473070163815612446) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 1044942877702815812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 16712114409) (lf 8560172043696106668064) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 155659) (lf 16846119099) (lf 8560289137286418513952) (lf 155659)) (node (lf 8412526040113757855876) (lf 3539325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 630851) (lf 9150368779262130241576) (lf 630851) (lf 630851)) (node (lf 9003074085041039229092) (lf 1153035865829670992) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 927837191354310790) (lf 141304359002305) (lf 936857579513495594) (lf 927837191354310790)) (node (lf 3288719401) (lf 1035935127954047016) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045637) (lf 9150422825756193669166) (lf 64327672045637) (lf 64327672045637)) (node (lf 128108474212521) (lf 999877188910399502) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 32437673615379) (lf 3424553) (lf 9445732872617296904260) (lf 32437673615379)) (node (lf 12416622761) (lf 1008916280780783688) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 9372081028500401651824) (lf 16846151899) (lf 16846151899)) (node (lf 140203907735783) (lf 81367082024980) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568816) (lf 8264925054926368129048) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329633) (lf 1044933530847346724) (lf 70925010329633) (lf 70925010329633)) (node (lf 2023603) (lf 8707745992987516633114) (lf 2023603) (lf 2023603)))) (node (node (node (lf 873787397950718084) (lf 17249050861) (lf 891802890870849572) (lf 873787397950718084)) (node (lf 3288670245) (lf 954870333587488792) (lf 3288670245) (lf 3288670245)) (node (lf 5436448837) (lf 9371783751342576058408) (lf 5436448837) (lf 5436448837)) (node (lf 131407277777095) (lf 7305577264003856629774) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094675) (lf 9482770506747171700928) (lf 1044942872669356080) (lf 10403094675)) (node (lf 483379) (lf 1080971124496269356) (lf 483379) (lf 483379)) (node (lf 9003002017000365523092) (lf 9371846808334429126708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040960235) (lf 8117450176030667472910) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143888236565) (lf 3391797) (lf 8707908146763358076998) (lf 18143888236565)) (node (lf 12953542829) (lf 1008923977362178134) (lf 12953542829) (lf 12953542829)) (node (lf 105181121531399715726917660) (lf 990890333842407438) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385))) (node (node (lf 53330676293657) (lf 3514795) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 8264898035527627112476) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 130853897093162) (lf 15101305041) (lf 15101305041)) (node (lf 7852564565) (lf 8191093047033168429088) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 188423) (lf 141304358887615) (lf 8560181053094384680996) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1026927927893983260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731087) (lf 9298113868637915480104) (lf 7449731087) (lf 7449731087)) (node (lf 62129454243881) (lf 8559982882616152113166) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117110136283283) (lf 3293449) (lf 1153035862406725680) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 1135014320159031342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 9371900862525073948744) (lf 15101255881) (lf 15101255881)) (node (lf 110016824881924623630630956) (lf 8781587005880947834894) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805813397) (lf 3375425) (lf 8560289170271767347292) (lf 10805813397)) (node (lf 16980025501) (lf 1144037463741677664) (lf 16980025501) (lf 16980025501)) (node (lf 69825498701911) (lf 98416625844250) (lf 69825498701911) (lf 69825498701911)) (node (lf 62129722499121) (lf 720660605593452570) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1008911880453062808) (lf 3244397) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56630151028807) (lf 8486529180390187106332) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 127555362160688) (lf 15504007331) (lf 15504007331)) (node (lf 2040055) (lf 891800691847594016) (lf 2040055) (lf 2040055)))) (node (node (node (lf 221195) (lf 70927023743073) (lf 108856349163562) (lf 221195)) (node (lf 61026184060943) (lf 783718698635870248) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178595529) (lf 9150666016837537234984) (lf 132505178595529) (lf 132505178595529)) (node (lf 108807751488355205353373736) (lf 738668407033200654) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10671546515) (lf 3244315) (lf 7674737355146901635140) (lf 10671546515)) (node (lf 2023615) (lf 1035935129162006586) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 9372081006510169096264) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1135037413930598572) (lf 693635709696950292) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88521357615247) (lf 3195211) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 6198808653873847435288) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612375) (lf 990890335050367008) (lf 140202699612375) (lf 140202699612375)) (node (lf 1085498367919587536) (lf 882790193923702810) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 55528894275589) (lf 3473779) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047028807) (lf 6862963506918730334248) (lf 7047028807) (lf 7047028807)) (node (lf 128108474425541) (lf 1071964475467087940) (lf 128108474425541) (lf 128108474425541)) (node (lf 16712016057) (lf 7674737335355692335136) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 548899) (lf 70926889558109) (lf 8707908125872637149216) (lf 548899)) (node (lf 6912598055) (lf 3441023) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 7084360464600666636328) (lf 876623) (lf 876623)) (node (lf 9003074085041038983332) (lf 1112518865231642718) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288604687) (lf 141304358904033) (lf 999913472794427434) (lf 3288604687)) (node (lf 7583703087) (lf 1116985074618228776) (lf 7583703087) (lf 7583703087)) (node (lf 12544308434414017740820) (lf 8265042160611307880494) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136904835670185) (lf 1152999578522697742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 85232590957989897477251082) (lf 3244331) (lf 8781713136357328388164) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 1117002671837872200) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 806232303759261710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507191861423) (lf 882786895388868628) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 2214846489) (lf 3244381) (lf 2214846489) (lf 2214846489)) (node (lf 11806492703664302850080) (lf 9298059816646293913624) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010214945) (lf 1071955128611618852) (lf 70925010214945) (lf 70925010214945)) (node (lf 1859795) (lf 8191291202118238208026) (lf 1859795) (lf 1859795)))) (node (node (node (lf 565253) (lf 16980549853) (lf 1044925280483147812) (lf 565253)) (node (lf 7046832169) (lf 1035935126880305176) (lf 7046832169) (lf 7046832169)) (node (lf 7315497029) (lf 9150449844055423057960) (lf 7315497029) (lf 7315497029)) (node (lf 9076870068535266394310) (lf 8559955861018387841038) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 9482761497348356702400) (lf 936857579513495600) (lf 1220629)) (node (lf 1532083) (lf 878300895061114926) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 8412724209487914467392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846282987) (lf 8781532962685419290638) (lf 16846282987) (lf 16846282987))) (node (node (lf 1279072873855819802) (lf 3522869) (lf 8707854109065387671632) (lf 1279072873855819802)) (node (lf 12550840477) (lf 1117010368419266646) (lf 12550840477) (lf 12550840477)) (node (lf 139103322218715) (lf 1112518859862933518) (lf 139103322218715) (lf 139103322218715)) (node (lf 62129856946225) (lf 8560181044298291658772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123705863954589) (lf 3457381) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 9150341751067296202780) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 108863664209968) (lf 123709890896033) (lf 123709890896033)) (node (lf 16712114405) (lf 9445471644047699640352) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11208351879) (lf 9445881521099734106302) (lf 8560226089090658467876) (lf 11208351879)) (node (lf 26941055131685) (lf 878294296917508126) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448463) (lf 8486511172588747358248) (lf 14027448463) (lf 14027448463)) (node (lf 66528037642341) (lf 6051252710184853962766) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136283269) (lf 3293455) (lf 1071977664975962160) (lf 117110136283269)) (node (lf 319511) (lf 954870335466537012) (lf 319511) (lf 319511)) (node (lf 14430052505) (lf 9371954905720602493000) (lf 14430052505) (lf 14430052505)) (node (lf 110016824881924623227781164) (lf 8707854072781503954958) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1286293) (lf 3547567) (lf 8781713149551467921500) (lf 1286293)) (node (lf 1135012671697354908) (lf 1135032463510175844) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 69825364418591) (lf 999897533902471194) (lf 69825364418591) (lf 69825364418591)) (node (lf 111225898279995991730552880) (lf 7674566195271317061658) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 9150666010240467468316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139264549) (lf 135805524607024) (lf 57731139264549) (lf 57731139264549)) (node (lf 2039929) (lf 1044923081459892256) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1278084) (lf 70926889590881) (lf 127550328537130) (lf 1278084)) (node (lf 131403384938639) (lf 878300894658461736) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329751240) (lf 9372080988917983051816) (lf 123159329751240) (lf 123159329751240)) (node (lf 128108608659625) (lf 7674584203072756809742) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7895918115861830975622) (lf 3391773) (lf 8781541999571487998020) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 900827140743299136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 9150666047623862812768) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 62129856897071) (lf 720657307058569236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 105014166282383) (lf 3342667) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 6641584554839210524696) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 1112518861070893088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1007733) (lf 891797393312710682) (lf 1007733) (lf 1007733))) (node (node (lf 88255274414894044026257412) (lf 3408249) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094345) (lf 9150359772062875484200) (lf 7047094345) (lf 7047094345)) (node (lf 125909316706469) (lf 1112503470458011718) (lf 125909316706469) (lf 125909316706469)) (node (lf 8389615723) (lf 8781541979780278698016) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1335429) (lf 14020102025499227619420) (lf 9445795903220870905888) (lf 1335429)) (node (lf 15503532199) (lf 878288798956634136) (lf 15503532199) (lf 15503532199)) (node (lf 99740291233317385855844362) (lf 9150395800859894513704) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 61029942616135) (lf 1071986465699643500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 663585) (lf 141304224751809) (lf 999920069864292394) (lf 663585)) (node (lf 62126769446957) (lf 783720897659125804) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330785989) (lf 9371846805035894243374) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150634525732254580904) (lf 990869989521489934) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 102815008792731) (lf 3408175) (lf 8560226107782356140102) (lf 102815008792731)) (node (lf 16711622809) (lf 963886881576763476) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 78068748517390) (lf 68725987057749) (lf 68725987057749)) (node (lf 140203773452463) (lf 999880487445331988) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6509830175) (lf 3162463) (lf 6509830175) (lf 6509830175)) (node (lf 17248559289) (lf 9298167903037351002136) (lf 17248559289) (lf 17248559289)) (node (lf 123710025212113) (lf 107764152565802) (lf 123710025212113) (lf 123710025212113)) (node (lf 2007157) (lf 9445669799132769419290) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1220741) (lf 70927023726687) (lf 7305793448880598712356) (lf 1220741)) (node (lf 101166412513444) (lf 1144021517937393688) (lf 101166412513444) (lf 101166412513444)) (node (lf 6376005711) (lf 8486403086197690269736) (lf 6376005711) (lf 6376005711)) (node (lf 9076870067985174806694) (lf 5903651735997144842254) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3318163) (lf 1062958370958917680) (lf 29139004497941)) (node (lf 11363716797751741530148) (lf 954870335063883822) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134471) (lf 9298167925027583557696) (lf 14430134471) (lf 14430134471)) (node (lf 59930565189677) (lf 8191246159524894654478) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805813403) (lf 3473719) (lf 8707863116264642429008) (lf 10805813403)) (node (lf 12953493677) (lf 1035951072684589152) (lf 12953493677) (lf 12953493677)) (node (lf 139103322218653) (lf 135799618535444) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926084202577) (lf 8560226080294565445652) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681115941660810297348) (lf 8265006121918684200988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821409) (lf 114357195898928) (lf 17248821409) (lf 17248821409)) (node (lf 16980549845) (lf 936836688792338464) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 891803995751956615) (lf 2105473) (lf 8560280132286187012132) (lf 891803995751956615)) (node (lf 1417381) (lf 954870333990141982) (lf 1417381) (lf 1417381)) (node (lf 16040845519) (lf 9371954888128416448552) (lf 16040845519) (lf 16040845519)) (node (lf 66527500738601) (lf 7305631307199385174030) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230218758660702340) (lf 3293461) (lf 1071978764487606320) (lf 7822230218758660702340)) (node (lf 1515687) (lf 1080971125033140276) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 9371972920119112007752) (lf 15101239449) (lf 15101239449)) (node (lf 139104127639725) (lf 8781650056275731136526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18144022454295) (lf 3260741) (lf 9445804944504986124382) (lf 18144022454295)) (node (lf 4362592303) (lf 1135033563021803622) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424395685918) (lf 98417028448288) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141303419363561) (lf 8707583863400931000346) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8855193846986918133790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930430971941) (lf 1112497972765573188) (lf 59930430971941) (lf 59930430971941)) (node (lf 13872496543863466164280) (lf 7305793446681575456800) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1171471) (lf 70926889394241) (lf 891820483057057834) (lf 1171471)) (node (lf 130853629116558) (lf 864783491928686632) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839167571) (lf 8855220876281263800364) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915977) (lf 8707601871202370748430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330428900450345598996) (lf 3522847) (lf 8707800059272789360708) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 1026927930309902400) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 9372063005305799114848) (lf 8255152219) (lf 8255152219)) (node (lf 69826438291503) (lf 8191075026037589147668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122606218043535) (lf 3260753) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 8264898033328603856920) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 98417296883748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 111830139851395718072385586) (lf 1044919782925008922) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 6862972514117985091624) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644037) (lf 990906275217506384) (lf 134705812644037) (lf 134705812644037)) (node (lf 17114833147) (lf 8707800039481580060704) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 286725) (lf 17114816731) (lf 8707854082677108604960) (lf 286725)) (node (lf 8412490009117514285188) (lf 3416479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 8412499016312405999656) (lf 15638012101) (lf 15638012101)) (node (lf 130307497435301) (lf 1112518864292118608) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113260302033030) (lf 141304359002361) (lf 1062957271447273514) (lf 113260302033030)) (node (lf 35737416622125) (lf 1008913530189774888) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 8412724198492798189612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789388457) (lf 891790796242894862) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 828750302635278484) (lf 3326245) (lf 8781641078763290329156) (lf 828750302635278484)) (node (lf 8120639529) (lf 1144021520621748288) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 9150666050922397696102) (lf 16846135515) (lf 16846135515)) (node (lf 132507192090855) (lf 7674584206371291693076) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8191210140627843104910) (lf 3359063) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35737953509409) (lf 9297915701458217795608) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690051105) (lf 936847139790258212) (lf 53332690051105) (lf 53332690051105)) (node (lf 2007219) (lf 7674728324857902694426) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 16980599021) (lf 990882084149346340) (lf 1335443)) (node (lf 8486285992611741450374) (lf 878304192119652376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 8412553059507934543912) (lf 1925315) (lf 1925315)) (node (lf 108203214782563847118569510) (lf 666610812995141646) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812111379) (lf 141303956119745) (lf 936856480001851440) (lf 1812111379)) (node (lf 7583834161) (lf 1008913530458210348) (lf 7583834161) (lf 7583834161)) (node (lf 14295802005) (lf 9150620984139798331438) (lf 14295802005) (lf 14295802005)) (node (lf 7315742763) (lf 1152999578522746894) (lf 7315742763) (lf 7315742763))) (node (node (lf 981886983818403986) (lf 3244337) (lf 8707863110767084290118) (lf 981886983818403986)) (node (lf 11585104751532957909018) (lf 1117009268907638868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726983244) (lf 891811142040076302) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9372026984762365821102) (lf 7305793440084505690132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 53330676293661) (lf 3375457) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 7084306414808068325404) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 135804584968234) (lf 141302345490641) (lf 141302345490641)) (node (lf 8389566565) (lf 7305649331493499338784) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13221798021) (lf 141304358985951) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 127555698237604) (lf 900827138327379996) (lf 127555698237604) (lf 127555698237604)) (node (lf 5302181903) (lf 8265096200508301541416) (lf 5302181903) (lf 5302181903)) (node (lf 57731273498665) (lf 7305604285601620901902) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980732527781374738436) (lf 3178761) (lf 1044949469739221040) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1080959575597277230) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150857) (lf 9298276011418640646208) (lf 14430150857) (lf 14430150857)) (node (lf 68726792429645) (lf 8191291195521168441358) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14832345243) (lf 3440955) (lf 9445777915210640457808) (lf 14832345243)) (node (lf 16980123805) (lf 1135030264486920288) (lf 16980123805) (lf 16980123805)) (node (lf 1135030266232471708) (lf 1112518860265586708) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 62129722695729) (lf 8560280123490093989908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1008894837821505688) (lf 3457387) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026930679425286276) (lf 9150593952646429409308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504023779) (lf 122057803939888) (lf 15504023779) (lf 15504023779)) (node (lf 1040503) (lf 1071944679626719264) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4899282969) (lf 70927023808625) (lf 8781695104366632828964) (lf 4899282969)) (node (lf 26941189349391) (lf 1116999920575774750) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 9371972902526925963304) (lf 7583965257) (lf 7583965257)) (node (lf 66527500509225) (lf 8707583856803861233678) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838725143) (lf 3522841) (lf 1071986461069115440) (lf 5838725143)) (node (lf 1466519) (lf 954870335869190202) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 9372026963314640552008) (lf 15101141145) (lf 15101141145)) (node (lf 1135039063399416036) (lf 8781713106670514438158) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86441664369572614550798358) (lf 3227975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 1135043458626453624) (lf 8523341883) (lf 8523341883)) (node (lf 123710025162911) (lf 891811143248035872) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303419347153) (lf 8560027925209495666714) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139809902597) (lf 3482023) (lf 29139809902597) (lf 29139809902597)) (node (lf 4899528773) (lf 9372026940224896368670) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 1112516664463523908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 16712114361) (lf 8707745996286051516448) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 286731) (lf 9372081034554964132026) (lf 8707863089876363362336) (lf 286731)) (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (node (lf 745549) (lf 9297942731852075089960) (lf 745549) (lf 745549)) (node (lf 8707908163813707907236) (lf 999920075568562268) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 270351) (lf 141304358969585) (lf 1062958370958917674) (lf 270351)) (node (lf 62125695688745) (lf 1080956277062393896) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995510293) (lf 7379562416274619760686) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905372803273) (lf 1044913185855193102) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 50031738740763) (lf 3457321) (lf 8707908145663846449220) (lf 50031738740763)) (node (lf 12416622745) (lf 1026930679290298440) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 9372081032898448162936) (lf 14967070875) (lf 14967070875)) (node (lf 132507192058031) (lf 882786895388819476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18144022470681) (lf 3539287) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 9371729699350954491928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313297) (lf 1112516662316040228) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056419) (lf 7674737332057157451802) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1089541) (lf 17249050845) (lf 936838887815643172) (lf 1089541)) (node (lf 57727649128485) (lf 963877532842246168) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241787981) (lf 7379562412976084877352) (lf 6241787981) (lf 6241787981)) (node (lf 128108608413863) (lf 7674512145478718750734) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 9482770506747171569856) (lf 1062957271447273520) (lf 14161191059)) (node (lf 417827) (lf 1116999921515298860) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 9371846811632964010042) (lf 1761367) (lf 1761367)) (node (lf 15906726115) (lf 8191237152325639897102) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129505521691) (lf 3424565) (lf 9445795924111591833670) (lf 51129505521691)) (node (lf 12953542813) (lf 1026938375871692886) (lf 12953542813) (lf 12953542813)) (node (lf 105181121517887267174711324) (lf 999897533097164814) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 62129856946281) (lf 8707745989688981749780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092321) (lf 3539297) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 8412471988117571960860) (lf 1728707) (lf 1728707)) (node (lf 17248821469) (lf 140749501890602) (lf 17248821469) (lf 17248821469)) (node (lf 7852564533) (lf 8560027928508030550048) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 581639) (lf 141304358756543) (lf 9445624768634053771300) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1116999920441557020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 8412679160297501147176) (lf 14027448519) (lf 14027448519)) (node (lf 66527500755017) (lf 8707556835206096961550) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516339658901) (lf 3326217) (lf 999920069864292400) (lf 99516339658901)) (node (lf 516153) (lf 1144021519413788718) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 9371909869724328706120) (lf 16711950551) (lf 16711950551)) (node (lf 110016382146554406048989228) (lf 9445669792535699652622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1319069) (lf 3408193) (lf 8707863122861712195676) (lf 1319069)) (node (lf 16979959965) (lf 1035953271707844708) (lf 16979959965) (lf 16979959965)) (node (lf 53332690001951) (lf 135800021188634) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926084153425) (lf 720660605996105754) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1335331) (lf 3260781) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8855464061865049227292) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 135805256138800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2089207) (lf 936836688792387616) (lf 2089207) (lf 2089207)))) (node (node (node (lf 352267) (lf 70927023743041) (lf 114354578391082) (lf 352267)) (node (lf 61026049810447) (lf 878297596123529256) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353743) (lf 9372026945722454507560) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789404901) (lf 738668407435853838) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429642899) (lf 3277083) (lf 8117459212916736180292) (lf 14429642899)) (node (lf 1368215) (lf 1080971125435793466) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 9150621006130030886998) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1135039063399366828) (lf 7231817312605183361044) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 105014166282395) (lf 3244363) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 8412417942723020161048) (lf 12953575611) (lf 12953575611)) (node (lf 122610245099679) (lf 999897534305124384) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153054011731837136) (lf 936833390257455130) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88253503491431971867082756) (lf 3539315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 7084324435803647606824) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 1112519962998456388) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445854497302812360888) (lf 8117459193125526880288) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889492573) (lf 8781695102167609573408) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 3506559) (lf 11342766243) (lf 11342766243)) (node (lf 647179) (lf 8264952085320225423400) (lf 647179) (lf 647179)) (node (lf 1892455) (lf 1062977067421630568) (lf 1892455) (lf 1892455))) (node (node (lf 5436088335) (lf 141304358904001) (lf 1062963868517138474) (lf 5436088335)) (node (lf 35737416605737) (lf 1116999921246863400) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 8412616113201252728878) (lf 14832804051) (lf 14832804051)) (node (lf 9150666052579048063176) (lf 882783596853985294) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 85232590957988797898440714) (lf 3260715) (lf 9445795923012080205892) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 1135017070347386952) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1112477078420455438) (lf 1810525) (lf 1810525)) (node (lf 140203773485287) (lf 891794094777827348) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 35736342749209) (lf 3277149) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 9371846792941266337816) (lf 12953575585) (lf 12953575585)) (node (lf 12987084341976450596896) (lf 1153019921904435236) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1859763) (lf 8560226083593100328986) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483200005) (lf 16980484317) (lf 1062939679261065252) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 1080971123154092056) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7315628109) (lf 9298023796645367906344) (lf 7315628109) (lf 7315628109)) (node (lf 9076870068535266394278) (lf 8707529813608332689422) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29138736029715) (lf 3162371) (lf 990900775847247920) (lf 29138736029715)) (node (lf 1466531) (lf 878304193596047406) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 8486511185782886891584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1126030764565946594) (lf 9445615749340171108366) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1279072873855819796) (lf 3359031) (lf 8781641085360360095824) (lf 1279072873855819796)) (node (lf 16980074677) (lf 1135024766928781398) (lf 16980074677) (lf 16980074677)) (node (lf 123709890977949) (lf 1071955127135223822) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926084202601) (lf 8707754996888236507156) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 106113677910169) (lf 3539301) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943860034904130) (lf 9297915703657241051164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474209) (lf 135802974158896) (lf 141302345474209) (lf 141302345474209)) (node (lf 16712114389) (lf 87964151791648) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13355835527) (lf 9445881521099733975230) (lf 8707800041680603316260) (lf 13355835527)) (node (lf 59926672416811) (lf 878297595452440606) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972615) (lf 8855446054063609479208) (lf 14966972615) (lf 14966972615)) (node (lf 62129454227529) (lf 720654008523685902) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6641530511650192507012) (lf 3178773) (lf 1153042459476590640) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 1008913530995081268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 8486529204579442917448) (lf 16711868569) (lf 16711868569)) (node (lf 132507057873125) (lf 8781641049076476379150) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14832345237) (lf 3178821) (lf 9445795936206219739228) (lf 14832345237)) (node (lf 1135009372759752860) (lf 1144039662764933220) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 105785658228184424664186958) (lf 1062947928685772826) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 132507192107241) (lf 8117288053041151606810) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11208532131) (lf 3211631) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 9298275991627431346204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 59930162520133) (lf 130853897093168) (lf 59930162520133) (lf 59930162520133)) (node (lf 13872528070710259515496) (lf 1062937480237809696) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1409156) (lf 70926889590849) (lf 129749620228138) (lf 1409156)) (node (lf 131404458745999) (lf 837761893560287243) (lf 131404458745999) (lf 131404458745999)) (node (lf 131955422773448) (lf 7379481350381815316524) (lf 131955422773448) (lf 131955422773448)) (node (lf 136905372803303) (lf 8117306060842591354894) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253401) (lf 3490077) (lf 8117504248913009967172) (lf 1253401)) (node (lf 1515577) (lf 954870336271843392) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 9298240000213807661152) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 69826572574767) (lf 720657307461222420) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606352326799) (lf 3178833) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 7084306412609045069848) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 1071955128343183392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 958547) (lf 936833390257504282) (lf 958547) (lf 958547))) (node (node (lf 88255274414894044227608580) (lf 3424633) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 114912455614661) (lf 9297933724652820332584) (lf 114912455614661) (lf 114912455614661)) (node (lf 134706081112293) (lf 1062958375723958342) (lf 134706081112293) (lf 134706081112293)) (node (lf 8389615707) (lf 8117504229121800667168) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1597573) (lf 14020102025499227553884) (lf 9445804910420125663264) (lf 1597573)) (node (lf 11745419427) (lf 878294296514854936) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 9297969753449839362088) (lf 1695939) (lf 1695939)) (node (lf 61029808365639) (lf 1153051258992459884) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 663601) (lf 141304224686305) (lf 1062970465587003434) (lf 663601)) (node (lf 7583703085) (lf 878297596391964716) (lf 7583703085) (lf 7583703085)) (node (lf 14832804037) (lf 8855446057362144362542) (lf 14832804037) (lf 14832804037)) (node (lf 9150666052579047833768) (lf 999877188910448654) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 120407194837147) (lf 3440943) (lf 8707800060372300988486) (lf 120407194837147)) (node (lf 1531963) (lf 1008922877850550356) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 98415820537870) (lf 53332555767837) (lf 53332555767837)) (node (lf 140203773255855) (lf 1044916484390125588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2214830105) (lf 3211615) (lf 2214830105) (lf 2214830105)) (node (lf 17248559265) (lf 9371954879332323426328) (lf 17248559265) (lf 17248559265)) (node (lf 123710025212065) (lf 135802839924778) (lf 123710025212065) (lf 123710025212065)) (node (lf 8389599349) (lf 8707908122574102265882) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1351813) (lf 115457138711704186634747998) (lf 7674728330355460833316) (lf 1351813)) (node (lf 1044936279962468516) (lf 878294296783290396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449747535) (lf 8855337967672552390696) (lf 7449747535) (lf 7449747535)) (node (lf 1908841) (lf 6051225688587089690638) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3326211) (lf 1071965570347876400) (lf 46731190542357)) (node (lf 11363716797751741530132) (lf 963877534318641198) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967038151) (lf 9371954901322555981888) (lf 14967038151) (lf 14967038151)) (node (lf 68726792478765) (lf 8560181040999756775438) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 121506840682651) (lf 3506487) (lf 8781650092559614853200) (lf 121506840682651)) (node (lf 12953493661) (lf 1080987063388209219) (lf 12953493661) (lf 12953493661)) (node (lf 1135030266232520916) (lf 882803943187972116) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926084202545) (lf 8707800032884510294036) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926681115943859833552900) (lf 8412580074508629049372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345375905) (lf 135803645329456) (lf 141302345375905) (lf 141302345375905)) (node (lf 16443547861) (lf 990879885126090784) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 335877) (lf 70927023841401) (lf 8707854084876131860516) (lf 335877)) (node (lf 15906218149) (lf 1008913529518686238) (lf 15906218149) (lf 15906218149)) (node (lf 14966972559) (lf 8486529186987256873000) (lf 14966972559) (lf 14966972559)) (node (lf 57731139051561) (lf 7674566188674247294990) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230220957683957892) (lf 3326229) (lf 1153043558988234800) (lf 7822230220957683957892)) (node (lf 1515671) (lf 1116999922052169780) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 8855473093253559795784) (lf 16711852233) (lf 16711852233)) (node (lf 139104396091621) (lf 9445732842930482954254) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18144022454287) (lf 3293509) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592287) (lf 1144040762276560998) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195735) (lf 135800423792672) (lf 123710025195735) (lf 123710025195735)) (node (lf 132507192074449) (lf 8781370839695903424538) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486466157489704943750) (lf 8855220868584682405918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 936856480001851443) (lf 57731139018789) (lf 57731139018789)) (node (lf 13872528070710259417144) (lf 7674728328156437577760) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 3154370575) (lf 70926621089889) (lf 936856480001851434) (lf 3154370575)) (node (lf 130854635823246) (lf 878307491728326696) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430150867) (lf 9150368781461153497132) (lf 14430150867) (lf 14430150867)) (node (lf 136904835915945) (lf 8781388847497343172622) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805780631) (lf 3178789) (lf 8781587035567761784900) (lf 10805780631)) (node (lf 8120639541) (lf 1035935129564659776) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 9372081019704308629600) (lf 6241869851) (lf 6241869851)) (node (lf 110621361578709332567834702) (lf 8560009907512451268628) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122608365592719) (lf 3293521) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 8412471985918548705304) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 98417296932900) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2023669) (lf 1062934181702926362) (lf 2023669) (lf 2023669))) (node (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 7084333443002902364200) (lf 128107132035271) (lf 128107132035271)) (node (lf 134705812644005) (lf 1112510068198965328) (lf 134705812644005) (lf 134705812644005)) (node (lf 16980599019) (lf 8781587015776552484896) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 548869) (lf 17114816699) (lf 8781641058972081029152) (lf 548869)) (node (lf 8412526037914533249156) (lf 3441021) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 8486285992607378423848) (lf 15638077641) (lf 15638077641)) (node (lf 134705543946405) (lf 1071971072536854608) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113261375774854) (lf 141304359002353) (lf 1071964470836232234) (lf 113261375774854)) (node (lf 3288719405) (lf 1026913080728641576) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 8486511174787770613804) (lf 1744981) (lf 1744981)) (node (lf 136904835899593) (lf 936826793187688462) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269787) (lf 3375401) (lf 8560289157077627813956) (lf 1269787)) (node (lf 8120639513) (lf 954873085252239432) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 9298276037806919712880) (lf 14832853147) (lf 14832853147)) (node (lf 140203907735787) (lf 8560027921910960783380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140627843072142) (lf 3408215) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862469153) (lf 9371702677753190219800) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329681) (lf 1112503468176310308) (lf 70925010329681) (lf 70925010329681)) (node (lf 2056439) (lf 8117450182627737239578) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 16980599005) (lf 1044925280483098660) (lf 1597587)) (node (lf 1384489) (lf 878307490654584856) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 9150422822457658785832) (lf 1925339) (lf 1925339)) (node (lf 131407277777123) (lf 666610813397794830) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5570207763) (lf 141303419248833) (lf 990899676335603760) (lf 5570207763)) (node (lf 91882494649641645491191848) (lf 1026927928967725100) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16443416725) (lf 9372026949020989390894) (lf 16443416725) (lf 16443416725)) (node (lf 7449960491) (lf 7305793436785970806798) (lf 7449960491) (lf 7449960491))) (node (node (lf 981886983952621714) (lf 3309873) (lf 8781650087062056714310) (lf 981886983952621714)) (node (lf 1126004372998078618) (lf 1135023667417153620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105180088500219139439820828) (lf 936847138313863182) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9372026984762097385646) (lf 7674728321559367811092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362346521) (lf 3440993) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 7379454319987958022172) (lf 581699) (lf 581699)) (node (lf 123710025113761) (lf 127555362160682) (lf 123710025113761) (lf 123710025113761)) (node (lf 8389566549) (lf 7674584212968361459744) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1105927) (lf 141304358985919) (lf 8781532974780047196196) (lf 1105927)) (node (lf 32438747504683) (lf 954870333855924252) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 8412670153098246389800) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642343) (lf 7674539167076483022862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840616371656237074) (lf 3211529) (lf 1062963868517138480) (lf 83418980840616371656237074)) (node (lf 12148056213) (lf 1080971124630487086) (lf 12148056213) (lf 12148056213)) (node (lf 16711868629) (lf 9372062987713613070400) (lf 16711868629) (lf 16711868629)) (node (lf 68726792429613) (lf 8560226076996030562318) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14832345243) (lf 3506491) (lf 8781713142954398154832) (lf 14832345243)) (node (lf 12148121757) (lf 1144037459110920203) (lf 12148121757) (lf 12148121757)) (node (lf 1826911) (lf 806232304564568090) (lf 1826911) (lf 1826911)) (node (lf 70926084186193) (lf 8707908119275567382548) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1008911880453079196) (lf 3178861) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276495052932) (lf 9298167905236374257692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772459235) (lf 122053777408048) (lf 15772459235) (lf 15772459235)) (node (lf 974951) (lf 1153009474127347744) (lf 974951) (lf 974951)))) (node (node (node (lf 9740205152083657146372) (lf 70927023808609) (lf 9445795905419894161444) (lf 9740205152083657146372)) (node (lf 61026184060971) (lf 1135014319085289502) (lf 61026184060971) (lf 61026184060971)) (node (lf 7584096337) (lf 8855473075661373751336) (lf 7584096337) (lf 7584096337)) (node (lf 108807751488355205487820872) (lf 8781370833098833657870) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671562903) (lf 3162395) (lf 1153051255569743920) (lf 10671562903)) (node (lf 1564839) (lf 1008913531397734458) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 9298276015816687157320) (lf 16711950489) (lf 16711950489)) (node (lf 1080994218402152620) (lf 9445795893325266255886) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86441664369572614550765582) (lf 3293511) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 1144050657881211000) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862863) (lf 936847139521822752) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303419314385) (lf 8707601877799440515098) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 55528894308389) (lf 3359091) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874311) (lf 6420241649148895789096) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 1062957276212330564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 17249018089) (lf 8781532972581023940640) (lf 17249018089) (lf 17249018089))))) (node (node (node (node (lf 286739) (lf 2072701) (lf 8781650066171335786528) (lf 286739)) (node (lf 3154452519) (lf 3383707) (lf 3154452519) (lf 3154452519)) (node (lf 876621) (lf 9371729708147047514152) (lf 876621) (lf 876621)) (node (lf 9003056068993060733092) (lf 1112516666208354398) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 401423) (lf 141304358969569) (lf 1153030364848504874) (lf 401423)) (node (lf 4362477615) (lf 1080971124227833896) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 8412580084404233699374) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905372803241) (lf 1062927584633110542) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 50031738707987) (lf 3162411) (lf 8781695121958818873412) (lf 50031738707987)) (node (lf 16711622837) (lf 1035937878545055816) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 806225706689396750) (lf 14698569883) (lf 14698569883)) (node (lf 140203907735759) (lf 936830091722571796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214846493) (lf 3178845) (lf 2214846493) (lf 2214846493)) (node (lf 11806492703664705503264) (lf 9150395792063801491480) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332555735073) (lf 1062947929356861476) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056403) (lf 8707755000186771390490) (lf 2056403) (lf 2056403)))) (node (node (node (lf 172037) (lf 139104664527069) (lf 990882084149395492) (lf 172037)) (node (lf 3825541157) (lf 1008913529116033048) (lf 3825541157) (lf 3825541157)) (node (lf 7315529805) (lf 8265006128515753967656) (lf 7315529805) (lf 7315529805)) (node (lf 131407143526599) (lf 8117234003248553295886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 9482770506746634698944) (lf 1071964470836232240) (lf 14161240211)) (node (lf 417811) (lf 1135014320024813612) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 9298059838636526469184) (lf 52232641470535) (lf 52232641470535)) (node (lf 16846266603) (lf 8560172033800502018062) (lf 16846266603) (lf 16846266603))) (node (node (lf 51129237069845) (lf 3473717) (lf 8191345275000580702288) (lf 51129237069845)) (node (lf 16980123835) (lf 1035945575126450262) (lf 16980123835) (lf 16980123835)) (node (lf 105181121531399715324264476) (lf 1044933529370951694) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70926084202605) (lf 7674737328758622568468) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88521357631641) (lf 3375461) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 8486258964412544385052) (lf 1859779) (lf 1859779)) (node (lf 15101304993) (lf 107764152565808) (lf 15101304993) (lf 15101304993)) (node (lf 7852433461) (lf 8707601881097975398432) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 140203773386943) (lf 8117504231320823922724) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 1135014318951071772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966989007) (lf 8855401018067335692328) (lf 14966989007) (lf 14966989007)) (node (lf 66527500754985) (lf 8781343811501069385742) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136316053) (lf 3162383) (lf 1044956066809086000) (lf 117110136316053)) (node (lf 466983) (lf 878307492533633076) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 8412724213885960978504) (lf 15101255833) (lf 15101255833)) (node (lf 110016824881924623630434348) (lf 8191345238716696985614) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14832378013) (lf 3440961) (lf 9445732885811436437596) (lf 14832378013)) (node (lf 864793395117523100) (lf 1080989267981631588) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332689936415) (lf 936847139119169562) (lf 53332689936415) (lf 53332689936415)) (node (lf 70926084153393) (lf 7231844337501482516506) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359175) (lf 9150611967044938924060) (lf 56629748359175) (lf 56629748359175)) (node (lf 1876069) (lf 129754385449008) (lf 1876069) (lf 1876069)) (node (lf 2023655) (lf 990879885126139936) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11611119749) (lf 70927023611969) (lf 120952453464106) (lf 11611119749)) (node (lf 91277957943850287122169894) (lf 810740295393411083) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 9298275998224501112872) (lf 132506252353737) (lf 132506252353737)) (node (lf 136904835916005) (lf 7231862345302922264590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546503) (lf 3293467) (lf 8560181070686570725444) (lf 10671546503)) (node (lf 2023591) (lf 1116999922454822970) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 8855473106447699329120) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1957999) (lf 7674539170375017906196) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326811) (lf 3260747) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 6198817661073102192664) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 1044933530578911264) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153054011731804368) (lf 1062934181702877210) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 8264916056523206393896) (lf 5436416069) (lf 5436416069)) (node (lf 130307497681093) (lf 1153029268759904324) (lf 130307497681093) (lf 130307497681093)) (node (lf 2056315) (lf 8191246169420499304480) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 68727329366109) (lf 9445777888822361391136) (lf 1106053)) (node (lf 11745435815) (lf 107213658325003) (lf 11745435815) (lf 11745435815)) (node (lf 876611) (lf 8412526037910170271784) (lf 876611) (lf 876611)) (node (lf 57731273482311) (lf 1112518865902731368) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5436219407) (lf 141304358772929) (lf 1071971067906097194) (lf 5436219407)) (node (lf 3288703017) (lf 1135014319756378152) (lf 3288703017) (lf 3288703017)) (node (lf 14295916741) (lf 8486403089496225153070) (lf 14295916741) (lf 14295916741)) (node (lf 9150666052579048063144) (lf 891790796242944014) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 85232590957989897410068490) (lf 3309867) (lf 8117504250012521594950) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 1144024264971190283) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 806234502782550030) (lf 68725987057755) (lf 68725987057755)) (node (lf 131407411994799) (lf 936830091722620948) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 53328528793625) (lf 3293533) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 8412724187497681911832) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976316379168) (lf 12012879914) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 1728691) (lf 8707800036183045177370) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630683653) (lf 9445872513900345131228) (lf 1071946878650023972) (lf 4630683653)) (node (lf 128104447402149) (lf 1116999920173121560) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 9371810772940340330536) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 8781316789903305113614) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29139004465171) (lf 3227907) (lf 999907975236206640) (lf 29139004465171)) (node (lf 1466515) (lf 878307492130979886) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248573974) (lf 8855446067257749012544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1941613) (lf 7674737325460087685134) (lf 1941613) (lf 1941613))) (node (node (lf 88521223397525) (lf 3408183) (lf 9445723872015111913552) (lf 88521223397525)) (node (lf 12550774941) (lf 1144031966183538774) (lf 12550774941) (lf 12550774941)) (node (lf 139103322218709) (lf 1153019920428040206) (lf 139103322218709) (lf 139103322218709)) (node (lf 62129856913489) (lf 8117504222524730900500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863954585) (lf 3359079) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926090784102505085681668) (lf 9371702679952213475356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 114354578415664) (lf 17248821457) (lf 17248821457)) (node (lf 16712114357) (lf 882793492458586144) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13355901063) (lf 9445881518900173848766) (lf 8781587017975575740452) (lf 13355901063)) (node (lf 59926403964965) (lf 878307491057238046) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 9150593959243499175976) (lf 16040714439) (lf 16040714439)) (node (lf 62129454227497) (lf 720654008926339086) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7822122132367603810436) (lf 3227925) (lf 1044957166320730160) (lf 7822122132367603810436)) (node (lf 1515699) (lf 1026927929504596020) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 8855464086054305038408) (lf 15101239497) (lf 15101239497)) (node (lf 139104396091627) (lf 8560289127390813863950) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1810589) (lf 3195205) (lf 9445777922907221852254) (lf 1810589)) (node (lf 1564735) (lf 1080990367493259366) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1112518860668239898) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303419363565) (lf 8191075029336124031002) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15235063971) (lf 3244399) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 9372062967922403770396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 55531981545509) (lf 140749501890608) (lf 55531981545509) (lf 55531981545509)) (node (lf 113643749955258445950943288) (lf 1071944679626768416) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409180) (lf 70926889525345) (lf 130849266073642) (lf 1409180)) (node (lf 104465350049934) (lf 837761894164414504) (lf 104465350049934) (lf 104465350049934)) (node (lf 131956429430990) (lf 8412499018511429255212) (lf 131956429430990) (lf 131956429430990)) (node (lf 132506789404873) (lf 8191093037137563779086) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214797335) (lf 3440927) (lf 8191291225207982391364) (lf 2214797335)) (node (lf 4362543157) (lf 963877535526600768) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 62129856700463) (lf 7231844334202947633172) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 122608365609119) (lf 3211601) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 7822176175558769311768) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 1153019921635999776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 958515) (lf 990876586591256602) (lf 958515) (lf 958515))) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 9371720700947792756776) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 990906273405468723) (lf 130307766132933) (lf 130307766132933)) (node (lf 8389615675) (lf 8191291205416773091360) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 90163175047204) (lf 1204359)) (node (lf 15503515811) (lf 878296495538143256) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 9371756729744811786280) (lf 1794255) (lf 1794255)) (node (lf 108203214782563847118798918) (lf 5682263785514463297550) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219425) (lf 141304224686273) (lf 1153043558988234794) (lf 5436219425)) (node (lf 4362477609) (lf 878300894926897196) (lf 4362477609) (lf 4362477609)) (node (lf 16443482325) (lf 8486529190285791756334) (lf 16443482325) (lf 16443482325)) (node (lf 9150666052578913616040) (lf 1044913185855242254) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 837756402579759250) (lf 3457327) (lf 8781587036667273412678) (lf 837756402579759250)) (node (lf 34638576050203) (lf 1026937276360065108) (lf 34638576050203) (lf 34638576050203)) (node (lf 68725987057693) (lf 135799215882254) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372026984762366017742) (lf 1062930883168043028) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 35736342732825) (lf 3277151) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 8264852999531353325596) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321425) (lf 114361222430762) (lf 15101321425) (lf 15101321425)) (node (lf 8121131109) (lf 738678302637850656) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1613957) (lf 115457138711704186634747966) (lf 8117450188125295378468) (lf 1613957)) (node (lf 127554691580068) (lf 878296495806578716) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436465167) (lf 9150485872852442087464) (lf 5436465167) (lf 5436465167)) (node (lf 62129454243941) (lf 693632410759413774) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801155093) (lf 3514795) (lf 1153030364848504880) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 1008913530592428078) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430036119) (lf 9150666030031676768320) (lf 14430036119) (lf 14430036119)) (node (lf 68727060930661) (lf 8707754993589701623822) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537361557) (lf 3522871) (lf 9445732879214366670928) (lf 10537361557)) (node (lf 16980123829) (lf 1080987068958376032) (lf 16980123829) (lf 16980123829)) (node (lf 1008927827197329564) (lf 1112496870032703508) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 62129856716849) (lf 8781587009179482718228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454621) (lf 3178857) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 9371846795140289593372) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 120958292295728) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16443547829) (lf 999887084515049504) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 335897) (lf 70927023841393) (lf 8560289139485441769508) (lf 335897)) (node (lf 15906218149) (lf 1026927928028200990) (lf 15906218149) (lf 15906218149)) (node (lf 16040714383) (lf 8855464068462118993960) (lf 16040714383) (lf 16040714383)) (node (lf 66528037642313) (lf 8117288046444081840142) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957885309060) (lf 3375385) (lf 1062977062656868400) (lf 7822230220957885309060)) (node (lf 2023609) (lf 1135014320561684532) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 9150620998433449492552) (lf 14295834777) (lf 14295834777)) (node (lf 132507057823917) (lf 8707908115977032499214) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 52229017165851) (lf 3342661) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 1117024662070427760) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862875) (lf 98417028497440) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303419363537) (lf 9445453626350655242266) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 64328745918533) (lf 936856486645727300) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303956283625) (lf 8117450185926272122912) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 81605370723245044522893318) (lf 70926621089857) (lf 990899676335603754) (lf 81605370723245044522893318)) (node (lf 1071961176664227982) (lf 900827139132686376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 8412616112101741101100) (lf 14698586323) (lf 14698586323)) (node (lf 128108608430249) (lf 9445471634152094990350) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715631349909) (lf 3195173) (lf 9445669822222513602628) (lf 101715631349909)) (node (lf 4362543145) (lf 1080971125838446656) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 8855473108646722584676) (lf 6376087579) (lf 6376087579)) (node (lf 110620845065368920025317422) (lf 8707583860102396117012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7010483411371519295630) (lf 3391829) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 8486258962213521129496) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 135800692277284) (lf 1843297) (lf 1843297)) (node (lf 2056437) (lf 1071941381091885082) (lf 2056437) (lf 2056437))) (node (node (lf 125905692565637) (lf 3187075) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 7379481348182792060968) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 999913478498795600) (lf 128108474179749) (lf 128108474179749)) (node (lf 16980599003) (lf 9445669802431304302624) (lf 16980599003) (lf 16980599003)))))))
set_option maxRecDepth 524288 in
private def p36192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24da105c23905e5080e105801b04054b160298273010d4b0e23f8512a583140c3cc5289a5121104221913ca57f05d493352bd922e23ba49fc2d512a624fa474ca0111d14aee34f869d0b8a18ea1e1c3a907854ace286817925654ae60fc823ea56f0eb421452b5875201141e24995932a276c4ad52b3a5420482958c80510a94abe6378c5910ce31ca94acf47091a4432487d295121d2a765348aa105122a72956c5910a55239e47380c513fe2352955c14902020712954c12900e526ee4fb89baa54f11f43cc526d8b3249b2947c5a1251d27a64f4877aa54b02647fd52a3824e4a8600f808491f326ac47c529f81323fda94ec02308514a462d292468953100c948449b8952126c945529b8eba11c246bc9ef11ad4a664fa89a6a52f239c94ac9ff12a926264fb8988a52713142ba52918ece11c2947c75b0fce22a2920c50124814a36214928b8d661ac43cc5289a24e447c2239118a24f10f421d9126a4af16cc23945a98b52495a943c429250b0ebc3cc5283827201ca940c4070ed149fe2038472a4fb160c295527b857207d293cc0991fd549de1be8278a4eb0e5c0e45273a356271a918c5bd248d105620a8411246149c6042801700e549be2d28476a4db128429f526b8eb6210c392499194022642934c7e71161499e92f9265802e0212931c3a9007e17fc1e2526181561434090525f829e01ca92ec7d10f9a15f292dc7d10f9a15ca92cc2e30f2a18d24e1c0330bba08c44e183b891db276c4765257909215e292ac57b132d0e5e1cb839f05e5494e15b82b5005545b6926916c87370e6c17952518c560fe41ec49279342249a927c01900f149360b8817305e5273e108915c8af726844e745778af6107c2bb524b8842109c2ba470f8e1e1c1c21451ef8f9a0de48f748558f9a2152924c3190485491e3af8476a48b22ac26c88aea4871d9c23b52418b3a15024b9c973083548fe4ab8976919327bc464520d8eca11da506d20d1419272650089c8a47b1a3c919523b86e622541d0432585560424192523985560c9291bc2dd05b205fa91ac94b141f283c50652338f960c643f65231814a04424abca0112ad25464a88953141524b64fb892ca45f02fc15e4941941e250233cc679245b086c31b522386de488a915c5e90f3148a6072847b0969489e8ff82bca44b1f342b1885505d213024f3c0bb13ce0af2911c21704ed48863e586890fd9479e3e591e6a43f12543cc521d8f721b7441b521b86e20e82900c7c305fa480290cc37d0e220a0610b8280a42f1f2c18c87b10d1e1fb290ac68f23e9484e1be8722930b1f0c3d0916f0fb624ce90689849183230449942bd85520af2908c7cd0ff621424bfca0512fd483e0978f4e926b0b543ed8935241b283c4f8490d93ca2432905c2b3100e0c9a904c94f13eb27dc4fa491d80fa2472903c71104f5481648689e513f1480e18287c305521e8c0f092018fb60aec8ffc92b13e506161bf817e830306041748184a3fb1e3441b51fb918225428fcc5ab0a7d26f64f289bca3ef1f2c3d991f105b61fb28fac7cb0f6e0c3c3f649e7a3e603ea461c8c313ce1dea8f9c92b11c147c62e286369257281449551ef900e21528f6c8c3126a0b528f5c94f121727dc48549b7941e26da8bfc2d522fe237a8f4c2210e1a18e28f3c7b10fd9278e4f289e2a3cb1e4417951e38f7e0b2a8f0c94b0711238e203847481e703cc17948bf917e238a8efc2b30f9a201c3cc42cb85620b2a8eed0ad102a429a8edc7f706470aac19151d9941e261213ec7fb10a509ee13d82e704f9475e06291d592b623664ed88d8a3a7141c09051d18f1a182a8e7c35b07220b548bf894a8c271f3c10f85cb0c69183630687810c25341e6838d099cba027472b4d078132026c74c4cbf997e341c4318d08a39b053c8e5c03f00e547263de8608a38f225c1b98854a38b0c5c12151c38292470601d8072a37f10dc223843d1d6e3b141d591bd897a0f5a8ddd1a90bb2270e4ae8669117722ec4e151b984be46de01e8074a36b272c4acc9ef12b112de3e484b6a36700ec0aa8072a36300fc1e2491d84e20b5448e89f712710f661d583d8923f00fc03a424593ca247a11fc23f05b609128d7c2210b8a18d28d6c44d075601541eb802b08e601cc8ba808501d604641bd85650366060a8d3c745234d092e036824aa35727fc48751a9874a10cc2ec80330771469e21985d90d9946964ed8994a3470e942f083b8a3430e9421985e100720ee248bc8bb122d467e3558428a33b00e41d283b903e6466e4ae89039342240a8ccc7590d561b9a488ca01122145de8bb8910a32f114c23a51958a1a10a28c9c4510eba11d28c8c7630dcd463e35382670495463601c822d0bba07ba8c5c3130741462650289e892c327fc4b0518791fe280446351858e661b328c1c6a50d99460616a892922ff283c49a517d8eb245ee228847491130dfc3fd8888919f27fc467517993fe239a8bbca0111a124064f78900a2eb114c04351738bb61b324d4c9ab135145c61ac82ab048e0c8a8b7c47b096522263e68569111221528b6c45f011545ae3e6871b22d3088431d5167a2ce341432b8c68a2cf18fc3228c6aa2cb086c31a51638c7e17042f2516185ee0aa40f482ba99db1f1c3e48cec99170d641ad8c8aa2bf0bdc1c5515d8b8218823eac7c30fa92e3e17b8301171d) (ReplayFast.packedGroup 6 0x4e3e1d583ff13dd4db6052936ca71b201c1bc8852a65f00dc997538b936220628bbc26d22ed17be288850f0bdd4e2646e89728bdf17bc3008798a70f469420d48d39342234a9c2c49d27070fdc1e153818bfe081a9bfc96511d54df62f09184a6f7166429e51858d464612943c5010b3214fc2a0849f092a208c9a69286a6f313f49b6858522f24b929bbc7b90c15469e35291a6a6eb111c49d537391ba26629b8c27304ea0bca98bc585262d4dbe280853c89470f0c1e285eb09454db60af84ff0221030e06188b4a6d71a9c125536988be0212928c44324a125fe23d84b3092225fc4c35367894a0f0a9b2c021040d4b461d592d0a6c701641795361814a03129afc4b909094d7610b8278a37b115c8de535b8b0614929acc5f713b54d5e48b88b886430c7c1908936a6ab073c12981ed016a22da9a9c62b0d314d4612f803d00f14b4635592d087b718b41ed534f8b6a15029a6c6af26971ab43cc52d78d4e073c96b527b890e0ecc93d80d8a6934b043cc86af08514d1e3538968a68b25a44ce531188864c429a1c8cd00cd181627081ca81bf181495a40d981be006406c53418206072a99fc50f0f314cf637292b7905e208c96092b70f314cbe218932ea67711640435339891a031299bc3e326614cd600483d2a66720a437253318bba0ee2997c48d076d4cb63f385bb11654cae20283c4a6530de44038858a45717d491553278b8a18d2992c4210dcd4c8e042805105e54c86476841aa63f173c373531d874a01341f2801512be0eda98dc6ab0eaa1b9a98cc4ff12e623c408844a3892e128c3cc531789f2149a98ac3d126260eda988c5dd07c64c42989c96112a94c461dc861b12aa25841e9530f92c2231297fd2ff03e54c362f081cf0da249cc12552e3806e4b8a985c01512bd16a63ad85a9109217b2984c8490ae507ce052812f022103be2f080a508660e9403586a5039e106c4b9896b11da24144ac811103e603041de40eb81d603bc0155307814a04428bbc07f22ee092a982c14f00ed4c0e01d8070a6031ef425546bd886a20543a486d28d77123401b84350d7a1aec296899525254bfe94b9292a5fb073c12552fb8c560f5297cc95509fa24ea97bc1292395465622d9194a5eb1ef430552f3886a20543a486cea5e312f41ea52ef8d4a073c976c01512e54bae22f9266a5d300f403952e787ca0eda970d2e104954b964c78526a5c71b348da9292a5c324644b952df825201da96ec3ff07b117b6213871e83af075c2f652db8b7613ca96cc13724514b5e136824aa5ab250c4a641d583aa00aa959c8150a5946fe09b91be8be717cc3038798a52712341de52918b8a182a944c00f03dd03fe02080fea4d745e427e8111002224ea08ac4fd014a0452928c61b07a5490e37f92319342259a914c0ab024117b62f686270b99480622c8055011546fe05580d6a37b18ac1ec51bb80aa25228c7c45900aa02128b7c45d2525270e1f889c2a2bf112c8df515d8f464802893c3f12375281622892309407116c9484a018b6e490a4ffc6b324d516a622d85a893ef1f2491449cf8f8e273a4f7c4552379093e036824e93db1f1c8ae46238f8e188a312c7c70c49187e3e3861e8c431f1c31043b7874a0eda126c06d049927ae036918e87770e941dd43bd874a0ef21dac3a507690ee61d283b889671f2425949e98f9245ba3ecc7c30fb11f763e187dc8faf1f0c3eb47db8f861f6a25ac7c9096921063e28840907b1f1441e483f8f8a20fa08bc06b022d04560358114822701ac08943d3874e0f4a088c06b02210aee15482ba857f0aa415f407f80d201fa1e8c3a707a127961ac915e93a7254c94449ab88ba4aca4a9c439224d252622b925091f7254c47d48e592a6239245ec9f7117900564a480149233252448c490592922412478c94911e123764a488dc92d328044b448ff940223fa4c5c9ab131526064d5898091eb26ac47a46a993ca1aa24d9c9e51365271650289e893632814501499b940a26c24a1ca05128523ce50288f2916f27bc45b496593de259249dc9ff127522d64ff88b492e327fc4e9496f93fe266a3bdc9ed0ef525b64f5877a8d532714354441b92de106a4b5c96d083525a64b5841a927b25c420d493b92d2106a16ac93d05a924e649d82d4917b24e416a4015917a005245cc8b9002922de45b8014916b22d400a52c9874a0fc42ec8033258b10cc964522d8f9e48b233cc7cf0cf109f63e6827ca4430c6491051e98f9e47a28fbc66f23ed47c63e791f0a38f1f348e351af8f9e46ba8d4c3f123510f761d583dc87ab0eac1ea48518f9a21425c7c303171d0c9e159832690b31f3442c48538f9a214a242c3ad09091fb63e587ec90af1f3442b40b1856e02c231bc7cf0c6d45a63e791688c771f3c31d46338f9e18ca8b0c7ad22c145963e791648c6b1f3c31a46398f9e18e21edc3ab07b50f5e1d583d68b9b0ebc2e643c187520f021e3c3a9078d0f161d483c483b30ad40ec44c18fa2130292cc45f2589485e3c59258a363226490b4ced8f8633b24edc3a923612766380855913b2267e4ed899e81ff0bcc07f92d3858a0352968c45708514b0628292c093bb107c29f49a193422772967c5eb0bf61e620eec83b0e01030e0ee80c2a59b03d40e252cb8d461c02964c3b9258f46d436648cd929223328c4c5b108ed24de16a877b2312)) (q (ReplayFast.packedGroup 6 0xf6e02c83daa5b71f9c96d536380ae4d8a9fac14527e9529e41d86fca94b27f43ed54a38a0211542b943c7807e0f1aa50c44307a1527e11a92050fb5527632c87daa93711ec24849378b8224daa4cc05508b20f5a97dc45725f5525e3ed9495933627ca9b2c01726c9524e2278472a92347fc15f548f804a081aa46c691047d522e2298084a9131e843ec45378a6e1eec41b54878ad20dfc42b4e79a90e39bc73c85d91cf5521ea4385dd0bc23b7aa43ceb10bb63abaa3fc7c3060e038445e465f8cbe30fc3238c3aa8eb0acc158947ea77701b49dd46d3846608c46bf46cb819e51d2207c6cb081e1b4aa42c09d01223472a41c70d07b1335e1f98cd6a90305444168544a8ff05441ce882d06a551f61168c5ea8f71d5ca0d54798fc222ca8cdc3b903eb466c0fa54778fa21f2c27749c388560e944e154758f820b2aa39d0a5011e3aa2a38c091013a3a52a37c08f013a3b1aa36c49f25810efe460877a83ff07fc1df860ca73f0a2410791ce99af0fc41f590ea8cab195466b4cdf8f464e7a331c9f513c1197e330864b19bd1926324865f0cc631a2a35c43f1d2d51a63e787cd0e3d33662ec85db1b01195666c94690cc61954630546999b231ac32e8d0299b3197c332865918bd335ea348cd919ae196c6714cd98cae198466c5469987a30fc3298c38a8cf11443af8470a8cb1a8c21e893a8ab70564256855aa8c701544f7546192ae4cbaa2fc4f9087625a29c1c06d2705409e02783d28207040c8135453a34a14baa25c45308e5512641d8558a0c7049482dc01900e5410e02783d09e0f16e423c4d8d8a1a05bc2ba41039b1a416c0a781029b1b3c1c6c6503388023d9601f83c29e0f410c4aa917928b63c1c0a68073002e40cc0478e7908a602140ac816b1eca412e27e81f2a087512c829904b20c6416c218905f2085418ea2590532096053c8e68077208610cc1309062a0bf05348e5504b829a516c783802f20be512482d91cb00e6410ca2983e5209616e42268472a893053c2d99257239a107c22690430a7e412c24392e6a0bf516c783802f07be517c82d814f0b66473403b904304a20e941db848707f650ec2a2904b083e141c28094391eca417c39586e100d6110483194492801517e1ef945b1e0e4cbc2009042a8bb2654296545b82a64702a2cc5bb073a072a4ccc8f1133141961db89950a4d409e7d6809920653636a2590529b17114c0b58084820701dc130906300e6005c03b8251239636346c59033011e027473c905308a6499c8ba85b324ae50e40b981710206072c1ce83990ed24964179410382ea417c39590270d4a01b48218433074a36346c5906502064932832c27320ca137ca2bc4472801515621583b6a8a700ec01f8f07265e410aa28c6a5049d513e02683d0a89b005c00f8507028a049403c83390a81512e04e9032a8931a948135447829a01daa22c201040a1a048fa54438f3e1f528e3c2210c6923863fd8563238d1dd607182fb01f6237c47091d9125612cc3ba82bca3d700ac929821d05e51ffe8f583908ffb1ff43ff8428894b183c02184a486d30da441f54418c8227b2a1fc27502e60222a1ec4f9085a24f2a1dc14f0a7d50e62d98476a86f1e8c3ed533b80aa4ceaa1ac7f1107d50ce3d38301245d50c67ef88151fc950be443837d0e2209f2a16c86328570d7c1c654298e16215aa13c35d071950963878852a84702fc07d4cd599aa30fc61d864118713356a11865b0c9e3352a11ccdf0c8a3362a10c35d283f21d418187d924120e32a0ec7e70b7613baa0dc6ab0dd150663fd8854a82f1d8c238527d89f249f2a0ac50108b610a29f0c3a727c1504e2c08468a82319a445d8966a81f0dfc42c540d8b1a1cec234540b890a4d2a9eec5ad27b9502623485170d91501e4db8620a80b051403b5403807a497aa00c53f0a8a13dc40793ff92764ff64e386cea497492c2b9837f10a54fee486892e921308d448485e4a7f3109c37353f7827a4fd6283853e9213266c48453f3a4120e2a9f8c495093e4d329f7c4ad26114fb62838124a7d7040c07e82f2a613116c984441b88364fa68d28524a45304dc0b79228a6971bb437387fd26954f9e22e817501094f9649d8974a7c7029427e92ee93a3095c21787430d4a176c36693db120b24144e853e1a4a21a8c9d653df909215da9eec8290a794f6e0e781eea7b311742ba53d789fa25a298cc0a526314a361d5928c921f00e448791a2a58b0e942ec874525894f562868186a34710cc8d153d38d561c929e8c487076d49860bc9260a79f022c131824ca79b099c00753cb8e8a4b229e4c5cf101e1baa9e3c2590d464ee49be400f80d61a944b988f11232003a9e2d19b03dd469e12a91a6a78700ec03a534788864d1a9e0d31307714efe0bd8084a77b23a4488800f801e04429ddc6a504aa1b349dcc57b12794ede22e8084a76b142c21453b3807217841de53b1938a284441f53af8d4a24ea9d6c96512d54eae25f83d6a75300ec09f8072a4db14040aa926ca7071a944b444a5894a4e0a946c4572519092e352825504954e9e352824a801f003c12553a5828a01ca9d1c431091a4cbc4ca9316a74320542c8852ea73f0bf43eb539d85da09e29cdc5c907b94e6625e938f0c6a0f729cbc433076d4e562a0853f0f761ff43cc539387fe46f29c8c501097a16641ee87150ae5) (q (ReplayFast.packedGroup 6 0x128e20284a2a63b00cc98e52ff806e4bfa986c25726194b8e21a92e2a4d701ac935552990ea54a2301c4470c0551962179464a8431e74a10543d887650f29a3c06d268d4c4601c9310a6f304b49bc539988aa4e629c8c455272116a622d85a88d77106435d515f8886457a821c4452085499617e9264a9ab21c4a97549d8f3e527232fc25529a91926324865ea66f00e499b537d88664df2949c03725254576154915caa7b18fca9e552785fa549aa8fc35f2a3d409e2229026aa270d94a8954db8c8a536aa40c5b529014ece21993b2a86f0bf4a1b543f88be50fa9afc50926bd04560978114939f19144e752c788664b1c1dc46cb861a1b2a0ebc6b103ad48863d99220ab1b0f8c928558987fa5622ac5c3e50771562622694d6ab0f141c09e8540ab0b0dbc13f455789f2155aa24c5832891560e3df860893df0eac4f75213a4261c7aac0c5c50ce64592abfc04326cd55f601f8078aaf710e41f494caaaf316aca25537d84b24df29bdc50126f54e8e09893a2aaef05bc286813b024155d61308074aae7166c23b55718afe512aab7c37b04f155b64fa8944aad7115421455698242107c04255679202244aab2c40729ad14ce2998428aac712f41ff92faaac301549c954df89f214aa9b6c055271d4a161d69284a537114494d51ad88a60fec02a94df235a463c23a83d9043a0dec3868278a4c304ac9b6413f827e4982aafc0f926c304ac9b049d180622742aaec4351322272429384190d99556e02a94b2aab3100c9315557874e13e4220893aaaab100c8c955538ad22152aa8c40113b54f861f593e0aa9f173c1e049d184622742914c50d2451553620185f70789552e36f89daaa93113423a53c5a78a0ee2821c3e52085551e01f849d0785551625e84ecaa87113c23b554189f24dd2a16c3eb24a145de351872d0d9944260e791768e4f113c88447218e4e10843905265aa4e47fc66f471d80e6114c93241d5875601640ea47198e321c7421449518fe22544a16553f8fee206aa9ec2130de627b2a9dc79f0cb654e618287d6aa6f0c1433087dcaa6b16e423b553381c603eaa8cc7a32a3154c648188b8aa5f1e7433087d6aa5b083c11a552b8f520af2a94c3030f3a1fdc1c6895192a22062a93c7a3057554964a09238a9531e8ca5455238fee48e2a90c37d10ad547e431951d8fe22102a8dc375064d546690494a8a7c700d49f155178fb2206c4d889f2a83f1e74a0f5515905a1502a89c7f91081544618587bf03f60b2a3ffc2ff0ffe08d2a87c8350dd154364ac896aaa170fec23c550982ae4ba24f5c1cf13d5541e4198798aa0714042279502815302a40708110aa0b015401555038b3615e2a7ec4bf0c620bca0f9d0ad03e653f2a80c4250e5153fe12d8078a8c70eaca3141f383e6231601e825b00e907ce85688c5215a07cc7c554fb88b201548c783d702b212b42ab41f383e64d5622994e4a57f0bb411d51098b4e11ca0f9d0ad03e63e2e04e90fa9247117495f4273913e072a0f9c273208a42b40f988c581323f920f9c46b0afe0f7c01890ad0456470ca238f2d118a03d41fd840721e24434026808f1d62248c0f981cb029e440a0f9c0f50afe248c0e4815902d605d47c5910909fe160c0f9911511d61d7c4b292512225248e1c0892322ea022400b8925836201ca491c3a7215a1cac13182a71246249447f908500da4d52462d0ad288e11ac2bf83df006208ac39594fb29fe3ac41fd840721e24434026806711962314493896124a2444c3af91152a06440c2c1910902ea0224a8081c8aa07497c0a78017039645d4a80c38104c60a9aa7dd0ad08d653eaa7fc08f215953ee1ef80310456379c6f483fb080e43c4886804d00ce23144b09251222653eca7ec08f1d6153ee92c943f27d509cea4690ad208a08ac3958099013a023c7f290fb1d6211bc23591c31e5a511c5f794fb16f605340398bab210a005c8ba93e7010a44240b58f8b04e613fc097911322061a9c22389d91076137ca40911484e72dec6f38de904ea09cc9f554fba3863cb407a814d03962eac19d80bb1829511e1289446a9f3027c7f2470380aa25f438189a108321bf2978c45525e153de25e94a2a8bf10b4a2f54f5895a0f72a79c04f24a153c6341860ca7cb4f9423454ed888e20eca7654ef9d6202347f254ed89f22762309c0210c260f62a75c4432995490e2219243299553a637f89df9232277aa73c5c50c6553962dc8472a96f1134a5b530fa61e019aa71c0f50afe0722a70d175002e01d2a6fc05522e9529e0a68070a81b01548de46038d4e529a2f8c6030be21e624ecc085010e056413189d88e0711644be8975134225bc2ac855502b212b404583dd04c61854381523f887a10ac997923f281953761558363127d536e10894d98b82188aa6bc76308e9535635293caa34700e48d1895d122e15ec2f08433039e095c352919d28a21b4415c831d101e0d52a69c26100ed524e2cf9492a9a313f40968110a8ab00cc1f79454a99f16ac23854cd889a16aca5b54cb809a0f4aa64c59b08e5531e1db89950a4953162db8478a987130c23954c18f0212aaa5fd181286552f633691aea9770fd41e154b98e5611e2a5bc3fb08e552d60ba918ea9670eac1fb89eea963094403a54af8a024f7295ac3f92569508e17d9422a95b03944f454ab8fe220f2a54c2fd0fb1) (ReplayFast.packedGroup 6 0x46842f0895d2bbe3eea9d2c6a3088624ea8eac6a3088625a224cd32f23aa4ce20bdc37310ad02b624c80ac804b4b0404e817b004a10f49c8c09b1fad009604e964102f600cc012809b1fae3e8439886a30bc24b1c12b8fb48ccf055c03b4025813a59040bd842b074a009404d8fd11fae1cc4a848fcf0b0213e4234897727063ed22f6d0cd2b4a3dda09fcf1b2b4a3baa012c03308560e94a84809b1fae3f3c398813f08d215fc2f6895528aa0ee499784870b9e009477a45ed88ba2584a328f4d02f214348c785751f960e6e256944e827f0e944bb897512ae5194997813e82f7590404e817b0736026c3338fd100aa00f47da85ed27263f4a2f6c6a5087600cc21583a50e8646a42ec92c712aa0944ad2807102863d321cdc45f0856582c04d8fcb1fa20e6c7d091a112ba25544ac891712c225bc4bc961f299618542f68fcf09f2160423480890e560564ace87208bdb3e848d0895d122e587c4aa845f08560e940438017274a17b4ad28f4c873700cc215803d1f6a01b4352839b2a123f3c27c95570b0225544c7846907721afc954852a87371a9403683a512ee517ca848fce82f7590404e817b0736026c333cfa12342257448b961f26750e6e019845f08560e9404d8fcb1f4210e402691a112ba255448b8961289e12b4b0f808902f23d3403585ed127613f41cd8fce8bdb1a947da439b88be1664280926d0aea3bd40bc8f4d00d6029445a81cf1f6905eeb20809d007a17b41d5805524a6026c7da86a52bd656cc02a845f0856558c25e93911fa60f747e787432352176430a863112ba15ec45d86c90cce203c40a87d31fb221242d08577115a05ec1cd45edac82027422f842b01363f2c7da843900da1a94a848fcf2c86258c4bb944f299612b430a93ef08d21cac3a38fd9109216842f69308a7df10e421583a50afe16347ec884927de4c244aa842723521c7c3ad8fd2ac870e944ab9383265e13f409fcef5027e3d329f7c961127613dc9f7944ea8a74cbc246813128a6256ab20c09d2c7f026c7ea563d8c620f72056c0ad26bd58ee3ad87e70d2d4e461d59390ac731a9412a86cea6eb01b49ba546580d65192b01c03d2c0558de4078236ac6b015425e83dcac6700dc96256318d461b3ab17c41912ae26441da86b90a49009601e825b00494e469c89414804b054c16380dd004a08224dcc9c51372273ab14c2632bea41b282bc43320ae425cb13d1a1007258a2b12c6a30e66584a8a1d6271e75092eb12824b0e66450ab13d6271f2958b6aef895c849710ccae7824b20a558ae79d96251e1d243e48795f4ac5325742f095deac4f56c489856258e8a092ab11c347040d519627e9464ac433d3477a81592b61587e13195f51f694a3e9478468a73b0ba49ce561d92ba15ec207531980d64c62b0dc5e127893eb62f085d91f595866ad28f68ac2f178496356158bc257c2b09c0390bc20964963561185620ad41035297a52e4982b07c6a51e15583627284df0a79582e21c843b216d580e12d9602ac131a943519076ac0f0adc15880db1a7158162c790ccac032124b00533180724cc2b01c15300e158062d088b0abf71854afd55ff85ce060aafec6a52b4957ee34c869b0fce1db2afcc0e705e557de41c92caabeb1a9412b92fcabe7095c839424b8bb21a9412a824b000a4b1a8ffd1ff295157c635192c6a4e71d0c39890e08497469c939824aabdf0dd413c55ed8ae222b2af5c17d04ea4802ad9c4592b65577e12c857b0d4a577c8c15339825a00cc07c80a526714a8e22e8179254557a604c8fa6abcf00cc12a822b0bc24f6aaf2c3f12281578e1f890c4abc302647fc518384aa460a983c12b260d577e48b890327b60a3497e55d789fa575a960d2c107de57541f29278abbb1a949ed89050da1576e4cb857b0d794ffe351873327fd57661f2911caba713fcae993baabaf04b429355d587ca42caae7c2590d4a573aae9c25909fe01ac35281cf2b4a574a9e3c3a5278d574e47e92e1051a4f6a947d46512e914fe2cc850102ae14fa11bc849251d082e11b820aab9f573cae055d1807217849be890503dd56fe13382552b7d573e93992fc91cf03e4930812b014a239aae6c57b0da1572e03584ff26424982ae4c901001a07baae1c1312b85571e41d8cc2ab8b1f9c45642c184b60b02ae1c48d262d569603595a4ab7f4dac939937ca58356fc96055c18bc2096436655bf88b20f7c02a83d90c5a5034ab7d18f2ade4cea88dc3ef07e20f9488d55bd828601c2960c3ef07e23fe404c90c4906751b429f8833258151b62a0946d0a89426682c936b213156ee20f854309ae1502adcc56d07b956deacf8125015e4d329dfc051277d56d621386e8ab671f3c3e8805507b956c69979297209556be2c0858d202156b60e793c4ab571f3c1ee536b839e4daaad4c443289d569e21d95a589fe24ea9bac4f90d4e4dd2ad1c04d2b19568627e84f91f25044e27f815f02250d5615882b306a9567e15b82b30249453e2c48593229d567641c8558a54311740bc8084827b04f40b592a123a50506055814100820b1c06e533f8a224cfaacdc44d07f611d2accc4bb0f31565e22e81750111565600e802904010b061608202ab271dfc3c6860ea647493499155918fa203c4179558f905650620eec44703b954be3dc860ea78b00e49e2495190c625429cfc2ff273d)))) (q (q (ReplayFast.packedGroup 6 0x5ac13193af276212247b48d991b2e3c2ca0495b120dd122621d87470dde12246db930504a2375ca048d4d1afe34ec27f80ee9baf51d46eb5409a4b250fc22f91d2a76340c44879070a75f4964a1f845f006616a4b1493af20de36646cb91d2a75f10ec019842b074a01b43528db7260a16bc0a78251258e50042f084871ec25154ad389549b6f3ddc8178f1909fe095c07745a9a06241c42f082570d4a4b1a162c0d9013a0b142d4843b2762014400f928324b250fc01993af0b0213e4a048db71b2e01b4b0c8487091a581c0808d38a81335346cc806b2c3212348e18d3a9b6f1d1c9f58db71ed241e42dd839724ea072c0ac81492b623c2a6dbc74708560e9403686a52c3224ec243848d12aa263c1dc86bf0a5604a406b8db71e454ebe06c809d058a4ec40289259287e117ca4745a9a762015492c943f08be10ec92f928308560e942d485812c52529c11781590d4a25dc7b48d991b2e26449f593232c8a3c2c6e0c1492c8d16a621d854708560e946e08dbf1eee41bc85a93eb09fe1a949c185ed12c625dc4aa944f08d251548d484ad0b0e121c867941d21a90b169d8805124b250fc22f85a91b9237149f593af0e8e437493a815905894ebe9d880552c16014492c943f08be497c86692831ef213f46e48dc527d610ac1d29071058a4e0c0ac897724ea11a42c690dc8b534964a1f81750b464ebc2d4872b0e861d1ca1e85a31b96375c42487e7073a22c22d4c1750b464ebca1f92590b52365ca1e45a982ea168c9d7943f24b24a0c92f93b12c5e0154a1e842b074a36cc6a5843909fa50249c18dcb12c625dcabd84690c2a16342d48dd6a8131a94036842b074a46a42ec895d12aa25642bd893b12f25022b17cdc11b7e50f69f592c0a7634a0c92c943f08be1bbc01993e7010a021c0ac817104c60b14a4796290e8e12247b48d991b2e41e4ad893eb0b760e5c785848b8292072a244c74709f2160421d842b074a01b43529619270650f449d848b0912267448b89550ab20ee43e285d50d824b8412682ad06ca1fe49d856298b0210ec21583a5294e11a435289771ed236646cb89572c5e56c49f593232342121c7859629203d523e92f9283006610ac1d28dc11b7e3ddc837932300d61a94ad38955234246a41dc902f219e173c10582c0858b497c9418dc91b8a43347bc907127d64c8cad886a51e3605240388251058a1d1c86e8db78b760e5c0e542c59b8a372401992c9258e435c2e785e1206203fc162820b291d036692c943f08be036400b803b010a05640b5809d1ba6373c7be8f1f27d64c8cad88db721a1036692c943f08be10ac1d2928324be02746e98dcf21a23df49f5932300d613f4b2190d90876160406c895512b625644b0896f127646944bc86a108d21cacb228f1f0292591c0ac855910721c7c30a957b2176048ca7d5647810a007c06a83090385591627e848d025e149a93ac5bb24e9036692c845f1b9e50fc6e9932324be4344a2a932f090e3c7c0a482c301b1590e92c845f1b9e50fc6e9932327d605d42d18399039158a60a482c501b1586621583a50d4a4e0c49d841b12ee255423486bf076956b686790b50c36434aa53c4f9045e25dc4ba93832c31504e99d956f044209129f7c25b294d4ebe3e887cd0aed4b762d18175258305340e251d3a6464fac6db519d86b2507a831c80f090e15126ddc2670d4e073c9704db78b5e053c37bc39903950c7e2ee82532b590c764b489d484e301b49d7424faa1a46820a5c10102960b1c06c424588b24b7211bc4ad283908be21d94128453222c13e412382960e6416181cb09ae036207bc2170479012e1b78278804b4b040128123218e3f34b21902d04e2012c86040c38d4a41b2025d1a112b623644ae8917120625542f084331b6e36ec01983a5046e41b403686a504ae073c9ed95f511f6093c8ce8229045e0d8440888172472251449688bd057a028c07b804b0262030a11bc07b09323c5c01d8153046e430c1228070846f13f4035906d2342257448b890312aa17842198033074a1a9412b93db2bea4b1c47d893b0462203c40a86f7218a432c11b90c884e3431c81691d3218609c47ba81450a0e46844ae891720da1a9412b81cf049e0c748314271a34225548bc926127dd091612891a112ba245c48189550bc210cc01983a520da1a940e793db2bea569447d824f233a08a411784470f520c7c15e8271048a24ba8e9d0c7205a46844ae891708ba59147ba8179028a474c00f962901155916863902d2342256c46c93ef006603e409580a5018a121c29f564382463f34b2190c32a1243049d19644ac87048c7e695092182590cb22d6031e2d590e24c8f752c3f050c4d553efa3663c5a47dc43307721b468da86d0824700cc09180991ff610cc9f78ff72c3e23eab20c6a32a81587e7fd95091fea4cbc4aa8fbb08660e9403686a50cbe4dd4aab8ff91ffa55847f555ebaac24122aced131222e558489a53cf862604124d6c43307724b1c4aa87332aae3cfcab08f2e82470264952843300664fbc04c92a5024623eeb018ef8824711742a3803300f656747fa932f12ba245c0548f5302f214340a18fbb024604843528255063a007c9e740a9a65e256c8d288d912aa45e42468433025e029427e95b1022a0314293852d01520d8c40a81670b2a23ec4d6559daa1210cc01993ef9f4e) (ReplayFast.packedGroup 6 0x7420e9c005007a00b4035802502ea020c21980d9049a04fc160912f209e44d427f81d2858316bc160413f88660e9409f42c1a60a09440a7905700d610cc1d286a30e66584c82884472b4a50044aa93d0849b0364012824d1b7236f4a0490c0849b00f4041843301b209348278275ac4e4242126c025007a00b4041843301b204448d085e112ba577c08bcda11b3e5022088cd871b0a5022002c02502ea0564041843301b20e9492f811702224fbc002813fa18640b48648447027d001627e81592b6201ac0ba820b029201c412884fd00d610cc1d290570d461cccb0990512046111caa0826727fe255400792e10a4600141db420b88663ce47828f3f03a7111c9e34173888e4ffa088c06b08660e94860912f226a13fc3518733088e584c4b9904f11e20444b018f36822f0564041802501b2045cad88173238607462198f171e0a589c787417382b2045cad881d102e6580c6a141d1856e074a0b9c1d104c600cc08b925902e205d40b98159249a580cad8806b1e2e3ce4b158f0f04161a9412a89ad0b9e0b020e8c11709fa0564ad8925908be01ac0ba81732676021c00f81d3049a074492693eb04ea052416180d484eb00cc21983a51e2e3cbc79c8f0508821784ae98f0e849b470c6a141d385623504080814901a9074622f8087008e007c99d925924be05ac0b8817502e6056421983a5249a4fac0e88f2f1e723c3c22086a5270624ec4b189c707a6185478b86a50066095432f9143041626b497985cf2c763d020e8c14925a5045e92c86ef24be01ac0ba817308660e948608dfd1bf637dc6fc912f249a4fac27f82f50066045c13190910d4a095432f959d009a11049c1893b127a4b844b18955122e074c0e883d1076e0ee412684af09621eac19041178066497c6fc92591bfa493417a8175225e117c0b8817302b2021c00f81171e6e052406b80d500e203fc24382b904a2413c9cb85e1045607d208bc45f010e011c92f933b222e37dc6fd9091014a110427f806b08660e943529383127625ac4b9896312aa22dc47883d1076e074c0e88117095e12c424783208107009406c8083002e12247cb827502b2021420f845f228e0e6c89993050b5e053c2a08343038d09d606c8025010612247cb801700d600ec79e80a5007a41540168e051c06431c1d295b122664c14a048251228e42543538267039e4bf44898901116e4634026914128264472041c0d91c0a380c012928324be3e5c89985ed231e447438d8275228e0e6c029808313323cf408081492c8e070c1b793229333110c21884fd00d60e949978955133224ea1cdd18f223a10c49f3913b23860e6a4ccc6a7212909d69418f9724be44cc38d84311c0a380c22f827524b24fac99192c10afe4ebc6e08f3c8e37463c88e84312b2e022489d845f2386451c1cdcf3d275e56c4997854d073517b601280d925063e5c92f913302b256c48e18f3c8b5325541db439ba62656a2162c7110e361a5a06cc3ef01b1093eb2289992095071692a840e81b30364012413f80d613fc351824e81b300cc21583a501b2071404e82c5002e00f401d848927ce0e6c21d85a90b0217b439886a308d225dc4ba8957265e04fa2f6cf7f206e3c846eb91a08b535824019839b087610ac1d292ab0e624ec42f685a9205d4ec621d803308560e9498285af029e094496385e11ec201acad2940112aa121ca2a52ab874a3dfc81b95a50b5325548d0439b874a40c486d8f792342178439886a312aa4b1ca328251260a4332162c09d038a03642d4843b250610ac1d296092556160427c94a70e8e1cc493990e920ee01b4b0c9383090e12344b1899d1e420b1408090bd07365072955d6090876151c92f928308560e94869906f1eee17b4398806d09fe25544ba896b12e64684a2a91a908d22594478902f090e433c2bf858721aa4aac8c790b5289e12b42a6941d0222040478c52ab8fce4a0c92f8f7702b205c40888f1902020524a0e84f501ae120c1ff84c082230294088812929fd16a6941809d038a0364019842b074a4ec4a1e8731087a4aac234857f291e16a47bc946512aa4cbcb018f1aa91f5824019845d02ea52d49f39597008e014c131827906fa0dbc2bb8579038e072425684f7029203d4269807504a24b1c96485cf291e231c4b189d500ce56a437f82272bf642e2a47c3a512ae4e0c9978f0aa5570e944bb897512ae51949978f791dd605d42d192aaa87b41dc7bf90db09fa05d4a5a85a327ce565c85e8053087209e49c1837d12c60e6c2bb53b1a4be43340ba85a327ce565c029827906de05340e341c581b202740e253afa65e375e4ca9644838b439421e842b074a41d403686a71bae43649d787370e76437c87381c50076122478f8f7d2b4e2554a2a932f090e520486841c58b7610ac1d2928324be3df486895a70b02517c4aa899d28aa4cbc2438f1f02020524a0e81c5095a05642ab53afa0ea01b421583a5275e00ec2448f1f1efa569c4aa897528aa4cbc234848721a2161ca4090e6a75f4a0c92f8f7d21a2569c4ba822e9baf439483a86a700da05d449194b50b464f9cacb90d12176005c029928304f23df41be84fd0aee25ac25689652b5136de26f81ca8913005c00c816b027255a2162c05508b2463c99d956f02b20884a7a855681b300cc22f80d9013a0b1400b803d00764f9c042808702b2)) (q (ReplayFast.packedGroup 6 0xac401e825f040157ae0a694d2abcb09b46cb5505856a0adc1d59504abb31aaca0a5263880a498aaeac16f024d36ae6d5826704d63462ae9c859115136ae69a82651b55047e0a1811eab3f23b482553d5813a574a929c3a9007e494a13ac2b3056e09d208fc2e105ca0acc15b811f27aa567a9acc40526b14e0615a82b12701574e04d8d5eab3b0514ace52a38a1a4a8aad3c7a92a7d568e1308078ab3b141cacf435582ae20d41308354aaf717d49a455698b9218d2aa4d1370b0a44faaa2d3fb057502be25d80aea6431bccabd46fd8dfa259a089c4ff2642044aa2fc42d28be25dc117524b8286534a82ac49d080a3d92242d055076d02be0578484897310842cc84b924954f66286817927b150b6026942c91d3057c93084ff11d14d7e9bd935f104d0f0620285f70781180e4d08602a8230f942ee861b04625044ad153e1809a110c9f04df3886a37caa97d1a92626568aa83c8151f2d53ae30d872d07d608c42ed93e3a82253aa9d3c14300ed4c3e1f5804d04624c3c9285335886a01b49f149d7860a08d2488c6a308861bfc4ea89d71222259499a93a6a9ff0f7ca7d54fd920a1b324d1c8f1134553a635394e926d553d60049250953f2a7c0f38aa6a283095c9ed45198a320ed21f6c3ed22820f8c88e43ed87c20fb489554e38bba45429dfc45d277d4aae01c82572555537e2e79324a9a30ebc21286e92a5e1b9a474c8e9133a156295ed2bd25f9355ead88d56a43f1ba437686ad0c1d07d699885dd03e935ce0b5921e9ae335c46b982f28dfb268437e54cf81ce060aa53c82d0a9d209e4139506a29f163c8a751e58b2244ba671c78723c933763248ce319ba193c61e549f868e036a5c9c05f1725121624a8484a91f14045e651f9894247e2a1ed32f12b6469446c848d2b620294b22815929c60312a09c3ff28255076203844f0b3e505a472c8e501f5504e2d19544a817109c2a153f9a7f2502aa04c15d29a10e6e15b839aa7df1f3c3e5869ca7bf0ac415a8200a7a3121c25852dd889a4b729d8c23127b54dbe2d58476a6a7114c47145ed880e17b2986c3fd2a914c2620392ff8b3e11e297cc40723254b761fd94cea5a7168498452ad81ce0412890c3ef07ca4482955c5e12bea49d6ab393daa43f04ec0e147ff8d46176439692c6826f0d7c3ff40ff826e03fa8a1c305293d23ee2f088faa267161c234511782de2f3284cc5e125c5415e224893a9be720546f94df78c564e4c22b92fb1bee1a7425d85fd0fd64a2c9099362a0ab256c46c80c8a0a705dc2ba5051a5f24cba811c80f1f193e5e351872f0d913e362d985409e7b1a8c39686c89e7717842ec81029e0f0ff49a940ff815603fa702c4071e0d37ee2f0961d234137de1ff93529be71cbcb184df18bc2375e39795f09b834c4c8134da18f961f3445848af88ae22cc45787e910964d8c1eb94fd07b1361e351872d2591354635187310d9d2f3625e84550ae926b64d687b90d3d26b634f869d0b8a18424ccc41d08ed20fe24f921e8f572054956471b8ece46222f6c7672989153e28381470a8112c62cd936e891f1614a6f44898fce16ec458439b8562036a190c5a127bd0b0e32d8bcc8583088431c42758a0e049a126ca0d107d082e3ad87e72c0104460a8854481b317749e240258fd613ca002c00507be0364088802503a6575208bc4fd25fd009608b8111004a00141ef80d907ca074c88f908b2b7e074482441d380aa11641ec813fa6760884ab741178222001406c95e52bb20154a094111804a001406a80d9022e0444aea95612bc5045e1f883e51f2a55847c6411181b20014012813f08664964a1f845f0dde074c1268017007602140ac8171022205341f883e52b3a13f408b85e104b24bfc10595611e75045eaf590528223117c012824d002e021c131802d03a60364002813f086616bc0a78111022e1784352930d2bbe203c4ae8545090e4eca126c02504970534039420b806610cc824908b1be237cc2f0822b05e64facaee8399102a072c2dd912083a700940e8c03d27dd04feaf295612bb103562449282815309440384083888e5692002c0d9004a020c21980050152035400b803d091202147b18f7508be46842f082591f3225742bd918481ab02a4041802501b24a0c7ba82c30152009494180d924be3e44002918f1f1a353c6a88f75010610cc22f943f24b202149f5805124ea3db47cd806d0d4a095497989c72aae4b747c940a9804a00148c78083086603640c583a500f601ac06a8017005a00f401d93e7010a10dc22f813f0582074427e820b015256c49d7932f0a9a25544b095a50d46513c88f40d580d60094002918f0106036492f80d503a6074427e824b08660e9481690c9216646849d28954849710cc1d290570d461cccb0990232092099c1258255088647549ff893d13aa203c40a89172596426441c85bb073a57120e8d04f226a589486040d5804a497c002918f010603640c5807b08be021400f804703a6093413a81d10202052403881c30676035213ac433074a00dc05495b1275e4cbc2a6854f12aa2584ad283d10d4a422a126c433209e09d486041d3a7de0092002c0830866009406c816b000a3dd4126803d03a50b0e7cc86a30e66584c9f78f62849b05ac21993ef03a73d8c8d080390bc22574aef8f6c800b056404180d9000a00f401d81d32b62) (q (ReplayFast.packedGroup 6 0x1fac3cc93630a16414a791c7250e3e088431b4ea5807646b237cc6f928b63c8a37ccea50df2417c85849a38b46143488b4557a096268c2ab4f818802524a752cfd90df242c401f8ea529e61004a4990d51eca437424390bf1f020294aba9379086a439a85fc6f9216241e60a191caa07300fcb39845b27693a96b4590ca93c34a2406248cf84ae4b5a37cc6f921aa41e486588cf07ca533485f48cfa0f2432c37c90d5119e3a9401b808d1fb2053c2d98073260a00f41289039299a42fc989872b2b22438c4f094112c8a43a2989d4cd217e16cca1c8e0508a2277487190e9090e17741ddd42d26260eeaac8c72b2cce1d8c874961521cd41e6b4488cf919e3f6437c90d50b5e41e42299663299a50e487190bf0e562784b2290e9282246e481c5079919e3f6437c90d5000a053ca6948cf81f21be486a809b219616acb31962b299a438c85f89e12372591481c930f21d11be6b4a90dd119e3f6437c90cb0b020fbc9d7969c919f5a5486e9699091a10c401b83a50262570c9d1809b01f2263c4c983e507e2432c46b90bf21c60314226800b29ae464cb4990e68df35a5486e969909f210c41d2969b265e25544ad91a50df256bc7c0959121c6464c83c937521d11be64b088cf0afe512c2398ea5086e11442268069009224ec87490bf07a20f4c37c854d00fd5a6e1f290bf2d2f16e4a5b5695ad365a5c86596950e4d5a5e23096972d355a767c080d52d115a6e7ec96950136524c865569987be4e8c7ec84f9265e255421883a52d3204bc7c080d51d4a41e4034844912761a94af590e6ad3313e41ef932f12aa25842468431006e41942c090cb080e0fec87190bf2b22013422083d11f021534ad85695ad2a432c04d8fd92d2f0244b0d8ea4ad2b5a5c2cf96952a855a5e2cf83df265e25544b095432c8a1d8c87490e3285a0fec85f569593c2101c8715693ac8243a2b48c7631c095a3e2f08116893f127c9bd568d809e4cd29dac3a9276a128a981c26126055a2e04d8fd8ac3757ac0025591ab2208c4b0d568981223a92ac8d5912c37593c81c559187e2050c03b825129a641e487381cf0866586a4f0d59104a2439c8d4895d12061764019872b13c246dc81c914120f1564639590e725921a9483c49e1846608c481c91b9236e439c83c82510d4a4b22410c7bd09561e4c8e4481d93762782331c6630ea519be10b9590872720743b98820871f19bc99342cd87260b341c75687911a597ab3ec22b0e7e30f2913c7a3244e337a685c38b1987482466f4cbf998232fc6858cc2a4df1d94937565b845659461198102849f10c4127439f8b760e7a660c83919815936434965aac8b1144b285507886a541aa68c3a929a13c1e3ae8f06ab5f10c4b224d51885e35429d7c431275d49ce3a59272845f10b411748e7805e239a2c7c58f2b5d54a61ac9528a68f0e9c9a341178862045aab9c59d2cf927ae12989eaa7030c54b2647af808a4e0215fc7af057d159e1b28566815f143c05754d5889e55ca122c05504894eb618294d4a52710c49494d67a7aa359a701d60b1c05276622389d8a4f700e493d52ef80da4bba077c03701dd4b8603692e08e07111c3815395884e4e524b3c6a7275a50b2301d42d0c36180c4b35685900610a2a33c5b728cd232e45d88caad07113499d9619297a11d2987c031261d4b9624392e4ad03210c38f567f899e15f2b3ec501287559ee080803b237d59e62d39542a683117c92c943f26450e7e1cf9340a74b0e9c9d2567787f6518aabdc5e92af559d61dc89950a5559ce35984a2a7731a8c9dc9184863f08b4218831eace3186c1339242a48f1144923554baa9611e2b37c71f24264ac2aa6c03f2a9959b621086e4acd71d942db8470acd31d74702518780ce461c9d8536788a65392021c04326cd599e228875d287159961fe929aacc7101cabc54f38802551aa5ec70d29794dde36e9376a87b130c1ea413d88a604f228cc5d90d4610cc1d289c912ae25a428c8f3ca46300dca1e5115906e0d4a888d111221a44543a790aca22344448558741216144463a4874522211bfea7992310e5a186c35184430dfd59867b890a902c63a52b11d6230409597e388837d10a547f63dc91fd0c2134366858cbf198b342c6864cc1998a32fc6858cc0998b2194436885f198959761bd827e9a1b21e46864d0b90fe21a46854cc190ca21746604d0b90ea342aac8c37b2b21596e42e886719754d9e2009366ab8710c4ae145c98756051428385ab015e10a4a2693950b920f62a72c40129c9596602c95688e2f1c5c1109568aae30f7cab8534f90524d3ab2bc4bb0a2559562e3860aaad714341d5956aaca7005c02c93270789532622794c8ac8752cc00b9384a90705e42bc449b8936590aa3dc261105651ea8bdd48322f559463ac8476ac9f050c9744dbb84a636eaa52c0e129ba5292b26c8a30d021fb2b25c87524c90afe17d80bf057d26e63e385c1137103a607380e90109592635685ccac8f131c26e83d6ac870ea4a0a563b810e0dec04245678ff20c8a241c5670abe10a2076c48301da02c2b17c5ad2a2958ae2d5962988a611dab13c41d010d586602a845907b1582e04893d52bd65864b058461000a34c2b0cd05f27a9582e6f395eb27a9581e0a69350abab143415982b72ba9409e4b09026ac030ffc315869cabf708b418f55f1856a) (ReplayFast.packedGroup 6 0x228c44c8c3497f702dc7038def0ec238046cf80b70ec2485c35b885b05c60b8415982b104ce09e45fc8bfb17ce301c37086df181a30143d287f70c86190440c8bff1816281c45184e909ba24b45fe8b71286630026f7c0b70f220b8c17088530eda1adcb058e071b72382c13c8d9f04ce37bc5f3825d1b0937be05b872b05c60b8413389eb04f22f9c60791ab0dc224846068863054d379e1fa89da9b5b0114b084d6fac1636e26acc64d16a133661d384452d1902de05b875f0eae5b3a05bc2d705c65b4405b824322f62a1cb2d8cd9011e02646ac8e15150e0b5c3c287ed05c60b841728d590ee235c470e8d311b1e0534b6991cb0bba379a6acc7592bd6359a66cd6d1016e0b5c171824322f62a1cb2d8a872da21cac04780991ade5b4435b877105ae1e143f68cd91b5a35dc32f814d239637ba66cca8719b21144b6a8d191a26197ca728d2099b3176c66c905f1ab15b56b698d5b0cbe55446b156d398c21e44170814d00e61c7400b817522ea21543868c6518ba219c2378c509adf02646b781030062369c0a691cb1bc610cc79d8fd8a2f70b5c171824322f61e143ca88c50c1545ee3ca87852be21b7c48f860e982f1144a7240b7ada21e543c282e305ae5b4c8bd8dcb048636e468e84510eb201a404680491b9e357c8e18d39005e02dca728608816f2a1c6be85db016d2a1e01e9610816f0ac41188c17150e05346cb8bad016e54c28bdd6d308be5b443958dcb1b72365c3ac806d1b9e1a949648daf22f653946af94f31f0236fc6e284351b660e9c6e786f90882162ca7984011b7e3d9440a84f9090e106a8bdc3f522f55b4eb68960b0d6e11843b856d18eaa1d74b67d6cf1b724f54a42d485000a417c6d756cf813a023c04c8d271ace001482f8ddead9b04bc29655d5874e1b3c4e395571276371427e95d51a9515c62b8837f01e221543c784c0ad97252400b83f925f61acc1e183c508fa4b3aa28c36701c247b2087c10f28a15b263918852aadb55b43ed56c79fa25a9c7e7536984aa4da2b2ac6d52ca95b163b785f90ed95b0e1d486e90c2109be3f8826ea817502ca8756c1808a0f0ab5fc36f07415af612383610645483e1e1860e9ddb0dcc42a4cd799ae483c77b4cd7825a04c47764c6b99ae31aab5dc0911d355ae6b5c906f04ae40bab5cc25904aa4092af9c2592be55ade0958f76ad6b27cc3ed5299a8864a642cb433d86760cf403b4c4ba06a3cec8144c458bb642aa5d4cc4b188a147c28d8ba89897312c62c851d176931166228baaad6730ac1238c0ead63109437556af80a602125e8d0a7218202440028e9a864b0d8c1924bcb8aa20daca8e4a4b949600aa5d7cbaf17a22f3a5d7cbcb175a19045d74bcb8c9e196c5e55501883a5402b56ca0f2a255aae141911697af21cc4308bd6ad530014b1ed63d2d52024c04b8ff8ad533b1c04f8e62ad4f16142c08fccac7b3f4c74f8095218928365069512978b2f145e0865b17554da6399826718f54816047809d1d85459e047809d1c8d3116622852318b12f6613b936904f12f264338bd8978f2f145e3885d179126ee02c84572c7918864dd8620a22f083c8a14d058aa652b266ed20513ad31ae88d90ef07d243e2324cc6b19ba1924326866518cd340e406879898d733743248d050ca231aa680c0cd020933562e791171a0531a642e8c5a98bb317466a426f8df609ba62ecc5d0c86197432c8c6898bb3174326865118c1317662e86651a012f465e886451765445e32d8653151d340e54a8b5f0cae2d4267fccff22ce340c88b8d00ad4b148c28f8b1ca917275c3ce92050fa94b56029948a8e9708648578731214908663a5873321f9085610c821492871fe44a08a0f0ace099c1b4491b86b64b52137c361050e091c13783231286246a947c42f251d5a8e22694e4aa63073ca9893daa74310d49d0517ba2f6074ab50d3a5138d5a7e3888278ad3b1acc21445a587be524a254c5a5095149f640a927cad37177411893c4804b12f44f78bcd02ee0092b4cc48d20c9540e1fd9492a2f70154226917b26754b7e2299438a2131a9c884516f8b725912258c59b0a0205d4a6a95972a0645bca1784b08d77094496f86baad2b16acb224c93a4265062646c43124610f6e6468c9310de326a012c3db26c64fac0125693927a4f9449d857b12aa1b2428d83b4ad170c5cb44c6910485085610a802aa5ab0a148b892d5071559c63cf86530fad59464018850ac2b1d94a8555af874a10c49ba53098eba4c22a51c7c10411467e22f919ea46304bc91841858b32140425e89ef179a528c02b8184ab231e8c66f938ba71627caa5bd4b72ca240baa5bc2310456433aa09c5e10bb644029d8c5b7296d4c4e13686fea607100c4ed45cb8b963f8a8e8c77f23a11e363c9878d0a254a7601893b09f5b0ec47d685cb202523ee01c88faa513073c97051ad8efe1e34308518381ce15a40c151178c963182874c453253a45d2873c3ab21cd33fe8748cff18be19046334cff8cb6193c67f46638cc61f5a874c6610c8e194c62e45cb8b963ebc2ee8fe4a1cf113421445cb8bb2176c7d1421f8cfa48b20ecc21f0b960762871c65d21bb079c08150d58b4a550a865c153260542fe17382d9047542c604786f8a0a71a9c39c96709fb345044829182815b12f422a81010b4602b41ff938f28264bc427984a70c52))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c6d792c707be0f946d98ea52af20e0c69c4323816e003c06e8899118a35f46e78dd508a61cac3ca82e324a6472c02a81290c7615746e5876708061be47b28473090e15fc29c8dbf086a20546f992550a5d0ade22987950f220b8c17087970b9e123c6e782b713b611cc6d785e11afa00f413c86b500e6022487485610a6a047428942b7856e173c3488403150e0c8a247c78505c60b5c3b187652372485c6e582430fda123c6be48999baa1a9c6cb481787f65862408cdd51b661ebc1f593e28abb4b24a758daf1b660fd4b0c448f8b9e31742ee84011b5d0f6e00b8279010d0d3e2808182856f173c17182d71b96176c2ec8d7d1b5e090c6d640dd801e02dc395834f01ba375415b8dcf0d46123c2e78dcf150e35f41ed85e1260636ba247c0dd0e560adc6e780b71baa1a8c007848f0ece23141ed448f81ba34740468d5f0e560adc6e780b71baa1a8c37c848f138e37cc3668dbf086647346d7448f856e02dc3b480dd0df234740468d5f1b2e159c007872b1b9e3754351834f235625c49b581dd1afa371454386830e4d0f6e6e787950f0a0b8c1728dcb259236bc929805b0c16379a15bc0dd1a3a02dc6ea844b05c60b8413f800f0e561e1416b87630eca485c6e587ed0ace365c24782b7073746e46be42b79baa53a49b587af12260fd44808daf0227177494e40dd8226037431e834f05c60b8405b827f001e1e443c282d7056e023c69887650466214c3f68d370ace303c2478c0b08de219c60142b7822603741a7800f056e00f412d93de856f02dc04786b70c7a1e143ca860b1a6a345c35194eb279634946f38d2082270d3c05b800f242e19dc3368763011e34d46988a8713b6044c68b40dd801e03743b383da81bb0d3c05b800f0e5603741ef82b70ec60f6a15bc7690d06100c0478d351a6234843519613150e345a06ec00f016e0e6c0478d2f0ec634c469a8d1901ba23140a68d17239656fc69040dd8f221e1417082d705ca0acc15882b70742041401d815301ba128488a439b87360f6e0478d2e8737023c00782e10f2202dc429834f05c609fc16b8d3507360e842b38d3707b620ec3938d2c87b7303c02f8b8c873734dc05b8d35001e1d8c170879110a60d3c171827f0f2a204422683d507b2005c2b386b507b6439c2ae943d1a5a0e6c41d85b91a1e2e3407c8d1287b70f6c40b8065171a2e244378b8a902f303c5fe886f1805204669b80b71a6a003c170879110a60b8c13f82e500b634942b3809924a6344c690872707ca34b441d8c9a8f5f375430d8db28acf36ac6ea95e51a39123e247856718ea326436f86411929159e321864d18fa1b7c650448f992e31e465286df0cb2327a1a7c8c505c60b5c11d41139a4256fc68c400f822636e41a7800f05c60b5c121800f0ace044c17182d70d0a123c11d456785c60b5cb44448fa372276c0028dde870b1b8442e8b02870735f46d790991b7d003e0078113813a044a007c113001e08cc1158e011b0a1ebc6ef834f2be200121a7c08f1a4d0c8e6be85e11b5d044e39580b71b72582c35b876d1b724f54a3a839d1b7e05346ea8db92c1610bc9ea843d05660ac41a9834f101e35444e391ab1baa1a8c17182e10645003e05b872b05c60b8415982b11bde003c6ea8db9087a4f54b05842f0d4651d41ce8dbf02260d4c1a7880f1aa2271c8d5832384b609e46cb8d7d00da4b5caea8d1d267636ca089c14d27a9003e04e8def10b602dc39582b30562381c5fd8e030ed61a8c31e85670702003c089818b029a51d41a98df9110e226421a86cf138e0c8c17b83831856309c661942a87070bdc1ac838d129e252c4fa8a0f19be2a445498c712a82544a191c2b3056229bc5388c111836307caa08303285648d4a894113801e159c05b8bfb0ed618f47038def0e56359c1c287e702260c8c0ab8df8864704a470186a3086a1b3c4e691a5091e37fc2d081ad18b20d345f741138702216c15982b106a620b444e88871bf2044c0d2858517662e845d18bb7141a337a089cc1518ae2eac0989226801f159c05b8bfb0ed6380c6f7889f0c7a381c15987e7001e359c2dd8c2306b2250a007c38105660ac440783530252381c351885b07060e144a185ad0b4237e46ff84351022205c27c8447064625140078a7714ea044c0a18d4e8647111c27c82b1125a27d43ee8a911526306c15d8dbb1b3d003e22382e305c248e4191815f04ce09e4535800e92870b8c17082b30562308c60a8c570fee50dc4f889410646099c13c8c02913f159c1c082b30562203c1a9814d035a359a2b3c0b717f61dac7018def0fce18f444f80b71c0e216c395879105c20acc1588ba51826308453d8c3319be27c44f989fb136226a4ad384350ace30dc4498859185e151c04c85948acf283c4a089430ace544c153937512412e9642d82b1073a22544538d67174a2fa460a834103462e825d2c2b3174a2fcc62b834103462eca5d2c7a905fa337c91389f113e6283c4d88ba517d630ac61183410fe22e8c28f881a974b569c0988bb506822fdc5d28bee976b2eac5db8ba58b0a0d94a8e489f90b60acc1588c01174a0e7444a889f1ace31cc6148c1d17ea31bc3fc836506820bf466f8bb5244e27c40959524974b300442d82b305622fb46098c21186a30cc416834d110e0bf466f8df9174a30dc91389f1025e1fe41b295249803) (ReplayFast.packedGroup 6 0x4aba53bca6b07be0fbc7a994931eae29ac1f78f5307ca3d4421983a51e9a08ac1ef9193299a3d747aa86a326fa574422384f90af6003449e4a6b94d63d3c7a685e1086600e453b4a6b9e9a29ac543c09d1ea529ae5438f511e9a08ac01f840314d60f0c2e784872aaa247c8e58f5d02521ccc221808f1c76114ca2584750afe14e43b386850d023d547af8341185a30fcaae828f10d227549654a8787f2276c7a68a8714f63d747a696832c323d4cac0866d2cf92a1e1fc8f4d281a29ee0478e3a94ef46844ae95df1e9529d68dc8f4894e317b47af4a6f88625a62535c403078928564128798941b01a482b4a0b85520d748c0878a892303042484943860e1e74a8b41918322509a497c37701ce15a40db932924b2061a471c7f72472412ca9f489f862a1fb244cc373256120463d0847b13891ebe1bd95f88f171ea415d449388f602fc2494779857e47cca11436b8aa60dac682951d0d33262c50a46558f6e0c3c16546498f3e1f6a305c9b3125d12463d382bd126223044c08a0b09221de440d4603aca24844374455d82ae534a29dc3e5299514d603686a7088625ca252c59f2a85123e39a860287b71a8c225897284eb0f6c0b0815f1a5609d468843db9a5a38340ae82751aa50ad600782b48783137426b88b28737186ca7442b58802465a101c83b11d103762299534816f09448db405b80b623146be405b80b636e49ea960b0d6e521202dc2031b960b8c0ed82d7047602dc0078795056a016c1cd85f701ba0f0434f84d92a164a6c31d439b801e36bc986879105c250748be88591baa3714007879505c60b5c3c58db30c764aec1f286990fce1b8c37c883b19d6339443c88771962334c2dc83a080b7003c1018dcb00b61144471434f99823434664405b856a080c6e581db001e465c17182d70476003c3ca878505ca0d3c31d805b0d32494c308434f801e4c3215ac203080e372a101c1db016e1e543c2863d0462080c305860f0dc61adcb058db9080218f43c287950c161adcb058db905c60b5c11d800f056a1134238834f0f0a1e5430586b72c1636e417182d70476003c3c882e105ca12942db859f0b7234e437c88551abe0e8408280f919822e1a1a7c78505ae59ac3f642b58c7a003c3ca878505c60b5c31b8db30c920fac3f68c3b28ce1eba101c63d05c6076c16b823b001e1e1410185dd0bb636bcb058db908021954a6287ec8407080c6e78261016d080e118800f05c6076c16b823b18be00c43a18db91b2e4504481895d235255446d740b783b61e543c282e305ae02dc6e5823d0406373c30585db04620d3c5f842038d6e582c6dc8d9703b602dc6e5800f0f2a1e141188077123e487c3078daf264a080c23b853b1b7d080e0e782d703b60b8c11e800f0f2a1e1417082b3076217741f884310c1e30949e286e7048e1aac13c8c04816f02dc35b960b1b2e36e403681cf2a9a432c1aa8daf1a7236fc218848d0406492c6a54203801e029498e930d1b65037620185f70d3102de48f80b71b72373c0ed87950f0a18446d78d97001e178412b8c8927aa11940a691a2816f373c0ed800f0f2a1e1448f861126a6365c12b8daf0bc20b8c0ed82d704760b8413b8c770ace3c1c6d983e5080e31fa007c0dd016e372c0078251056a080c6be42b581ba0ad46e7800f069f095c6cb42b5816e03746e586b70ec635ba06ec0b7001e0ad435b960b01ba094c6d387631b3d037615a86b72c16037405b81030ec6361215ac0dd001e0ad412c82551af50ad605b800f04a21e443c282e105ae0acc1588e031c2a1d9c03b8157029a20dc1d0835081bb46e406e800f04a2080e15a82b104061a141a74203801e094415a82b1007a080206ec00f04a20b8c16b8202816f18f406e80b70736003c12882e305ae080c6bd439b8736003c12882e305ae09541018d7c8737003c12882e305ae363c101c243040502de06e839b016e46e46bd40b781ba02dc31e82d70f0a1d943f682e10f221d64429800f05c609e415982432372364c6ca965b04ce5acc605883b10ce36242cf8c02816f1adcb0580b681bb003c1ed86b72c1603746dc82531b3d03761ed95eb0c7a0b5c1ed876505c21e443ac8853001e09441718279242e076c11e82b305620e841a886dd01ba53842b340dd856203740f181e917f10f6e00783db1b9e094c6d443db801e095c12c8d9684071e543c282b50562080410180450c110e0e4338c50869f00f4104432387ca375a08ec64521b9037616b87850fda30146478ca11946327c434864f1c3102de8dc8d84801f0b8400780b701ba114c17183db2aea047215bc5db1fb1047600780dd08a602dc3ca879105c60b8417282790d6a45d404490e9002e01cc08e8323056e497c1a742b781ba003c22982e1016e0b8c13c808922ea005c039811d025213dc0ac956f056e1e443cb851302ea123c6ad8d751ad635941c18d46891f026415b4383886a0e9c22193cc8647037400782e1016e0b8c13c9175002e01cc229808905ae01d41a087910f2a1ad4874811d025213dc0ac956f056e1cac3c282e51c3635546d48df504ce1a9c22193bd12c62754a1687011c2a1d9c70e81dd1c2205d428085611ae220dca25964d070e1a3464842b7801e037405b872b05c60adc19187632372372cab78d7d04622042191c0b7001e037444c82b70e56373c4628d7d0062)) (q (ReplayFast.packedGroup 6 0x334c6588881295233a46588cd305362e54440830313fa47ec67e8bbf034a0644166838d17be0d5c1ad835901ce326c65682b301ee0a7c14c8c4319060dd410b8317115a35e41794cfd93fa47ec674888119fa06b41664cfd99d20c0c4fe91fb110206b41c68359195a0cdc14c8c8285371e8c4408303295206ac4f989fd125647ec15d82bd059a0e340ed80bb06b22efc656822b066e310c641823f05364584672868519b533eea44953b1996336c0fe86ca997b10f49474c8981665442400c0e30ef119264008cac86eb33ec65e41c38ee218f43ed40f799620a64641829f18860a3c64d82a519ca03dc0e1885b1912334c324830b19560c5c5ca831919d21e8c43a8ceb0dc233f449589f30fb618f41ba4cfd857a02ec1a68bbe8c9332c41528ce5053e310c1478c9b0532320c07b81c3042e19244f9892b19fa08f40ed81f903ee336c65587ad057533f6347868519d2336c43a879f19d60d2465582bb03b608ea324ccb1054a339414f8c43051e326c14c8c8301ee33f4347868519d218f43248cda99fb32c414f8c43051e326c389c21704850dd62dc877081ef0bd407b41c38386253c4fa892d19620a3c64d829f18860a6464182a519ca0dd41858319195652a467443758e26085c11e81f706ea32aa389c63d0d1e1a146748cdb0f3e1f5a1bac37519d246c43478ceb047a076c3c5437599be549c31e81db0479070e658828f19360a7c621829919060a94672818b03860c5c07b8cfb06ea32b207bc2f7060632ac67481f70d1e03da1bac29f18860c5c1478c9b042e0a6464182a519ca0dd4198833704f209dc6558bbf0e260bdc0c880e917be338c0b58326838732c41478c9b053e310c10b829919060a94672818b172a0c0467d8cad06ea0ce413c827719d61c34b0c8331066e35cc6558bbf03860c9c05d817502e21e3c44c84c11262333445f953299f70d641c64cf5851e0d6c1c84cf386b60e2a664cce90cb632ac0f3915c971b0c4c5c683a099870c0c1c892092ce132f619c8cac903b1bcca9e881d0ea53296141952c99471ecc9c04ca18a02150264fd36307b932663e482d5131612da64bd68528490596084816491330beca9540c1818202f4511455f8abe226264ac7c7042651424f3c7a313cd324607094dc991f1f3c11082f2991321ec440829f19d633a48d88c4299031c7c110872498ff1aac3aa871e98fb440ca09903e98f342ac132908298ef49d44f549a5ad5a26925d5c039175531d67d495bf200d31ce132826b210d31c61f1831e98df146cad64c3f883e11ca61ecc11233d30de10b87ae986b33cc67a8875196d30ce2da9514985b1d8c23c42238c7247a411191748def4c8c9f586f6985720ec22386fd8c361bf4a164833a8da20cc24a882698531f443e783d4984f20d44168768804b16bc2808024984733ec67e88751979308641587610dd9171e16e82d9030d14de06082bc8a67227436e87b90ffa14dc41b85332caa171cb608608983f0c346804c1d862e0c642794c1b85b20b740d9811b0305305641a940a9827527c06b4c118a06107cabd4bf5803a55d45fa4c0f884a09845f686e8981b1d948c44c0b8d4a095c3664bf59caa0ea472c8bf5180a394c73291a112ba10cc60580392bbe395a605c3a91cb230147298d151a26173c2f08e65180f2fb413096b0980b096c5f94c0397da0974b584c0187c62e925fec3e515e52fee1308bf297f3138c5794bf7884a108c4068b05250a21743db8b0097eb0ea472c83ab07ca396a5f9c01d00e92fb6412883125092fae3ac86e897d313e440a935a976f0b9c16c8242976b10c437486e7101e173cb3a4bab8bba4f6a5d2c6a504aa4b1247cc2130df627b20b2c3632472059447c894697470d6ca0f41858b320614a26938e974312341d28527131e264c49d89590d424c7c9494a0d89f228325c6c85b24c92e2e1d2842d2d252e26216858109f24f92549c435102a071493e4a91809a4cd2543c4872a9d2246448885294f71fdc1924a77862229d610b823a849f09447e182531f5e00f412795bd0945093e128891f1fca023c732800508a601d403b945b002e055c77f8085200a0564ad89571049d29c62278509085128563b185f5142a1ba247ed63b04f1037e20080de89473d2c2518f4d04aa094c53a8f5a8947128c53846318ebe4622251cf4d14f618c47a784a31eb20fc447e4a6bac76060a47eca6b1ea6114c3188f4f09463d647a68f4b23723d2411680390bba4f6c18f88fd1eaa46ac4f58f5d0eb24dba538cf5b1e9618c47a784a31eb2197c7a6463194d63d4c2008a771ea200fc5358f5309463d647a689db1eca173c24386310e560fac0268a711c76114c039847300ea04a42bf85390dbe3d547ad955d12c649447ae875f1ebe1af4a498f568c63128c7ac8f4d0466276c53b8f5114d63d4c2518f591e9a0fac31887450e723d6c8be8f5c94ef29ac7a98f4d07ea276cb418a7a8c63320495c8c3c80b3016431883d89223186c13389108947128c4628f4894e3023c7a64a6b813a3d32251ca6b09463d6c7a6808f1c76114cab24a6b950e3d32251cf4d14d608ac53b8f4f150e128c7ab83df13b6173c7b284871e9a53cc7aa8a710d7b13e421a86bd102a160c9f489cc89470f7c4ed803f075235246a3844f29e6128c2cf93b525fe28047aa87fd10061a143408f5f102a) (q (ReplayFast.packedGroup 6 0x1b846d486450c9e19445a88b0d23ea137410384090c8a2c7c3288b0d16a6108c1d4875908de35ec59c853d045a146c81f4da98c7a2a24321864114fe2a5426e91f514e62a0454b84230752007401384e309d214f45428c13143a146c05f8f289b4f363c0078029003a5ac41028da71b522a243208a950f962fb26d4c63d075219143278b5123ea479c56b831503c22bec14a90289b4f2a9c3228a689b2f02fc7814d95952a21cc5424d938c9e19445894d89881236226c7c6df17e536265898b1510ba2c626c2c23f04860b7c2f84d7d85422ada6bdc3a9075642bc30d90a29af334ac54b4d73810e353a6b8c3af075200a400e94451adf1ecc3074d65881229fa6afc641162535561d583af0c660ea46ed8de51bda186c39a8b569aa7193c5474d4fa21e420c1368eae9a970ebc1d483ad2b2a183c9a54d49884a479c3f687b30dc9351e16b87850fd934966928b5a9a730ea41d58c6a9a5729f443a8a949a4b2d6443a8afc9a3b0f348774d1795e62c4c43a8b149a2b33ec5b08b5f10ea2bfa688cd1116822d144388b3e9a2334445b0887d16c9344643b887316bd34366808b6310d22d7a680cd0110da21fc5b34d059a0a21b443c8b689a0b2d8c4318b609a032c144328b0099fb019451c4cfb99f62c0c4388b0099f721fc43c8b6499cb53443fd85f097d710945f68bea99c30c44b5f48f3884623ca2bcc423083a59fc2bc4cdb8c8e192c54a4c898cc22a2a10dc21b0c752fee5fd8c889997023c04c8e68991330146658c890c7a1be46728ce113ce0ebc1d4801d00ea01cc1a08cdb0bc22bec30887b90f7e1ef43d98b03159e2bd45808cdf13e626c417e8337244e2b8424695a699cb279c664901a99c3231437c8ccb075633846728cfb07ca413267dc3ab0bc200e4219822b07ca423c95582911fb133961f2912c99c3332c4f38ce119ca026480d4ce5807210cc2f091a112ba577c04c8fc699c3279c66dc0991f6532261d4860d13ce1be411f8cdb046632245444cdb8132405a644cf3b191133365a78a890cc22d42665c9e707523fa4664c0990df132c63e782eb05de1f3413b8728994b007403a834100e532262ee90669903107493f4c378d462f7e79d92c693cf0074125494d88ba142cb4e491b84ae5772479c02702420cdc09348e3a38e4cea44dc0f9018922663b285bd2c512216027958c903310c427c8583298d1e8e21d91328ee710c4a6346498862514a305c4510ba732048f8871e8a6f10c4a2e92928a67226c44f4521a15e11f66398eb288db114c22c8408872722148f382d904f90e3617386372425071621a8f6513b6121c2e781c50a590e2e1fc92fa86eb0c5c61b434b85fa59c219ac0bf11310cce188923a857b0c0cb38920919e50ace12d957c85432b2c43a8ac88537143422e948284831e843ed421581c20d748f641a58f3a21cc3ec419f8f52078415d93fb19490646451923c826b0aec305916281ef21e4150838a81a74d142ac40cf81c6508a065c0cf01960d3467540cb8196034c65580cf19d232c407b8337195903de43a8cdf13fa47ec4f989b113e22504b258303244e1e8c12883590fee476c4f2838d2b221a940cc828f257a238a065cce901a632ac06780cb19620d346758875026a33243308cdb19ca546407b413599620d34675887523fe0cdc656834d19d632c409a8ccb06b2136ca0f81a7172904d63d18cb106060aec15e803510ea1fdc1ac82a90f8648bc5ca84cf295233344f889f313fa25044d8881123f6476cad388190ba60e2c29087451fb1034e1a380cf819633a465880cf19d6034c65588750f3a0c0c3ec88750f3a2efc4f989b103222e5426d8ccb0a4654fc09a419190ea0c0c4fe91fb033e0e341ac8135866232b2069cce901962efc06780d319d503de181864f19c252f464d828919e5034e65888750606034c66585230921034e43a879d29520c0c4f9892b057a02ec26d8b94819f2efc0658ce91962033c67280d301ee332a069c13510fe0c0c3d087d713e624ac29b80d2826b194c09a87b919b504d631e86610ca6191c6218cdb19c207e4371929081ef0c0c26d8b95033e03dc069c3491955033e5df80cb19d232c418183491956034c66584db019e03de26d84c3172a333407189e681a733a465880cb069232ac3d18bbf060614dc495894d13e60ce465683590fb61b8444e8303163218f40d08389051e1da43b88c9b08da1c342998ce10c82336a067c19f1729032e0678c8301ee32ac1a480cf190633a407b8cab019627cc4d88cb119a62204675879d06620d1c6568bbf0a3e54fa067cce901ee32ac06589fd23f627cc4d888f313e225046588cd311020c0c0678ceb0f3a034c5df8333195a0d643fb91db0716095440c40d3834a147c1668393052a1b1c62181351912336a067c34b177e069414c82cc819732c4669888106062c64a448ccb019e2e540d587d90fba1e7c31e8cdb0322310ca88830b03f6032c06982150481064618187d90f3e336c3ce8ceb0fba18f43bb87730f820ac43e195370c9e339467087cf297a171464d937706b60a249cf81fd0722038c641894b199a250423e91710c921e62067ccb10606334c44080cf188633ec641953b19b60c0c3ec87dd2a6e1dcc3ce864f19ca33ac6708335297a32b448d8c9a819f32c418188812912332c067951119b61e7c3ec40f799d2) (ReplayFast.packedGroup 6 0x505a0b2c31b02ca0dbc13083708be3109420e87550e4619cc3724371884a1ba434296b086df00741a295a285eb109434786890dcd05961d48029003a059417a800f0dc21b745348a89040a0cfc53981e91b062fb217ac5f115320bd40b2831b17f60ea4011841d151e219454a87cb14120dbc1b893d314da022c37a852094131adc1d483a117da381432ed60b1bbd17c60b283a9003a1f345f683431b5e366c9ef8d8104a629a217ac16505be0b5c5f641658636033c5fd83af07562a5c23e87550be22a5442e887315322a141b9885310ae521c3f788070a8e158c5298a7915060aac072816505b60bd418983090c7628745398a8b286e27c464a827914d9059691d818b037e059451e45f1863611f454b80cf0d6e109433a868115161bac54485c10f4a178c4d98a0906820cac51e8a790fee207c28f8523150a1364540447d884a0cce13086e886372fec199831b08fa35241c08315062217c432e8a969a932fec68a8db9151e29f443c8a968be32a3c1888afe8637033c1d48de31bca2fb42f8831b2d6235249108d709a932fec06783a921560ccc6a496b105b6378c1d68d790616353c580885d160a0d444038d849a9f21d414c8aac9a932c0c14c8aae991321d443d8b408ca328dc43a8a26863717c436f831b04ba08fa18dc33305ea194406786b717f62a2c6bc8a7d152e2a248fa831b10f617043d28a73143a2a142f184d9136a2a04460922e8be30ccc06783a921562fec18a831106262a5450e847d152e21cc5428061013a29fc23790f88667033c1d48de31bca2fb4199447d819e0ea41b6cde31bca2fb2199c333019e0ea46f18de5181d0cce23e83330eb217c438883a9019e42ac87c836d0046589a63ccc6b16151c4e6358af28be311f419986510e2654021b6c0971d5d0cce06783a9003a1dbc88783330496033c1d490ab1bc637945fd842508460eb47f1838718f20e84173836d047a20342f88c0298f32fec1d48b051606218441d8af90b3e441a199c0cf0752443c8558bfb0e6a279c7f18333070e2adc13390828e6b0df49ae447d8ca2033c1d48bfb0046107454b8c8908fa35e453e87ed0fca1dfcb438a6d18f235ca23ecc890ca2033c1d48de31bca2fec23e8c790e222a6442e8735152931e61d48de31bca00a40118a6d044a45b463c8eae88fb033c1d490ab0ca211f46448bfb0ede443c6a48a9910a605ec3bf85a70fda36526a4cbfb0752218441d8a850b46441a23eca8b0752008c20e836f06e60dc45368a992a02022c37d847c9913194406783a921562fec011841d1fc60e1c53e83a124765afc1b8950114da022c6a7465d90e22a52328c3af075648b431b822114da033c1d48023083a31e40438eae819f194406786e117e50f9e385863285070ebc1d58b5d245a2a6212fc3af07562bf49168a7c819f033c328825f0c7a2fec1d783a9075632246a486330e161d641418d890cba19945a842838ca20eac31e83af04be033c6448d490c661d6438683a90dbe354c5648aad0506428c85283e71a962c4a6a9c3ab0c7a0ebc12f8651019e32246a486330eb21c2c5fd83a90cca36226a5c3a9075610226a4c63d17f60ea41d58b5916b619944398b0f1676351e23784089913033c328825f0c7a2fec6448b591a4a2d6c545885d10e60c445ae8b3b247606fca694c89875e0eac644863299cb0ebc1d58b4d245a2a22644c3af075648b43858a95152e217454c40cf8ca2003c1d587cb019e47dc60347e5952e218c54c40cf8f9619440078bed04be2d6c3e58651001e18f40678afd0e6b328c60340cfa3ea2b643d48bfb0752007401382f710f62cec27384d91466036c590922f017e24c478988bf070e033c2668b2e8ca3097c31e8bfb084a0ebc1d4841d0756352c328874f0e6a36bc8578c891a920b6c18a87e50c6e4a1438f8afd0ff621e45ad4c8987522fec328874f1b5e18f46a58c8917da345266dcb590ca62d32644c63d07522fec328874f0e6a42bc1c6825f075e0eac5f582db062218dc6448b58871b10941d7841d07560e325f5c01d04960e82328cbfb0c7a352c12f83af07562d5c9168637151e0b8c16d82e71a9233546728aff07422fb468881c100be28d212fc25f0ca2351c6d98bfb0c7a097c6a586511a8e336c30a8425075210746a9874f0e9a191c6d78d7b214a2c045a887230622085c5f581f90479354e5fd863d04be352c3288d4719b618545a78b5f15fe0c446a98bed05c6090a6a9cbfb084a0ea420e86e916c207e442e9593047a2d8c17382172d91352e212841d28d2355266dccdb1aa62d7a6a3c63d1a9236e418a8aff0c9629f2328c25f0c7a2fec6df87cb23ea351c6a48db90fca352c6e286510c9621e454486e3152d19466e28b4f151e1b8c3288b61162221ec2718b3e9b8b18fc3228a8e9b7f097c6728db38c8218fc5af4ce587022fec6d98ce49b730c646a44ce58c7a0ea41d68b5f1a2a2d443a78d010dc636bc6d88ce49b670e0431e86b717f60ea41d687d310fe22044348d15169e2cfc5b186e30f9a1feca6885f105c2582c6ef859f10a936b63fd92849b1f2c043208afa84bf2fcc12f8d8e9b572b443c5c2f70f1536a65a986431629357e212841d06660c44b5f87289ab3357c6ac8b0c9abf190c6af4d8f8c7a08fc6c74da787520eac7ed861b1fcd363e6c7863d075200a400e83ab1b4e)))) (q (q (ReplayFast.packedGroup 6 0x9f65b28b6710c22d020b2c3a90756266a067c30904fa05941138bfb0752301c6398291070a1f340678aff1a2a0a3439e8bed0dc62adc1628dea819f059413e829116020c143e18bfb180e0e1463980cf0d6e1b8436f875516062bec6a488730f3a295c57c8331153e597ca908afd100e158c10885c115c22bdc2f182ab15610cc61d48023083a17c455b429198e6301c12e827d02ca033c35b8bfb07561f2c148800f0dc21b7c3b1868d0cea2c0c57d8af315fa170464487a50bc62b3c4d78331068e2fdc4db894115c2290ca6d8a7b079a295c2b88af699130ea41d581e7133740ec1f4903c8523301c12e8165052209f46398c0704ba0c240b28bfb084a0ea41d586e5059e266c115903a98e7301c12e81652cb60c22603c30904fa059414b8aa095630d8c4d980e512712a7e1d783ab0e1a45a21b8c4e700ca289a184c3a906120dc254ec05f144d11f654f81e103c62b5a184c3a91b6236bc5f6847d0611266e5818bfb0756345457f91f710ee2bf43e7caf9079a133457b447d8752033c4cd90aa86670fa485243098752033c85585f9205217d413e816517f60b3c199847d0dbe2a8c0f08ad10612432c16543338752033c85584250d060cca36ec01d037e01ca167caf30f9e1a1c68a427d819e2fec1d4838104fa0b3c85586dd13361f3c3f28d1510f21a1c58a499b875210741ef899b29ae42924cdc3a907561fae1f490a28fcb1f3c68a868716211f3e34186811a2d1b7616783a906e336c46d78c0686df33f458a436d86da2da44378b4486db21ec4318b4a86930de4905431b90f622045b242f599122d944408b44859f0a7c0b2427d819e0ea41b6816504fa0ac41c08227075210741a48bed0f9e0bac17787cd1b6231fc14a8279153909f60b2822704fa0a461d4829117da36c41158d82852336bc1158d8084fb00a400e85f9040d059635b8bfb0752107418d827d05220b3c0b287cb05ea136426e94170cba2fb217ac36f0f960dc417a8a810d1e1a4c33e8b23160e2c8444183cd163a133458d436f8f960ac45f642f58fd60dbc17a821704ba08ea1b8c3a9075637645f6436f8f9600740138a7306e22a142738a1d01b602fc1b74371910621bc547942f15310dbe1d48d3d17d90596167829104fa0c6c06786b717f610941d783ab06e20594a17916b06fa1b9c34a94190692151c1b78303110221fc59f88890ac6298c59880e5130a135c591436f8a8e2d445af8b5915ba220c2e087ad1682178c4448563135e299459991d909ae52b4592416586e20b3c148827d02ca0c6c06786b717f60ebc1d58d0106de003c3aa91690dba2a545ac869116262fb41d483ab0fa2376c1e68b3282cf01ec0b346dd860621a45aa8b5d0f3e1704a4b85e286df1094373836f16bd0dc6167829102ca2fec36e8d0d05220c6c13e86b707520eb43e6837d0ff650641b8922a859f0a4413e81650636033c5fd842507520eb453e87e505ea2a8416787cd285e1fec37385f9245636046d782531b350b3e58086b7075e0eac6808b0515fe219c36e86910cf22be457d8af315fa1e7c2e085e3135e266c4db89f30f3e1f6c167830729b2289c1e684cf15ed1f960b28a7d05220c6c5fd83a9083a0eac3708aff0fca340458286930cfa21ac5798c7f15fa2be437884cd21e60f3457b47e582ca0a441a48acf0dc62bec3d6827d0636033c35b83af07520eac3e6916b06fa1fec57e94190b82178c4cd89f3286e2c043d8928506e3507432e429184fa059418d80cf0d6e2fec1d783ab05220dc46398d150eaa1a1434886791a2e34943f28b01070a2bec5818d492a421e942e0887314ae151c2f18af9135e158c8ec8af7079a039425b47e597f6059418d829118e633ec1b887e506de2ab65b3886316c91f9613e829106362fec0b28c731a2a1d5439a429184fa059418d80cf0d6e2fec1d783ab14fa2a5c6bc87e510f221ec8b58a8f150a2a2c3aa868d0d02521ca908a7f1512294c2a385630f4a170454185e3079a03944d791d9096d09f60b2831b17f60ea4011841d04fa29f45368291152e1f9443c887b151e2a143aa94870be10a465fd831b02ca09f453e8aad0f9629b41d487b115622a3c4368291153236bc6d64ab197f60c6c0b2827d155a1f2c0078bec955b29b453e83a9004610746bc8a95110221a443f8a8515322a3c44487550be3022c290438596023404582838515fd0dbe43a886916d21b845b1427d82ca0c6c5fd836f156e09f46398d7c84fb2fec2f88acd0f9a109420e8bed05c2003c13e8ac70e4621fc33e8ac88be321b44348ac70d1e2b221b7c16506362fec21283a9083a17c41b78aad0f961a3c5f687251b5e366c1338dea86df0ea4011841d0f9a0dbc5f6808b1b5e366c1328d20955b0ebc1d483ab1a022ab457f8b05001e1d5433c8bed15fa1bec6f6436f8d6e10941d4841d0f9a354c5f687550e460b8c1b7865c955b0ea46808ab110d22d7c00786e117da35545564ab187522d8c00786e117da2ac46aac2851b61354e1bf827c8be3059418d8bfb0752008c20e85f118e614840458d491a9e2d944408869168a521c5b44d4f97f6322443a8863290e2d9a6a4cbfb16062c0442e8873160a521c57c4c73884a1a3c34486e48a4314846a48c7304da41a26a4ce8304ce3a52504cab7054a2b1a339c07d1d290dbe1d7841d075618ec33f93d31112) (q (ReplayFast.packedGroup 6 0x28d45768195055608548f048f797f621e406783b30713138c588413b8636039c0678029003a008c01384e3027628fc522865114960ecc26c8a4682770c6c07384e302760e22328c6df03d50e2632884e7071121d652f83b314b51946011841d01162ae453d8a588713008c20e808b0ca229ec1c4413b8636039c27181bd10ea04ec50f8061154521d62718ab90ca30184510413b8636039c27181bd027629641c4c061143504ee18d80e709c606f406784cd066e04ec1558389145a018458443898316138c1d58389145219442dc911a8ca31a3c0318a1c871303943e4828f06b60c041c4894f129622f464a820f00c2059e1d783ab161e19e453f413b95c6018451240e797f621d41c08023083a293468a836f01ce29940b38aef100e597c04583811afa0dbc1bc8807064e04ec53d416781ce2fec1c0887502ce19445fd8d0111ee008c20e8d0d810a09ea47bc2f5037a29941c08023083a23da680c2f5037a29941b783811a2a008c20e871111ef35f40458a7a82cf0aac1c08bfb10ea0bd41b788f701ce29941ae8d15060203840b388bd19f7322c38587111a4a084c6be4c8b841a2fec1d783ab0c76349410982111afa1cd46bc48f797f634541d783ab0f8e1f246928b330e1618ec2b182e710ad059e5fd887501ce2994070819506020d741b783811a2a23dc4a7838919161c44a90827b0a8e059a645c381051e35f2073cbfb06de0bd41c08d1510ea0eac1bf81b31a9e0f9c2b4857128521c445778b331a4a33b46be8c8b0556084c0738a370602038c45e89452a46041c66ac4d50301039e5fd83811a2a0bd41b7856906fe039c26a8186999b0dfc0db918297db0dfcaa94aad819e2fec2498b1d0d020ecc59c49b5819e48843478941969e0ecc591490b87520eb4483c7c1095503060608ad3017628aa479c36d160a2c0c4308af88f9f28e458a867d80ca2a5a249c49316c2220c5a2449390f221ec59f43cf89b6289a1e5c423004e04941f3812086df2ab443a886916d10c6e09486e085430ebc1d4958283d70ebc1d487b30d0218220efc065151d056e1a38074821b26d4085c8c10575033e37081570dc2056c65280cf17da2c0a067cca5019e2fec1d48c050216183457d8c7d102a07cc8868aff0c7e195c12f410b87522fec0678c0506360a84652810b180e2bec0868a7d03ce078c249410d8d1e19f43498aff15fa2bcc43b87ce82170ea45fd80cf180a0c6c150880f194a28641d783a307562c0468a885d03e62c1440a836f0cf21a443428afd15e62bec1e683cb079e1b1c35c86c515ee2a842b88347066e23cc52b8acf15c23e1c0f581df02160434976436f994a2fec580887315f2217458280cf0752203c68a81f31a56241c57d82cf0cda0dbc57e49078d8e079c249caa1068e2b3a1b7c3df194a033c1d483ad075618541e6869b15ee46b4912434980520074340868f2c45056e370815b07522fec06791dd17f6033c1d48387029a50c218dd045102a40fa150c3a9075643c440a90ec852b1a3c11f415b97ee0dbc370849304b62fec5b2886916d20ea46528d15155e056c10282a1050a41a41238af102860d22102c37d0e224d720adcaaf03b62fec5b2886916d21f3418187c3194a3454007831b168a033c1d783a9005200741d68a97040a080414a87bf0c124a148ef863d0cda1fbc5788d2505560d641088235120e242c4a091ed129e48e4b5e83891afa056c3888c89a90e299a609c3af075207840f18adf16a619ce3df861089272fec5b2886916d20c6c5a28ca51a2a008c20e84930ce60df43888217290e021413f467397f6329468a8b6510d22da418d8b450752008c20e82a1182606cc0438a67051e19ca609c3a909aa0a3c74a85f1811a3f22249cbfb16ca21a45b4831b168a329468a80cf092628e40de84d50be20a8453d8a6706fe1f8e0738569030d17c61d48a9f0e22597c3b685f10ed11356011841d010a021c38894868927017c54b436f8dc22fdc5f9834709262fec1d4801d004e0eac56f836f09aa48cc91e867d0d262d845ad8b1511062d1427384d9099a28e46098b27166a02fc1e68f2489ab033c6038b530752007401387b5164e135451c8c89182602fc79685db0fc63caa26ac3af07520eac3f184e909aa48b458a8b3516b6190c68e436f95be033c6038b5307522a5c0f3903f06de2fec21183a9083a139c5a284d50b0616448208fa3035e15d21b7cc8909ba0dba644ca39075200740138b271826365a603c3af0752301a249c0cf17f60ebc1d4849324421ecc54b86090d021a1c5b08883168a139c1b7449383b600a400e8b53068e2b7c10387ad19122d1426c8b2709ce28e415f8931130213342498b3499132fec1d783a90756220c4378b6116d21a3c91e86790efe1ed45ad96871596322427484d5162a36a468e8b3499132c9c56f83a9003a009c51c80db017e0a3c7894c7389c60dba603c7b30c212fde3708bed869a2fca558c4e7004e007426c80d7154f4ba432a4a7b833201f45fa49af944a017c53c499b80be28e2371c6bf154d1b8600e80728be311bc8d6869a8bc70c4c91d43e78ad247ba1c2c99909c611d2198c3af07560f9a184ca97162a2d4c8718ade85932d3c3638b60858b33546664291875e0ea4014801d0c1a18241648200819f3294067427d84fa0a445a5885d16890a46433887316d1) (ReplayFast.packedGroup 6 0x194544410b89b22c7c51880bf161a033c1d584cd165a019467283cd07e23cca060c7f117f6218414281950f8a033c21284230752007401387a5018213a4271868d09ba28bc26891f5163a14f45958ad501b611ec05f82bf1e8a5a9440a929514920d0437540c197f621840ca810b05ea030458e84e10f6a28bc0c8806515090306007819510720ca427384d915a603040ed81e7052a2a02060c4d9099a2c6c00e802701b60a141d7802907560fb4540868f0cf22c8432183cd02063ccc10480c10682291a17acb0b09b22c1a085c7f117f62184007819510721f1406783b316160bd433a868f161e29fc1948ad102161334584410b83ce0be406783b30f4a1fc423d810b06690ca63e5842508461edc942832910190cd62e087c50ef60aa41558ad106522b8a17ac0cf0766121c3d28285001e1f2c1d4801d004e139c8fa84cd14522b4406d8b09055202fc23d82bf05ea260c3bd949b0bae175494a8c0302050bd64608334857f0aa42ee85d1077e0afa0cac83901ce033c5fd8b0311e6217c26c8aff15ea0a142718afb023b0ecc57940e7819e2fec1c080e71072218c479836f1a0a138c26c8285162a2c9c1d98b5281cf0e045fd80e716d2047468a8b65032a2d4c17a863d0c820cc469242f581ce2da45fd811d07022d94181819516a61e7c17a819f136e27c43ed42f581ce2da45fd811d05ea0e045b28303032a2d4c1a48d1709962cd468a846f0f3e1f0ca43938d14ce2bc41ae82ab01ca24d45fd8d15035635e4348876e86932d940678bfb0cb20ecc593949d13e227f44db91d9033e521c533938d15e20d242618b3486931f0c07294dd05132fec1d783ab041a18ec6928213079a35f425b85472a41067e68a86ef0e221c2c6be8d25042627b20cacbfb070204740738b6905ea2d941818195033e35e40318d16842b19b419841ab9a2a08441078d25153e35f20cfcbfb1a2a0ebc1d586791a4a067c10982051af9067e5b28bfb1a2e34541d783ab0cf2349432681ab042a067c59342158c9a1e843ed89f1136e47642678b35079a18944fb86ef191106ae5b28bfb1a2e34541d783ab0cf2349432687c31472067c593824113fa13c41d585630ae247bc5338c9115e1067e34283af07521ef430781db03f6457456f4195823a2fec17a83811a2a0ea41d586831a8d04760738bfb023a48841428a970926139c639411d81ce033c5fd8b53023a0654249411d81ce2d4c067811d168a06562718b1507661364593411d81ce2d4c067811d0d1e1a3454b8b1507660654593411d81ce2da40cf8b5b0f8e47d456f82a905ee078c58a84dd164e047491e84d109d21dfc59a8a392d0e038c0d58acb28460d6c109917e823b2b7c5a98029003a2a5c103811c83c747d45a980cf005200741ef83b3164e1ed491e82070611067e33a8330832b138467e413b8f6a078c8fa40e797f621ec18d80e7027606541b684932cbe1dfc91e819e83c70c3c06883490595065609d831b01ce033c26c819503c6138c54f8215099a0df4388965f290e215c3bf87ef100e151c273923d051221d41ae83e715022c845158b1b07122b921f3c3b315122d345188b2d15d20e2617f821101c60f341558c98851329fc5838b0d14522c245718b0f05fe08443d380e30f9211ec1558359126d078e0ca8bfb10f2033c4a08388832b2fec43c8381075e0eb41d592210f6647dc27382851a0a2c8c5478a3516ae13348ef87a705fe1f1c1088b3115da11ec07182ab06b247b416a8929131648bc25a8adb079a1f948fa413b8636039c5fd8879019e04ec0ca84d90512078c68284e3050a08520f1cbfb10f2033c212841d075613341f3948717da1fbc27384e303c647dc142872283c71bbc0f18b1114fe2c1c5868b0915c61c2c3d3847b055626e458741e38ca20ecc0f18a888ca32a041f6c06514550a26067922109c608545f6877f247a48cc4da8b10842b2c645aa83b3165106565fd887b019e0ebc1d5836d09262afc2b8835b16561f240ca9221242a1a3c919867916722b543da8b3b05520bdc58e821307662c2c2748a2f01c652fa0cacbfb0926067c1b6413b8636039c5fd887b02760db42498abf14ba06540cfca85042a067c59c82858ca20a2210acbfb09261a345858aad09c20194517419f8b9e2a14014801d23ea0cc41038ad5023a2cea0cac35b17f621ec06783af0756488490a868f246619e459c8ad50f6a2cec15482f7163a1f1c10983b3161613a40cf8a2e82770c6c0738381019e0ebc1d5821509c604ec12882892d6213640ca92150d1e19e427382850d8e0d4447b83b307da2ca42cf91ee91ef2ae452c8b0f15a228a43e3821305ee07a40708a0a850b2c7c5608a5f169a2b5c518835b0f8e084c15482f7033f50cc0709180832b0c6c07384d9042a04ec128828909c6033c0ca863d0cea067c5868a8909ce078e0328a30833f1e94363819f0766078a0cfca7f1572067c58741e395762a04590819f850a0bfc10781e30b8224220cac31b042a04ec12880e70512138c1c080cf0756139c8fa84d9032a0d440cf83b322362ca4a4991ee833f2c6453f8ab915a20cc417f819f0c8a2c3a0cacb1f14be28c45448ad7032a03840f08778851348843408d70842b039c5fd8879075e0eb46828ac714c61364266835b16462cc43e488f7169e48843d98a8f09ce477c17f820f0512))) (q (ReplayFast.packedGroup 6 0x3334388870b020e35f469283610c9a55b491c418d8276039c5808bfb032a030458280bd159e1ea468a82fd10e62be406680d11a2e033c52b84db15ea0ecc57d82151a4a0f3432689f712661f6a09dcbfb01ce065405e8acf0f52345458082fd10e62be406680d11a2e04ce0308a26823b058c25140d188de132c2df8af70a2a139426b8a2715ea02fc917949b130224c2066c0e717f62c044398af9017a2b3c17e87a90552030458285470ac615a457b8a5701ca034457087f7019a289c08e8d17027627a4099413b81ce2c0417e8987125648bc099c4d715e904760738b0105520bf40688ae101ca1f0c5fd811d131a262ca6e89fb035650dc31e864d04bd04760738b0101ca1f0c5fd8d1501822c1406784b7079a0f8c57e94a50e160a22068c0e501ce2c043e18bfb1a2a030458283af075a201c8ef938d2cbe1bbc3858d7d1a4a0d9c109893905aa26f44c5944113d22bec3de8af4819b039c0608b0517f62c044398af90ac62bdc2b48a5701ca151c05e8acf05fa1f0c68a82a909b62bd44f48985130e263431e881129ba0cc430c8d24817b03040738b050f9a06545fd83af075a0ac408e8b010f3a21cc57c80cd148602f494291df0fde2b840688af70276151c2b48a5702660c94072818d128a289c4c484db13d22bd209dc0e701822c140ca811d16021e745fd887315f203341e58d150276335452b413b875a0ebc06080e7160a02f48ef8195023a2c043ce8bfb10e62be40668a4302b2063c09940d1875a0ebc06080e7160a02f48ef8195023a2c043ce8bfb10e62be40668a43075615c42678a570266063451340bd81ce065408e8b010f3a2fec4398af9019a290c68a80c1160a033c211877f0f821efc5f68af50a862bec52b85230766345c23784cb0b7e2bdc2a384e501ca25fc05e8a26819b039c5808bfb1a2a030458280d115ea033468b84cb15ee04ec3bf87bf17da2bec52b80e503620cc469284e51b1e289c183819f048106c60738b0117f634540608b050c7a1a446bc83050fb6067e4c289f10a8e26dc0cf885082772c0468b84cb15ee1f0c68a82b10f9a0ebc1d6928523be1fbc57082ab027618f416786910cee2bec6bc8d250b820c1440896b4827734542378d4a819b039c0688af516022fec68a80c1160a033c1d7801d07be0ecc0668afb06621efc9078d2503b607f40fd864d154235e4b558ab706fa1c4442b859f2d8903461d483ad01a214e448340cd8c7a039c5808bfb1a2a030458280cf07662bec3df86851af204ec51380cd061a0d1c1658aa103b65aac55b8711273a041209dcbfb1a2a1a140328d78823b039c0678bfb0362047457f887715f2136427384e315ea289c57983b315f648840de411da3ea033c142868d0276047457d41b181ce47d45fd8ab115f221dc57f868d15e6039c1049215037a289a0cac0e717f6108c0c58195036206dc57c887715fe082451382470a82036c8fa92150d1a070a123c0e7036206545fd81b715f221dc57f828515f6033c12391f502761a3408ec11d15e9091e073819503622fec0db8af910ee2bfc104818b048e036a104c28515f6033c2708af5076613a457940db959e2fec43b8aff050a2bec067801d004e289c1048af501b6146c1d980bf15e61a342688f4515ee177440042098f6a1374104424781ce06c40ca8bfb036e2be443b8aff084614f427087b509ba289c104d23d03872bcc0dec06514f906de07381b1032a06dc0de8a2709c6018457941b78362039c0ca84d915ea033c2118a430a86148c2738a4315ea007401383ab144e035c05e8f3109c62ff20d8c395032a0c545f5419597f6082443980c101ce06545828af90362168c8f741b197f6082443980e7032a2be40608b051a2a1f0c0c583ab15c20aac3fb81b11a9215c40db87110e162bdc5138d7d1a4a038c1838361042622f416a893f128a281c45f89fd038648e20d8c0e7032a2b845fd820910e62be40c58a57026606f40d88a26837f07dc11d41b181c20c1c1b187f717f6039c68a87c3036225145039239037e237c4f881c3848e070c0308d1683870c1c5fd887315f21e7406783df08de4ebc40f86b70385091e18380fa837f03841b182ab0182039c5828bfb1a2a47b464587110e1635f464a8d248267039c52b8ae10fee2fec4398af914860c940848945128e23d4099852315ea0f3c0d8c363055603040738b0517f6345467d947e832b2fec10488730046107418d81950dba09f46888a4903622974042920715ce2afc03e82951d02091c0df4295850e06fe1a08aa4832b03042118027052a06e40df8121032a294214ac32d1491082607381e2832b0dcc90540c181ce2fec060819510ba078e6528b0083bf2a5402f8a3700c61394589419581ce06466528b028217219442f8b6481832fec060810b09b206440ca80cf09c6139c58a8a3907662d4c910867c832b2fec42f80c10216136406784e309ce2c4451a89412442077a0c8cb2710be2c8a085c10b10be218459f410b96c221ac5a240c190722fec211801d083a009c060810b09d2138c34684dd147213445a291f5164e14f459a857315be036c2a580e3017e0bec4f48f43131a1644472410b850a03045a980cf162a0ecc0f18b270d1e13843e740c1850a003c0ca883917f621840608b390652139c1428ad709c62c3426c801d004e28c406d810b0d1e) (q (ReplayFast.packedGroup 6 0x2ae45898075051e0d6c95c8d59072109a60998023083a021c10b8269079e0ea41d582e998d62c62134c1331a9506ce0d981a703522be20d9ca27035a28ba099cca5003a04cc03a416591fa09ea099c0e70eb6008c20e8133010e58ec9ae4133866605940998c0501ce1d6c42d868f075a0eac14781b305ee0c0c1808add16ca2b2451b86cb042e486413f84630af22c945b382e914ca13041b58b3283670ccc0b28133051e039c3ad868f0b920ccc0b28133051e3014073875b0366175456541b3980a05940998333051e11ec073875b0ec2216c342868f0c7a0ebc1d58679003a13843eb89f1136e283c2a982cb08c62b0c5608abd04d217041e688392a3e188c4568547041a08ec03981b30b8d118e10b965c84d31d843b383ab15862b045668abd11260f3455f826908c6178488e45538c7a039c42d8c050d1e1d8427087d713e2283c0b2813306660a3c3ad85530bae486452a835d0332507a2ebc27b1599154e199816502660a3c60280e70eb60eb41d5951f0a8e09ec52a8553157a130416e92be88f7039c3ad869104f62ae2199c16502663014073875b0ec21d9c42d86850d1e1a4431e822707520ccc0b38b1516262c343e384e1060617043eb89f113fa47ec2eb81ad0332069c5858a591452224c26d85e70596032c583809516121fc423d8d1b1185179e85285e1218d175e181839119ea0d5c1408ab88667039c3b383a907560ccc85184cf87de42ca199c16502663014073875b0ec2216c347863d075e0eac33c833316b62d6427083030fae27f48fd84cf04f62b0a267cb590606039c42d8cf286670ea4073876706660f34073885b0d0a1a3c31e85d706b6179c03e82cb14ca133c1c8c3030722253c4fa87d70f3a1e7c5a944cf835a06640d38a5d099e286a2f3c35b10b62ccc59a8b2d0f3a0c0c3eb89f113fa26dc8fd88f907222cdc0d688931655175e073875b10b61a3c31e85d716662cd455e879d0606085c13f87d706ae4fca2ebcc0501ce1d6c42d868f0c7a0b2c85f828115922b2c52a879d06060d740cc87d706f748241c84133980a039c3ad87610ece1a143478691075e0eac33c8afb15fa2bcc09982d3096e0dec55b85d5842e42fc13f44b787520eac85185e121750dee1d483cd15ee0b2c52b807d06673a541f08e988597039c1d683ab05950b4e1d483ab000a0ccc85141338d222bcc1d783ab0cf22bf407387610ece1a3c1d68023083a04cc002808504d20f3457b82cb81e213042d095ec84d30ea41d5809d21d504ce3428afb075e0eac33c8afd0b821a44579868f1602039c3ad885b0c7a04cc57b83cd288627c44db91d90c3e188c134820d05a62adc25b921904fe0dec582855314ad04ce3488af301ce1d9c0998b0308461324267853d15ea2be428d920482cb301407387610ece1a442ea82cb15e60ecc0b283ef011e39ca2eac3a9000a174681e809d20510b2e2e88c0501ce1d6c3b0876710b61a3c34882cb16260ecc14785c984f62b221d9c3a9075640b481583e120510b2e34784e10c7a0c0c3eb89fd23f627e44d9964b0d0a1a441d783ab0cf2172413d8ab315862b0455c830b0b82179c1d98abb0f82516c16545d1980a039c3ad87610ece216c342868f0c7a0ebc1d5867916b62d945a985c106061e7c3eb89f913fa26cc8fd85e7000a172413d8aca8b930a3c67a902d012a39b22dec8fd010d158e5a98afb16a2592c56b40e781ce02f4581455f817a03045b44543884a0ebc1d4847d0f6607e4374860889270ea41d5849285930b2455786e315550b2616486c30d822d4a29ac5bd133114ce6798ab889c30ebc1d4879b0f4a1e743088b5089b3017c51840f785fe03da1acc05f144e28dc17f93ad13fa47ec4d780f786b203da26ac7e7017912e635f9146896b1214254c3a9075631ac6b24493881212162db899888fb0ebc1d48d6e846b18f411a821100c62d6c33d8b1487db024404d8e6687cf076c60942898a060a221e7c37d2d3d0f2e0a88c32877f10d45f44389875a29c213ac15904e90dc61d3853486df0fac829436d886a49f210ac86d04290d8e22784a886c321845e543498bfe4ad219ac37311210ca610b968a864b1664a47431b8f6214ca17dc8970abd016622b805884530dcc11440bd901e02f217ac3fb0b910b566d088ae859f01b44b342bf88624142158d3ef1bed03be12b80ee852b01b46dd42898f1e12e2123c037090907d601c81f4848310c4832421f88664f1a10ac72b19890826aa5891e83fb10d43d541c3886657020dec4332b9d06de1d391d483630964ae841238202048a0d5c4272b6d067e0c68a96832b0ebc1d5821e831b018c58a413b80be139451b40dba4760b6c38884d52b09034602f80631451033e23e8a8914e607a453440bd994a02f2066c20f04222b0a05ec0e7019e2fec06680d115f221dc57f828504122bec51380bd07662bd43da923d037902f607380cd17f6034457c887715fe082451380bd08462bcc26e853d0352036a068c0cd01ce2fe407384d915ea033c1d98afb24420dc453e40cd81ce02f456787a9055203045828bfb075a0eac68a8b0110e60bf457c80cd01a22bdc2b884c1099e295c26182e9144e2bd442b9429245e1c446928929192a35f2068cbfb01ce06540608b05017a2b3c3d48d1516020bf44398af9019a47bc57080d11a2e1fdc09d818d1a92) (ReplayFast.packedGroup 6 0x12147ba90c91d32430c0b1809f14a9068e3e680e105c20ebc1d6837301ce211c3cc80c128f1059e56384651571038665280e0813f027c74c82671d0d027e1358166812f007404b90c91d96024c03e81a31ff9025e04b8ea3013e0e745fa4097803a025c04a807d1fae068e4928a62833b10740118087003a0a4c0c48b3b0de64324751809500fa3f5c4928a5c83130a4c23390c902ce3a62071c3af0756086a070c0c10236279c07080bd090a038c20e8023010e026c0468e9882cf09b483640e3883a008c04380e317e904ce33f863682372824147829315fd03ee0488e9681c31074011808701822d845658ca501ce038407d853501ce2b2c5b08293084a10742dd88b3032a1c8c5ad86f3219103ee23385bb1689038658180e701822d841498a7b14ce03845fa848501c702447e640e1834e06b451c87e3168903062118023083a04cc07d816701c22cd4060818916ca038c51c83170652139426f960d010e2b2c5db8b45164e046c07383a1036a06ec5338575149e153403e851d1d9d046e42d889516060c0c147835b035a0deca4440e381f604cc0b380e1166a03040c48b65075e0eac33c8b5b01c632940738b0310b6046c565871101c6046c39a8aca8237069c18387c704260a3c67a91cf129e1ddc4fa811a8313138c26e84e9111a2d145938a3901ce485444f81a915be1dfc05f8eed0a8e1dd2060c0fb01c22cd40b38133001e0ebc1d68b690182216c6528b0306be06245b287cb09c6137427487e1168a2c9c51c87990a96038c3f789e90d3221020c4cb6901820ea41d587d31a8e22b2070c0fb02ce13445b284c5164e1e842658b4509a628e40d48133075608fc0ed818915be02fc3bc82c701c2216c13e857114cd0626099823f003a07dc03a416781f62c541d58133075210740b3847318d5059e07d8b15075604cc1d48c6b075e0eac33c85b70b72167c06080e71abe05ec5b440fb817a059c2db81a3017a04cc1d783ab0cf2003c011841d01f606cc18888a3112a090c1068217010e06240ce81a9065a0d0459d8b4b157e2a941378ae6833b06a40ce8a4881f703ec0b380bd0ebe1d940998bb703c64d74011841d010e023c5fa41e387520eac7e98fcb1faa3f5ca978fc8834703ec0b3841d08e602f43af876508c2216c0998423062e13a41948205047e47140ed960d09a6137c17681050166097c0d181ad03c60b1c5a041e3834206b456a8c1f1491068e05e885b03c60b1c155833d183e2be40d18a4284bf0c5c8e282ed020a02cc11f81db176e02f442d828704be0aac16381e284bf08fc19e825e858f0bf4a4894a8855732945674287883a008c043838103b60b1c0a0817f05960aaca108b3281f7059c20e8473017a1d7c3b2846102660ebc1d586790846062c07d84e90652081411f960d09be329412f828716b22d045648b25051e31ba143c18b05d250845d181af14a9097e0ed80bd10b6089c1d5825f16022be455b8af50a36165cad689a7050e24b4550952703ee2b3a174c0bd10b60c0c3ec89fb13fa26a48fd8cf5017a216c55f8abb1482148c2cb42cb94ae29545d18a64855702f442d80e5059615342ca82ab134e2c9457a89f506061f62165caf928422d02155c0bd10b627a44c389891256269c2ca8af90f162b5207dc0fb073a02f2140c3ad075603c42604205875e0ea43cd879d0f4a18245a84189946628ec51782e9146d046e18387d881f7062c05e81670ebe11841d783ab0cf2003c1d680230392046c45682cb0f9a0dfc676818901f6151c9f3884502de0a043cc879b064e02f442d833301c60c0415587d913f627f44d491fb0b2a2be467a8abe81f7059c05e875f0316046c45681c9059606243b28133075e0eac33c83a92652503c3bf8609040a0ccc18080fb0f3a1e945a84301860e0c0458040fb83160ccc07181c9059633b405e885b01f61f64155cb5916022bbc56482ab051e084c8e740fb81c60724165818b075200741d689fb117e03ec05984ef24be12aa199ca27146e2e8c51042f78f521e7456e42698c82592a0c4c0bd10b628b45998af706021e743ec89fd23f633d41028abc8237059c05e8133001e109421183af075a1f2c446836b0392072c1bb811b064e0c6420e847308461344121857305da06220b3c13307560ea420481668313008c20e8ce30312085c043416784d220e4099816705be0bda0b3c00f026609a419982270046107469c816715e60f3437786fb0ed62ae435b821708c60dd46864463945249240d3830116261e744a843cd84d20ccc0998d3915e60d7c41c80bd10b650d4508892b047e0bdc0ed830b1b550da60d78072866704cc134883906220bde1d783ab0cf2109420e823f0486085c39491b90ed50ba63ce80bd10b60ebc1d482e9142627d43ea94a90c82288c51881fb0f7e183a174c7f1017a216c1b08a1b05062884231866f0dde28b42a5883c85071bec1b44269817a04cc1d483ab04d22254174426984d202f409983ab044e0ea417b818b050622344498d4b066606b463c433384be2c04579864d2c790a0e0c5822707520eac5828283035a58f45a588a116ce19342048b1885ef09a409982f706650e462128423075e0eb42dd81cb115a0cdc3e5836b8fc2340a199c3a907560ba66a582e885ef04cc1d483ab0812486405e888d10b604cc11383a9003a0eac635816715e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a47b0902f275e3c0207bc029003a081c21286e50269033e00e807302ca009c1d480c1058a060c8558029003a081c08184250dca437c2f08a8916a22d4c5a793ad13fa47ec067819515f603dc19b8ae8832b03040138165058a00a400e820702060d040674183804e059406082c5005200741038103019e03cc1a086e082cb009c0c1819502ca02f20cac027152e0a8c5b04165883a124c23a81648307007403980270306016c1a080e70312303c1d48191918a18320c1c4250dd20a420b3c3af0752183c8dc860882cb0ea41d58493096a31ac1518b10826b0b240679034824f136454440e3813a023c76440c1804e10740609595070a038a060c027084a0ea420e88c501c611d409386e5026a2a5c5b08adf16a6030415181e7189504d6462841d01c611d44cc87cb004e0ebc1d680bd111e2294079805b026a1e643ef8492826b1094211801d02162032093c68708f903ce0798a8f053e2bfa079c2a3054a29f2071c027084a038c372847d0d0e13540cf40e3804e0ea41d58c0701e6102463584a90612038c58840f3980e135406040e3961a2b4415181e70d7e40d2060c027152e2d8456f8b5305460be43d681e72a8a08d2013c8c5004d025e011841d02c9009e04b8a77004e02f404b821701820c643f3823c818303cc16e813501c60d4404b80c1004e02f4455837d1166085c011841d04ee02142b48126826b007408d807481e729d404b40e381c6025c10b80c1061606fc0794133875e0ea433940f3884a0ebc16481fb0f7e5b0a071c0f3004e02f404b82170182007401180e305ba0b6418c830b115622cc5ec856900ea049e08d8353028605340c140e3812e085c071823a82370074085c33700e503ce0718a77012d038e07181f917e5038e0608027017a04d40c48127084a1b940ed811b012e085c20e816717e607dc07181950632484c099827681c702f41d783ab115645ac07980e3021506263e587cd1155059e1d783ab22d2076c10b83a917e607dc13d80050266444c87d8167063203ca0b3c73f01c104d621280c10dca046c04b821707520c4409a9585000a37a409941358622109406086e50236025c10b841d28d2488c099ce030752008c20e8085000a493485694f921f5049e6528027017a049c3f3841d0046046c21280c10dca380c04b81270f960dd4042821704ee0e3413d41278236109406086e51c06009c05e8097042e008c45587cd06fa0dd45ec411b804e02f406084848217158c3d280bd10b6042c57e8b01159e458ca4a834a82171e945c7810b16b204d456e410b8f4a02f442d87d72c9627e456c89b322c503ce5ab8aff16be2d3c1348ada81c7336c31f864716a1009e0608b61004e0a940c8404b81323f72013c04b01822d8404b8217084a0ea420e83ab0216009c38f80f301c5009e08583a901822d841d5802701c72c5423290b307ca4292013c3ab075e025c8b58b5b02160ea402d80c1083a109402594690dde2d8408d863d0d161a4c3728b5316ca1e7c013885b024e2c0c44b8b4508ce431c2f38663059240b417e80e2824f0c0cb3889f1136e51041688cc3034e066451c837514cd009e1be8bfb1a22132c013411b87560ebc04b916b16b60df4085805b01821074212804b28d22d8410b811b01ce3384188932304ed046e1d4805b0dde0ebc1d6885b10861e643cd87e116ca191c3ea90ab218a27e423389e3168a1d442dd86b72d51042e02d80c1083a10940259469012e085c4cc847501e6484c2658485004d03ce1d783ab0265009e10b8023004e039c6708311038206e407940e1800a1d2c856404b812e0ebc1d5916916b603045b0804b0de21cd45b4404b812e0ebc1d5916916b603045b0841d0096049c5b2864701c243843458475162a119486440e1809603045b08097053a0a945578b0303f229da025c0c116c2025c10b80e1054a012c58140e383ee2b7a070c097075e0eac8b48b5b01822d845a9863f084a1b9410b83a9217a42bc87290e105921784af7903715e207dc56f83e5162a1a4c5b280e124ee2da2070c10b06ca1fe41268cde812f0304212841d01c21c94071855f10b606ec093809716c22b2c5ad8b5316d20a4c37a863f103a438423286931629025e21280c10376049c372841d01c21c9407180970236059c5b18b5d159a068c5aa41678182038420e84250e4a038c0dd8127012e046c372855f10b60ea43f8816703122d5c5a782130df60a0c2e090af21ca284c2ec86208313030420e842501c21c9407181bb024e1b9404b811b02ce157c37a90e50d7e062424290c88313119493986931619059e5638ac315821bc40b34097884a1b942af841d0e4a008c04388a51332062404b8ac7157e2b0c56086f108ce12e204bc999083a008c043819d16ae1bec04b4189883a10943928b631696062456641bb81c2157c0608ca51155068e37981678d7e4392093c6890a850386070837301ce068c447857f109a212c42d8379004e108c1bf812706ae107401180870182046c0dd81e3156e2b1c5658ac902ce295455a8199198654a4560868b24e5078e1d5895301c6009c211812707520e8c290842b03c601f474e8ea31d023a5c720806d0d4e0f840af84ff27ca1bcc3988b5b15fa2d64a948aea83c7038c073885b14ae298c5308a6508ca191c3798a59057a43843458a5e8377046c20e8023010e) (ReplayFast.packedGroup 6 0x4322068c0d107560ebc3198b0f0046107404d809101ee0214093801d06d23f4a093c3ab075e18cc58786451b262c343d9816681ef3a7c74b861b1d45033654b84a90ec202f204bc3a9075631ac0318761017a2a5a02ec0c1004e0ea41d5805d03b604ec04b818302ca03dc54494f114fe0b4c06683e51d2e024485940f78752009c060813b012e060c0b280cf142e2a5c02e872b0746007401184b70bce1ae42f0843928e2026c1f48fc924be4f9c8538b892151025e02e80c10e560ea41d1801d0046025c0c480cf00c603dc25b85e70d72178421c947101363f2492f93e701aa429c8548f7100d62e2207bc3a9031203dc09b8063019e025c09d885b00ba076c060872b004e049ca788c07026619b4568815b161e2c4c0f08cdf03ca084496389f10b861a8ca0341278752018c2118b0d024e1394b0684df16722c7c28d8bd0831304ec02e81db01821cac1d783a9003a0eac3b3875f0c1a18cc0c48b4d031a00e411890df21c2018ca588c36831b0ea46bd90aa8313046c62281f2823717742f090de812f04ec02e81db01820ebc1d483ab02362d4c04b87670ebe18cc5ad864521be17848554097818201740ed811b16a60ea400e8023083a033c2f385e128e2017c04d8085012e28e208dc3a9023504ee02e81db0182009c1d480bd01ce2a5c1f38aaf06762b7c0f38b53023753c40c6405d8182009c02e80bd0abe2a5c08d863d06622d6c322864f16a60a145b2411b804e017405e8a970182046c2af80e70182009c09d875d080e524c0bd413b81ce157c1b987cd017a2a5c007802900461da4198805f0e22089451c93eb0bc5046e2af80bd0ee2018c3b68b150e221a0c3468acb16a62d943cf911680bb0304013805d0306059408d8a7f118a0eca08dc0c1075201740c1802702ca04dc341868d0236001409d88c52059059650b8a9710b60ebc1d483a3075611843b3875f21be42e485590e108660f9401984430d4629fc2378a8502ca121c26f84dd23924e5c50e8127152a25540d492990a2e24ea0c1c0c1004e107431e84a90ebe060c2db847283070eac1d7863d0c662a2c25483a908de059426e91c9152a19045444165950a0eac1d7863315162a5c211853d18de2a0202ec0c1075e0eac02e863d01ee1d7c319816508de060c0f584e909ba062402f8a328313108c29e863d07561914ad68b1f16a6146c59c418387560ebc31e863308460ea40c186450c9e2d945a88b4123922c9429e8c6e830718f45ac8b5b16760c143ce865b034a2d344f982a112560aec56c416587560ebc31e875f0c66107423988a11b262c3c3328b5881ef18f41d483ab019e018c204815b0bb20644586405d81820ea407b81370eb60174031815b000a04ec864827b013e2ae20adc3a9003a008c20e90a528e2034404d8085012f0da47e4405d81ee0ea40678137012e0844060875b07be1a0c346811b000a007403a825101821cac02e813b21921a8c963827b013e177c8a18ac8827702444628e6c8237009c1d48029003a008c20e90a528e240a404d8085040e3f2403985bb24be470c9f381af12160a042774097812e046a09bd0ab218a001409ac0911d3d046e42d80c1075e0eac3ad87e7023618ec1068063162a522c589411b80c62c3a04bc85b01820ea41d584090cee1d6c3f38b5b16b2522c106809681ef216c060872b075e0ea41d587670ebe437c85c90ab0c66438435183e500be03dc5ad8a33161e490c10784e929162d6207bc0c10ece017c3af885b083a084407b88a7114611cc08d8b65060a04d207bc5b7042203043b3805f0ebe216c20e847301ee046c5818b6505fe04d666e87dc8237084421183ab291628dc5a0960d09be56b428d8b2481ef216c44684e9147606cc09b8a2681e7026c7e740c1818200740ad8072819f42b4863800501223a82066d4712149030601380c1194a03ca060cca5019e18f401380c1019a2a545478a9710e229cc17e82f70fae27f48fd80bd00b6062445588b314fa342c1668cf313ca0d740d081a714da29e45298a3d143a24bc2b48c1b0f5d03360608063019a2d9458980bd194a04ec45940cd80be03da04bc097019903de07b8195019e18f4060806302ca060c17b953913fa47ec1828027194a2fec1d783ab1156139434e8af322d614ca07bc195019e18f406080f700c605940c182f72a7227e44f18bfb026a009c5118a35145207843388a1f033e225c08d8358833f28cc51a84250752107451d871f0de242bc3a9875108c2024435b819d800a3a8a0cac0c102ca06545fd41838182018c0b28bfb162a017c51c84e50329059642d8d151a2202f42af8373133607048c54135804e030406780f7030604d442d8165032b329445941838c7a29cc56d8adf15ba018c9d68ad113f219c44868ad90422275a0b2c1df0c7a499209ac0cf0c7a03040138bfb017a039c2af8d11152e2b7c5b2837300be28e40e08b8c81ef1b84094802701ee030406786970c2a1a7c1ef8029003a081c21286e5075e0ea4011841d07560d0407388ab116645ac2bf808702ae054c0a1814d026a05947b98f711efa39046e091a082cb0ea41d183ab00d6059485390b51e3243448378e9b0072468405281cf009e4c2a0b2c3a9075605947898f151e3e3bd47858e2708664684352844502ba49ac4aa416587520eac9d790ad20d2428c66c8e94826b)) (q (ReplayFast.packedGroup 6 0x6240268439074e11840028fc9239623147d08fb5018e03cca2d81431dea4cd425140b5813a02d42ae8fd4816b065404e8189009a0fa41d38fd5035e3f4c079842d1f6a06d4036823100624cc44ae895512be240c46680670bba073c5d581f1116a094405a807500763bd20dacfc9036700fcaba41958122027472b81b3006202740c483e903764f546b08fd5032a06d49ac8fc8832b0074355919f0eaa117caec81951822189c3729333192631fa0dac01d233e13dc23080f3036a5b1c13081b8837706cc0c4809d1faa4d6404e8fc90aba10ac04e8fd7006210e41f483a708c203cc0da96c71fa213e40dc82511f6a01b40e786a7268e4b845c48963264106e603a8077007604a45378ef4836b55d400b803b276e4a84b1041b3813a06be7ea91b91f41069e1b9888b2831069642485d2834712741e341a184aa093a0cfd5b10945065600e86ab08be30f499e419182b205e482584a2831b13d40b284f2831302747e54183855a0abc45a41678a224a320b2c7bd254d043e21986a5039e46844ae8955122e24ec08788b482b742a40028e9c81930f9426740c782ae472a001c0c90006031a09dc6c7172d04de173805910b104ce00e92b12d0a2152086c40128cd042e22683f507ae594c1ea40f7acb6039e86b80db846608c481840d1990e32143228bee81830e7445940bd82ae58ba04bc4070635018e1f783e522310176219963080534ecc8da81c2804f084c379891c804717847d0401d97ee0304013805d012e007405e80e70abe2a5c1458acb0e221db40bd80230b4e036a011c01d0182025c2af80bd00ba009c54b828b15961c443b48c810ed9007602e80c1004e0ea41d580230c7a0074254840918d60a7c1458af31572228c54f8d93161d0076011805d04660eac1d780230c7a03043af863310b6025c02e800f004e107454b8a8b003a29f414c8a6901a22a142398063035a00a444684e909ba04341c88a810a364012068c3ab075e18f43af8633151622842378a950c9a29fa031c02700ba008c00e8a7d053229a41d583af0c7a03043af86331516216c04b800f083a2a1423981ad005222340f584e915120e442ec8da6805329f454b863d07522a5410283030c821f6454489f329e20a8449581db057629ca00ec02707560ebc31e80c10ebe18cc5458a9710b6025c1d48029003a107445388a3150a11cc54a864115124724a7882a1150229cc100851b05fa12441a08a3c8047009c03180231516009c02e80c1153e29b41478ca514f9008e013806300ba030401180d109521d6c0138ca514fa09ec1478a6c81a3008c060805d003a1d9c04c808f0496398a011c0270182017404b8063152e03442bf801d00461074042810b0ebe1d9c23983df02660a04541809901ee092c80540f78a9603dc54c889514f904ce01193e707520174093809701821cac04c9013202a1a8cb0988c50205049e04c8fe2821710740118085004e030402e809700c62a5c06883a9095200143ad87e7021629f444a8a99024e04cc9f3809d009504ce04e90f6824f151c2a582811505042e54b885b035a03dc0d68a97152a1e7418187d713f626a404e859481ef151c1408a830a962a644469329152a467453c40d190b60eb41d58a851142229c4498a9514fa2a643ce828f06061fc41af87d714da27c4507951f286a151c377827b273a130454185b7000a02743e383a9075643ac6ee861d095e230a031c05d01820a7c14580d100c603dc54f8afd114e2cea07bcabf114e2ada031c0c100ba0a2c0688127052e0a7c42d8023083a042c0438ac3156e225445180f7159a2b243ce953913e2283c1b0809d14aa018c2a3854b05022af2031c28b10b61cac1d783ab29561bbc3518633011e018c3b392431d6d042e42d80c1003a2a7c57e8aa9112a228c5ae8b590f3a54e44f88a0f06c22984099951302162baa099c5470a960a04597412795962a7c5ad40d181a2030402e829f160622545b488a7168a04cc4518b65060a0a5c42d87dd13e2283c09341338a8e15442a58a6705022cd2093caaf1606544c1958af081a3017414f885b012e030420e8127112622544468af916021e74a9c89f113e627ec4d889a901a2118423981330a362bd426f8a9c8267017404c859681a326dc145829f143220e439583a901a204cc0318af30d062bec36294db139e110c96589d5036e1fd428b881a824f017414f8ca5024e04ccae2805d053e329409b84e5153904de652805d053e018c579413387520eac2048712824f16dc02e829f083a22b423984e915390436211841d0b6214f445684dd08e503de04b805d01820ea406887670132023c00e8023083a3b7c8098925010903460f980cd800a038a04bc05d0182009c1d483ab0d6e025c42d87610eca12a42048c6b053e0a5c58a8af31546225445186df16322c4c58687f10f3a4e2ca9d40978d6e030401380bd01ce2a5c14b828b155e2b2c19d86df153e2b7c5a98b5b05f2079c3d686450b8204342f2405d8182009c211841d00ba025c3b28759017a039c2af817b152e018c02f8b15147211bc18984d3247606d42ba409780ba0304013842507520eac04b80cd01a202f40738b15081219dc341868d0c7a2d6c5a986eb16ca084419d879f15be079c8a140d1804e030402e80cd012e0ebc1d483ab0ec21d5c2048633161e034486290b30c36) (q (ReplayFast.packedGroup 6 0x1cf486083751e2d06ae2c580d9226a43241c384f901b2382486582611e7e04c4ae182ff131e173c8bc86ed0dce49844188f99028606ac1978bba8747162c42d90a521fa1cf41c3883b07450f1e1ff9498876757ac04a8fdd076635a46b3817a87670e9406c8ffd1fea10c427c8fcd075a3eea1c6c12929a50c46b288851100a079204ac09d01290c1e0488e5682f705840ab826127e2305204ac55d2bd6216c06c85bf076602540bd809b0856036405a8fd7060e1e8c1ef81d282f7161c42d90af107633dc1308602812b161c42d809507da20ec67b83a310ae05ec908837f06222f841c68199016a0ffc1f78cd0812b161c42d8095107633dca90852119390eceaf580d90e764e421bac13106e9025675980951fcd0c1e22c8055107610ec2c38975060e1c0c4b782630c2a48042ad83dc875f0944301439b84ce0e6a1d6c06d0e7a111c3538267063a0772183c45900aa1cec2c38447107625f44ba8703134225bc30a81dd07ba106418343aba186023c762439b8d4e0e6c4f543a981223a721d1ccf702f632da1bac4f906e90e6e4ef8700872312ec1ea42a3854656641ee438d90ae214416c877f0fd9078620f81e0870b107cb374269a4e609a20c4c43103110ba621682e886f7110c37e419182ea06421b0c25506c106161ff8184859f110c16742bf80d60afa0b2c7d102c90de62db961483c7079c3af845f0e22078c044437588622e821b5c5e914290da6036953085eb113417a43658072466a012c3ff00490d863998910830b518c0c2435f8e6232f2167c3a7059d0afe1d282be85630ffc158435d90e6250a1adc06907b50d661f8969a86af3eb42e5434f816a3faa1a5c7cd100a1e64240847f09e106be0d7834b069e47947fb415d86ae3ab47f0815d1f110d5e08e8e5902be390a0d7c1af2a923ffa1a7c58b0b063fd21a5c5930b1e161c800433dad8e1624b02433babc64292199d36327560bca06cd1b901b103b6076802a862330d41888cf910fe32ea188c87910ee21c465c42dda55e31a462b42c386fe04ca0eacbc717ae2f245ea40ff808202ac0ea80fe855f308cb268cf910c632e2151c7d12b550a0e14186f8842b0a8c10a8661058508565e98657179d077e660834f197e08544388cc6835f453c0ef40d981b20abc0d795eb24f242ca157c55d25a20abca3d956306310abe0d782af205a06bcaf595e8855f06bc15795eb06010abe0d995eb2b660154925826125a2115c0d786ab06660c4415786e72c76021c04283050e1a0b740788c9e862356cc13092d108ae08f4284831086671adc02d8df90cba38046cf83f1063d0ca600b957481f7027407d41af8aba06ba09ac09d026906beaf586b70652027404d81ae866302740488e6c86530ca4196c09b2bd602d2188d635062218bcada832b90621e62194c32903661aac22d81e509ee51ec865809d013657acaba94d3002e04a419586f91f9e3f2477a858d05ed0cae1ef89ee865357ac16994d3028655d400b8261123e57aca3d86ab08ae4b4418c82af0dce1bac39588250a2612041ee86150e1a4ceca3889c32c790c6622b86ab0eaa18acb37417782ee213c2bb4309861230ba188c05508ae4cec8c7870d2b710c2eb2d8fd2861331644318c5a860f12b42aa430594d60212181c32706a50bfe21882fe83b307641ee42ffa52626540c442bb891a14da06cd1b92bd60aec17f81b30aba0c0c04c83c918d60a8481690c520da43048528031039e10c402680d9266e09444af8075119a00ec03380f91e2d036681690c52182036485243039f4e3fe47fa8fcd1fba31c47dd42ffabd60bfa180c2cb1a0d0bfe1e482d285f3160c27c82f7891a00dc12042e98b1a1d3423442bb859a0f24af594d32aea432c130855d0252050c00b803f05a61d5435586e70b9e0ba478b90c11eea429427e82ba85d30b4422f808502b202642518ef91fea045c7ee42d3813602d2168c0991cb90b3604882cc836b10ac1f09231036a0e742c686f8859b57ac165c08f011a3f32164c08f20d90b1e90290c0858b023c816416184c2543a08ec16102390af66a18d410f310aee246875528364c6c40785cf0a6d0ace3c7877f09550abeac9878d0a261e0c30742ad8e46484c13b42ab8bde0792152c2312069036621880d885472ec45d6865317650a86b2d90c5046240b214fc2e723e2484a134c26921bd0a7685580051d3d0a6624b83c2852f1254a574291a8c2258a12ec6af04b90a2e09684fd03f908de0808236850f20b4142c39d26590a0e2c390a885031ac4419427d893655ca137c14d056509a63a1873721c9097e35081f0834b116c0d2423d88b608f212ec50b03c9093628692d2847b142c35981e4846b0974610422585e20bac0bf925c83f71ab40fd421b8a02085e22e81e4842720bc24f421182624c5a107c06b27ad08360fb8512803b00744a64207803a325a075c01d01d5081600e848284030074aec41fb803a4d220fcc01d0e3107de00e87fc83e30074a0a41ef803a47aa0f5c01d2329079e00e870e83cb0074214402b803a00aa0f1c37f03c315bc09941df8b1e40220e0d33101b225543259026837f10bc3a19172821f00e408741bb84da0e6a0dcc265037906d61f093ae8027004c20b94fd03dd065624683a51322255c4b4852d25261a849e44189891a149a05ac091013a395c05a86b7013a) (ReplayFast.packedGroup 6 0x3f6214ec5d905750a1e35182be850b17643518b8a84734c4c837423787320e5417940ed87ae184c0764227807208da0b2c3a70529012e1a395d2808b011402580be8187012c02280ce817f431cb1f905f019d011606180cd017e012c37c82d3008a04da061c0cd2396055c05f804b019a1be417583012396011485983a70882516c0a18f17218210d40618fcc808b05941fb804506e9030e0618f7482e71a9483440c38186572a066c0bf009603340b980050423026c7e441a380f61d0c0709561053905ce02580bf019a04de04d8306819b42940028300817f417c05f40c19d3e438483992d7020502fe175804b0df2016c0668137017e030485340bf82e602fa060c39d029a16ec060413785d6012c37c80cd0b7602fc217843b00b613e42c0814d073a36840d1813728e20e7c06a93411ee21d2cb04806b167a4f9209bc5bb073a36840a6805b07be0fcc8558489265a1fec09b9471231e0e7c92641a3873a053405f858109f216ec21d800507de07440e3833102b246844aa895912de25e42ac822f10721d0c2448134819b02fc06681730422429a0b9c00504225aea066c5bb073a36840a680bf00b616040b99471073e033406a93411e263dc4070812f178505ce0e883a5017e160427c839d029a03f42dd842f087605cc2448839038e05642ac899d12ae4e0c8d0901e82e710243068f3b199d03f606487ea817f417c8528005029a0e740e8945901ea02fc1ef833b071e05ca05fd02d1d320124224803308660e948d0895512be233403382a1050e02fc86040c1a90203f40604173873a4cb43f390a5006610cc81689ad0bce089c48d906c81c709c44aa40bf89f202fa066c101091502fe138906c809702fc0718f8b013a02fc071804b013a03340a780e3017e43fc974828702e5038e04e80e281fb20b41e084a105aa491455381a281c70014071800501fa0c0211bc5e12c5a4eca014c6a300510866243880f2c3a4eca07ec00501fa03341438005019a02fc92f803d069503f60478ecc819b02fc07e8f8b01fa03320c6c3df045d03f604e80bf01fa06340e8804a831b063405f80fd21ea0bac81e8173009608ac12c843509f243fc83e823721d6116499d80552c764e4c87e821926ba111c5468294846f03547c2806b1bbe378411b90fd268205341cf4237886a13e41d38441050a4ffa0c6c0bf01fa51ca0b9c23f0c1a063207ec005058e001418082eb086600141d2834904723b34743806d04aa197c76382371d6e349c27c828501fa05cc76542378d4a01b401984f908660e9422083e52aae4e0c4aa8963272e4cbca278487046e38b211cc349007a0bac2198005074a0e5c16440fd8c56115c0eb83ff01fa1f9c158839100b21a5411c85fd06650e5e22484f90d4a09549c1826511a24b84004807f02c64a0c8b343498866001405f83491d9a39cc019822b0bc20e5c743828512350e5e739822b047e1834763874518bd0d26175844909f20b141a482c886970a8411f860d1e76317c3a2946e8693178401c8433074a0ea21a3c8b306e622a20c6d0f9207a1d141a44065899231540328b98817f027405f404587ee01141e283c30c0e063205fc0bf20be4a92108c5b502a20e74060860529010636ad995050319068e9948352817f417c05f40c18b6a20b4060418d88b20154a4c96192c8e130c26485c50696063205fc211017e1d14af040bf84220bac04c8fff1ff208cc1d98ff52a8e068c24e85ad27ea472c48f91b325723be462a8c49072e2e0405f834718310ece7fc8435076623147d343b3846600c42ed8fd91f750e5e2698c4f0a9615346368bdb06fe533a1a4c5db28f90cbe38b83dc84230bac1cb905f07f23d9424389db0bf6173c1a490552afe0cbc1d982110602059601f950502c9084682c914904b208421d9d1371bf205940478ec2875714e48e54397a4c60bac82f891f04a210147b2848713b617ec2f585cf2afe415418080991f4e3fd41cb82111ff90e5e018822b086a13e424b848708be0eac1cb8f411e5e0af41d3844113fe098c78786a525110eae1a78fbb074e11041d4c06d0d4a577c49e4397806204c407c9317132e264c48188d713c1084621a84f9088e46144e691a5072e3c141088fa6872f1ccc115803100260ea2199c5bb18521e641cb8332850b203c14243a9a30a4ee4ae489ca872f0e5c42388b086eb276c7b2961906ab171497a42eb85d60dd41aa83a900f6417c0ad43a387f2074a1c5d301294612aa07ec3ff01fa12fc96d432f892e0d241fc862b08ae0e2c02c8c29098e580411d82d7065e4a34b658384871f203c996437585d60d5404d8fd086ab0274175416588b20fe47b289db00aa0f64314949902ca13242fd862d23760e3c1a5c1f7098622a4401834b03c90cbe20287e712924bec3158457002e1f4425d86952ce65a0496742eb85d643dc00283aa85d7417c94f90c28357272c4ac91a882f74e14169409590b60364af58095035643dc89e8ff721861cf41c3817b1fee06bc2df912f196e432c1308f3902622f0c0a183452b421bb42e782fe8357026caf5817b03550626096818926e64ce20d5d5eb012a03648078ff720023f841f7923f21963bea04ad5eb012a05ee41a835502f61f2c42d82df05d61f341d081de812b57ac42d85bf0766162c04a80d9074606ac41d8447219609843018cf7168e)))) (q (q (ReplayFast.packedGroup 6 0x1947fc433380ca4512198c06520d90cbe0329090865b0194845432580ca41f2183c06521250c0e0328fba85d3019474342d380ca425a158c065223d0aae032911885330194824429780ca42ca142c06520590a0e0328fa684d70194827426980ca38b2132c0651d95097e0328ec4848b0194763423580ca39ca117c0651d8508960328d268423019475b41d980ca3b220dfc0651d9906d60328e98834715049088cd2833b17641d286a3086646a44ae89550af624ec79e84f72045065e22a850103c906166a9857282f71d949a7841f287105ce13586fe82df08c42ed8067119619aa0adc5f9046901c627f8070829312340cb41378d92418c1de4135920a302a091d02b0bb642e207dc75b008903ce27c83ac813b0c0c13582652141019604e8064819f234c96540b584e2263a04dd5af131e570a048c955252501c60b180ee80cb01942308071012204dc2ae8004812301c404d809100ca00cc1f783b108c2053c98292e904a257ac00280cf06620f9c2f082b1258d026e04d807100ca118402d80f3026e02d46b0800501b2048a079c0710122118403283ef0762248c0a79573260a4904974848704a2203c198945512ba15ecaf580cf1aa223ec12f819c80e301941f7846100e2026c09b80f3016a00148c7815901f6128c0bc93a9067a3f4477a84f9071a0bda07dd5b121963bd2076c45d00aa12f49b6832f240101c6038806508c20244b0d8e9a80e301941f7842b07620e942308071012257ac002816f019e056c1f384f9045e25dc9c18e8080e301941f783b108c20244af58005019e168c07680fb066601c40ce845b2386389c997895512c2513c2568d8d036a3902038c03307de1a8c0388e27057e030c72040718e621a8c21583a50076052491480711c82094403584fd28ca4f944e389551aa2146c1db40ed88c2001404883ef0856268c25e8e4102e6558c09a91a90bb225744ac857b12f203b437c832102b256c41ed41738122118400289a31c8213f403583ef00b6067418386a30e620afc1428e27026a02b622a8365015905be230843f0876056a0b5cf3b081d04867ce85dd1ecd03c60e7835881d7015422c918f060a03c40ec80ea81db1d0c40a82e908261b22066c4fd04e1030e09c816f0a1a416c090406580ca11840b990a701da0364856842f019a117c0b590a907ce10ec04d8fc9029e497c06a930525d2005c7b882512052021c27f906904c61a944e881cf2bea42ac9708915122e030c1d3899f12fa0a0c85194ff08d105ae066817300ca429c491821081db01940b990a701da00f492f821081db03340b990af087a01948539029006203b4851832d074e0134856809b085e46cc05a8f13124603548548f71014a13fc977906881db05cc8148031019a42bc03290a71b62016c04d918f1f9205ac49193051ee242a412895eb215a05ec855823101d905ee2d7814f00aa1164b1d82450c5a1bda012c025030905ce01f817324be05ea0b9c06520be03ca057c0af02e5063603481cf04ae4b5c01a935682ff1a9c1eb4175811a3eba057c1450a0e02bc22a84bd0b3255aca26925b27364e520b9c455097a1404112832501fa06140f2923706fe327c0bf82ed2ad1059e018802f1e05048e22c850104260c9407e825d03ca4d340be829710a503f62cc94f681db176c39886a3085e06fc0098083138d038617695fe80cb10b42308065019a038406c82d301fa428c85683a70872026c05a80d51ee201ac27e80ed2b2e41a413186a512e624640e895f5205103b606a8f7100d6118406c90ad21520f9c0b940e1819a0194216846101da03f485190af074e10e404d80b501aa3dc403584fd065a038485686a3036e0d7ca2f896313aa15fc85495a92b2e05d425682632bee15da076c06505a503361f0947080cb01940b380cd01da063485440edaac242ac1f9846101b242b40d1822f12ea25bc10884f90b0210ec23080d9215a068c6d8805b01aa4d04a7d8f7101da048c78940cd82ce0194066818da96a0842066c211215213e42c090af08b20154230805b01aa4cec8c7963b1ee205c4af580e1215a03b43518f1313b2052441d86f9019a0e7c3b58c8f0489059ea38806588c2016c1f095b300ca03648dd83f7293212ec82f89db06ea17cc3038167071d03b621d818c80cb0e8c076839b00aa4a84076851508c20cf414c82690ed6011442d85bf07ee5864a4c89db1eca3344ac08064853300fc22c95b300b60fdc14c82ab13b503b622c8055007e470c06a83f701d90f9e230872b0e8e01121f0d05f026d0f6e8e18e26860f10fc18343d784da07721cdc3f707350f5661482aa869720241a542ab8c020aaa1e6d33f25b10a661fb829887930fdca59965325e10aae9a682aa85a7417c16943c1897a168427543b3abae4dcc9b0439b871e52620c6c581231e0564825855711da12b44bd818d29310e5e7c195571f110e3e22c8055097e12f4182436587fe30a21a5c80b03c9065e052803709fa04b417f9293022e065c8eb4349886217849d9834712ba1064ae640c390b61d6c0614347886251749d9433b845a176c01a92fd2ace45020b9c17328bd0cce21c946a860f10f475143039d1a099c77042f38d9614141814273913a09ca175c5e106c90b5641d839a85931dc406c876e856f08b415b42c78efa1e24255947685631a9474042a18bc2) (q (ReplayFast.packedGroup 6 0x558c2d184cb0a7e179e04782968a7f10cc1d2844507ca4cbc4aa8961208612b46c6808f06fe13f413883308997023c02d8489090a0a021a3c815068d09ae41f853e81ef179c07b808f1e3503de2f3826b01ee17bc2fc85fb011e114478e85b9235217642f2847712ba256c37c872b0af6469440a836d081e04a426545fb811e16ea2fcc08f1e31179e2f3826b01ee17ec2fe85f908a216e4923847307be023c997895d0af610cc86b86f90bb2165c35290708bfb023c86645fb84d659a42f385f9811e05ba2f3c26b01ee17bc2fc848d08a2179c50285b908e60f7c997895b234a0efc85845e7811e023427c844908660e947e991a90bce25522fcc4510ad216e4b4b847307be023c2f9d0cf216a41bc21981c1118a40ba2f7d2f904d5175694585fd0d2915a6047835d811a3f3a135c26b065f023c20c426b8ad2023c07b826b09120d942ea833084d703dc2248433074a01a424480fb091a13e437c88150b06106c352833082c7058cad8407183a211241cd832f00e209aa091c08d07dd03de04780f706ba048c78a96970b77023477a416f811a3f42091c45100924be42d585bb2d2e053c92b925f2872491c98292e921720f7c0ff872b0df20944815823f024608c41758dfb175a314405d887302dd16eea668505811a3f2a1aec0f700b6121414b8457059616bc0a3925f002e4e4c1b283f10b75043e1f8808d067903de087845107ca145401980490a0a4be42d590d723521764046895d12be3f442bd88bb119a053c92b925f28724c1497481ff0e560944a4680f702d64b1c62880670cd61fcc1ae450588a20f94222805b086600cc03d85ef0b66053cb33925724be50e498292e9003607fc39582511e764b1c1dc86a112ba25540f2857b12c214140b5853b101e18542a285cd196220fa2f7c08d08a2111402d8433074a358497c85ab1fa6051c8d484a312aa13fc2f3c2711f69163e2d584512b0e4fdc2c781f70bcd043e04683ef029e16bc1f28445009217bc974810e8bdf053c2f5d58724be01dc00c833927d9179e358883e8bcb16dc92345e389fa5b32140c5a3029e0a040f841fd931e07f22efc6a504e2271c36441478b1e051c14040cd86060334251427787f60164a3384570eba18ac97d95632cca1334b0090bf04ee04cc39040fda5ba03f428081e68baf26549d045d58d4a10c41d285d9252625744aa857b141a469c1f945d3811e434a2e5c08f215d172604790368b8f023c245429f81b211442a186ab0bee174c14f81328b87036422885430d561c7c909958e8b83023c86844c1827201dc94180190b6613022dfc72b0e92011207dc85b01f5043e1d2837f0662043c14245bbaa120e94024808f058a0fcc1bf83310892043a238c81510310f6620184510eba11c431583d88b6b176c3a08a928b5b176c1188257230d165e40a87410d9116560478fd68b27023c7e8458f8a0e07922c6c0d908a21aac2b081e48b131ee42e2860e8b0f19c42a8420d841a0792173c5d310aa0e1417391f08b03079c2b9433b84aa0cea2bcc5db04ae4a720e0c6a50bb200e412b81cf03824b1a2bad2552741145e7e58fa11fa6145c7e44571a766257448b88cf066115bea5d94c3021507a67ce942d1f1d000e09886a30e5e20549d08997132615ec46b8df30d9207a40014569811e0fca2b1c08f21b1157e0478f128ab7023c8544559811e02fa275c08f09210d9e2ed80310462246a0b7c03102dd043e12b810e804f0d9c013440b886613aa1fac0391be10bae21982ea831313f40c440138816004a17ad59d05e90f661fa83d8870b109c1c241678066059a2aad19901b1154eb2280d88aa345f406c45438eb203620cac4310329043e035810e804f1f1c013436b86d6464229bc1f7106d0d6e21a835a8a6b023c7ea44eb874a112c03486a309d514ce0478fce8a5f023c7e9452984b21af2009c0070025149e047902e8a3b4954a834355889a0fd4a5d8473078a0d54a1e4517809e13d6218931089d754349d9440d8a5e103429444e188a2036226cc2510ccd0f6622683d9287a005ca5d43b58bb210cc4e48957076a3cf226ac5b1294d0ed61da84d3901e4f42268c59b194106ee225872d04ae06ea014c7330051133e0478ef48997094403b44c7811e3f221d5c3ab1ec913069f683390a9d0c0614292d7066106160c28574838f16cc7c68d530452071a032c06506010b1603282c48597019416544bf80ca568215ec06505790b4603282d0813f019404f44b980ca380225bc0651bf912d60328ffc8957019470544a980ca35a2250c0651a51127e03285948937019484a449580ca44ea249c0651ff5124603290a489170194864448980ca4302242c0651b79120e0328df889030194898447d80ca44da23dc065225d11a6032913e88cf01947fb446580ca43ea231c06521d5118603290f488ab019487b443f80ca43fa21ec06521f110ee0328fdc88730194754442f80ca3c9a216c0651e1d10ae0328f388853019479f442580ca3cda211c0651e8110760328ef88833019478b441780ca43f2209c06522790fce03290c287df01947e643ed80ca3e521f4c0651ffd0f9e0328ff487c301947c243db80ca3bba1ebc0651ed90ef60328e46875b01947cc43a380ca3d8a1cfc0651f250e6e0328f90871b01947cd437f80ca3dd21b2c06521890d7e0329138867b) (ReplayFast.packedGroup 6 0x4548e183ee822b062c16540cf811e033c20c8115050a00f412d81e9028605341bf83ef09fa0294a0488f12aea02fc1ad83a5123e12420f4d2e90509045620c811529a605340914115817e033c19888cf12260b2c4ac905f092202b62f09292814310c4ac5401583d2132c21883a500d2023c267844b009200cc05691c308321234050837f09fa029419886a712e623c448c80152c0e045412483008143268c09c9577052e4d44050931d050a073c19840ad83a2133c04781e9017e1a8c26580490896016c21883a500d20a14275837f09fa102c4b5848d12b210648d480ad234113ae14283a5245255dc20c80a1031b063419844cf811e07a40e2848a83d3132c0e287272d2e101c04780c30e4e0f7cb3c81e9099e57ac3b48f7f073a3232267d1c31e4107a6061872707be59e426795eb23863c7c997895512c207a4646839d0ed1133e225872707be470c21883a500d21a8c26784fd057e25ac4ac91a91e39133e0618f732a5e3dea265d05f0995033e0e285c680ff112c067807e899713ac0e296790e4e5a5c20380c3011e57ac0f98f7109fa42bc21a806921464f8485544c18272493cabb40c987f64bc2056c0c9015a0d9225ccef500863f22257c4f92891129e2c882ae8407162c101449f891a4a4c4ca840c893b1dac02241dd8e5e07720cbd2f113de59640cb440f8d461cb461543ed8c3620ec2c18cf0852356341f1829087b74e9446a43b787ce0e8e04c8488850304c41404371a0be119214cc3a3053213f41b8430f888e0a5214ec49d2ae5071605b905f03890836352827127f907160e280b71f020b2a0e2c0b725ee023405b82cb021a100422894f31eca125c14e84a30a6613f41878fd120220714106900c838b1adc40a8749038a06847df430f816e0b2c08690b1016e0b2c021829d09461004a798533023a0c3c4c78f65092e121c22883bf041a14d2187d1792096133a173d5db27410836355854304c20834a0d429da0f202da140c12d07b5060e2a181f282c7269424f41418a3e37ea07bd15120ba2eac84e40cd894e050205bd45b016e03648b780f7016e058c06680b701b2023404785530b723bd2066c0b701b245bc05b80cd0306023404785510aa6128c1ef857f275e3f3a0c1c0cd006602dc06c84510a861aac0f284f70a22023404785510aa61794acd83df080e15fc17386e51f9e203c2468772819b033405b416381b203d62cf8552819b5a5406c40b7819a02dc232845103e601eca9a94ee816f033405b80f7011e016c07a81632612281485590a70df2205483490a7086a0d9c089c8c5205103d62d1845b053902de066855f019a156c089816301ea033414096970bca44440c1808f20d2428c37c90a70d4a0e9c40a8435141a0d9c4e39029016e1b3a140c11302c603d40669697260a0944a01802f009213040c1808f20d2428c8148f71074e176c11880a506d1060e04790aa82c703342754113819a03da087c45107d903de04684c681eb03d4066966909d503d606692f9011a10ea066c0cd02c6044c07b80cd0306043c2d3845100660a04b4b808f21a242ec246932f12aa256c4b088d9208612b46c68f7d014a04bcad880c502b203d496042818b4e1144280925b2cf2003c1404183819a0cca089c0cd0226058e0478f1e82270c3c07b80cd0666158c2248a0500660e9402486ef00d25a5c190840f0b821234218932f02c625744aa890312c2060c50683b7011e42ec6e886f91efa410c29d8819250604e425786170fe6204c01e807712da40d412881130d51103e02483b7011e4c1412884510b7211dca01800f00660e946e990350b1e046c1188f7d014a0da483a43ed8b56051a1dbc08f21bd0cce046853486430fc41f2912a861f4be407b4177811a3f5207bc559019b05dc07b830f019a0c842199679140a003c0478d3b1e3a1be414091a90bb217e44ae857b2c1e165a190c5fd02ed0c3e06685fa82ef033419740fd8866175c1db40cd819a17bc07b80fd02ee5a5c2cf830f011e46a42ec895d0af659e4501872b0df22054a23840e861f116c087932f12aa256c4b091a51406023c246843321721be48218815095a36342f18f7a82ef5a5c2cf845b02ee023c1f8805b0be60a76280925b050105deb3c800f011e433c6e68280821f0f7c39340fd81ee03342f7807b01fa043c02bc3fb13de015c978862f08b630a425e859f2a1608f4007870b0e0a15dcab58389246e1e6408284ed0f6a13ca087c43302ee4cbc4ae857b021e023c2ec8a030df2093640a87410b2e1aec207417787e20f940468ff081fb05dc07e856882ef167c22d810f011e46a44aa8961011a3f3c7e58501208612b42c094d4821f023429740cd8bde03dc22d84cb019a12f44dd810f0b46268c0bb824d061e023c1bf84fd025e56c414e8159102a0c8437c430fa65e256c8d2848d08660fb427e812f2b6214b40ac881506420cca126c9a30b4612f428a83df07e230a44f784b907da4fac9b184fd025e13b42798c1d10421fa4187833326ca205479d82ba821f12f4087808d067a093425184fd025e56c414e8159102a0c841f440cd81ee17bc2658c6b019a168c2f3845b0a7d0336997895512c2023421983a5069e0cf42229043095a0334126c433265e25742bd85d9049a0fa42cb86a50605132e26582ca8bdf17bc2fed30901ed17be07b82cb08b6))) (q (ReplayFast.packedGroup 6 0x836a84820880ff023c038820929e617c4034c209038a473403485cb00fe0824a018069038a172203fc20900e24c14128814f0126071435b807f0e564a040cec5e10b66495c61f89dd04323e3203fc20900e2053c2d9847708f2107c4ee8f8d09be08240a78071260a16cc1a181ca80d30824038930504a2053c2d9844901261a8c03f819d00d21cac23b84792b760f7c40788fa80d3024c2f08433074a01a41069400833b023c03880690412053c049844900fe067421983a52d2e1a8c024930504a2497c01694030b66151c0e281031c0a101c37c902b0e5630fc41d83e52802068c24381c680ff023c038807b2d2e0124104925f0032053c8e693050b66151c04981c50df2428c41d872f081e42ac2038c3f1f1a0ce49f696610a4201fa106c4870d9a46d49d9405d80ba46d49cb420980e20924b4b82090126071400a808f21a642d437c88c520be40bcb5c820d214d092604680150a6508260388209047317b400a808f219d08260e280150ba602340388093002a09240478fcf2d2e08e4104424980e20fac9d88209802a023c85a40718596023c03882490a8e024c0e284910916082401f90550d4620ec397938506ca0dec14b4249811e01c40248249024a024c0e283a509160dfc92f80a5007a06341424071802a01c482f846080e30494124801500e2024a124c08f0272005424485af0bd5082604981c50d6e0054248849d20aa12220bac433006e05d20e3c09308660e942248069262a4e5c2a4950c82eb56342ec83e3278104960ba808f024a500c2dd4125865e023c0ba81c51e023c84a7981251e2505de3b3926882eb00542fc4125812610cca668f15009e4c4478e85ed0df21364106411b841253cc414876521aa531423b841f2cda4f74ac984dd00950426a3688230db64adc41f89dc812704242ae80928213023404780151f9e57ac049c0150b82024ca6681748127024c04790ba8127024c018804902ea16aca7981c5088a023c87290ad07ca092486c8177083e02347ea943b090e042486f811b077504260ba930504a2497c00c814f1f1a07148728093080e17b437c81c7067220ec0928cad177e3df4084910920e905de0ba94f3215a071487285ab012605dca9a84730e56101ca0890de82ab05548fc424982ea071406f817682eb0b342ac4093812646e40ba418585120e220bdc2f5089a0fec614417582ea00542e04175a8060cca05bc83f0a79024e04982c5002a02dc82e81c502ea037e280859f089e1c9cb3c814f2ae6134426284df04e6061205bc44f002a167c05b9679001e149c280814f24b64a1a05bc08f011a3e82049c2c50126023c81a4093816e53cc05b8015205e037c2dc8092816f005405b85268127024c7d440b7816e1724046808f1f4240c4b4b9691029e40ac081817b203e123c37c4209880e30b20e0c59f29264a04aa1417f9e263c5427a8f0082e714749d040cf84a62ee200ac08d00290306285880303c901f63c986b507110056067807d002a470cb4b80c12bd605cc0bf905f0382449479a90f107e24cbc4aa95af2119070602491c3011e3c7c14890ac82ff05cc067969720be1cb435188c5029a01dc0478251259241a481481bb214505ceaf580cf2d2e0714462905f0b9610c41f8808f21ca42f481b81c120ed037e2008208818301f404795eb01be05cc21a80cf2d2e00540e2806900f642e487090d7074e111435184f912e6246446281032be603020b9d5eb01be033c2f686f9102a16e42038473086e38143959697002a07140b990db216e41c40bf84fd1ef24a0c09c803f007a01dc854903104a208361f283f482ff0e9c21a817e82e7033c0e285ed0df220542dc840708e610dc702872b086a5a5c8e1801509f205cc85e9077074e05fea23820c82e71be42c184f92c12205421a806910760924506841b02fe0c04785848d20d1037e0679697002a071486f8e050bda439486c90bb0e561be427c83a720be41d4856843102fd01f60e280cf00fa05cc136844d01be00fc2b740df86f2131c067826d06b6037c21a808f022a20549d886f8875f3f24a978fca84db09b41bc808f07d63f2a1bcc07d0a5d09b603e852f06b6037c0478fcb26263ed20b9c0df00fa0d6c06783df08020fec1368fc91fb605cc7f1426d8a5e112c034851912c622140478fca81bf023c7ea808f00fa0d6c0e280cf00f6037c1fd8fd306f20fc47da827b04da46e411f8fa104622ffa1bcc0cf06f211341fd86f900b601f41ad844b038a3f2425c803f078a0f0c24b83c902160f547e884ad094604742c1855681bf023c7e5808f00fa0d6c0e280cf1fa60fac30d80df2372145a06fcfd3007e10041e280df29ce08fc7d08231187501f6047807d019e101c205407d918a033c203807d0b9e276c1d7808f1f4217847e443af875e14d203ec3af0a6a0d6c06785ed2162205422584351f2e271c4b7897100f90ebe46280cf080e0d6c22581c500f65534a0e8763011e132c13685ed2b1206ac3538fc91fa23e8413d86f91f9610c427c81cf10760f9497083af1935132e0478fb48817524c7e8435b838a16520d5c3a5074e3f6a08ac1ab02290c7625e810a8603263c4e39507150e0efa124cb4924222d0a0eec43509fa4e1c145407d895e01f40ee41e98e7a571a0eec6a303b905fe22580690d4e0c740bf41158bb23cf2067c08f019e) (q (ReplayFast.packedGroup 6 0xf944e393f5066614f40cb8083075d04762d5840708e61134227811d0b5600e4351852d06b6141c1f293051c0a09443959616823b16ac2f08433074a1a8c2868437083e113c22681550a5a0d6c1e2856307ca572c8d0855712ba13542a7857b023914b621983a50d461ccc01496250386121c1f289c727ea0f1c04185488a1b101c2d584728853165cb1283e507831474b4b83b38132112a1d6c281238614321c5c2c52c4a040a1afccf908de339a15dc12f05750ac63c994c081e710c41d280f285330f94b1240118e725042005c4350022002cb20417b8a0e4c5c1e2415b8aea37ca057c55d038d01ee0328023087602bc03d84f90b0a111c04d95c32746263c1ef83e512de53ec196407b80420264b0f83f280c7005c0a180728047008c04c848a804710ec06c800500c9008628a843b004600840ad807b04d20094132806311ce126412f83df07e2558c1af407b82f601ec214417b82b614540118431091a02949bc8063093201ec1ef817a80c7123421880a526f213f499c84990312235c1f2911b00c616444c982b1224258dc296415b877a0eb403dc0d90009008603d843b0066179c2f580af01f2239c99c849911b6235446e83df07e2245c010832d05d2518c1834021a2f2412c0ac83df08620ecc2c8857f014a01ac28a83a50d4e16fc01081d9223644841c5829902b600121c5c9eb052d00861d2835f0042073c45a8047231e457a010d18f04be06ec8af8235179a1f9c00b802104b614241c583c086bf0914a31835e8bd710ec24680ae8bcf0f9424c80ae8b7f01ac27e938926c110ee21d809909210b4635b85be802b005416845e3802a39e22ebc0151a61174e00a8d328b97005469145c9802a34b22e3c0151ca1170600a8ed28943005425045bb802a3afa2d1c0151d61168600a8ea08b3300547324597802a3a6a2cac0151a3d10e600a84388b270054690458f802a38e22c0c0151c6915f600a8d0e8aef00547174571802a38c22b7c0151c3d15a600a8e208ac70054713455f802a390a2adc0151c7d156600a8e4e8aaf00547204549802a39121dec015077914fe00a8e3c8a7b0054725453b802a392229ac0151d3d14ce00a8e828a5f005474442e9802a0ba2293c0151c55147600a8eb88a3300547364517802a39ba288c0151cd5143600a8e228a1700547344507802a395a282c0151cb113d600a8e4c89e7005476844ed802a38a2275c0151c65137e00a8e3684d3005413444d1802a3b6a267c0151d45132e00a8ee8898f005474844b9802a399a23cc0151da9099600a82648897005472f4449802a3422222c0151d69106e00a8eb2881f005474a440b802a3a021fac0151d190f5600a8e548797005474243c9802a38921e3c0151d750f1600a8e9c8777005473043b5802a3a2a12fc01504bd0ebe00a8ed6871f0054756437b802a3b3a1bcc0151db10d7600a8edc86b7005474b4339802a3a9a199c0151d790cbe00a8e5a8603005476042f5802a3b92122c01504890b5600a8e92859b005477042cb802a3b8a162c0151d5d0ade00a8e62846b005411a429d802a39f2144c0151cf50a0600a8e5284e7005473f426d802a39c2124c0151ce908e600a8ee6845f00547474225802a3b7a10cc0151d55084600a8e76841b00541174209802a08920ecc0150421071e00a81d8838b005469741bf802a34da0ddc015037d06e600a8d34836b005468c41a3802a344a0cec01503690636223873d05a905eea31841282df124c2c28494828b1d3c3a080be826f1d1415b4125807210cc7ec82932555048e41d84470b1623a208ac0150b9e17844ed8438815f026420c4093871e0f1a047c50d02f2117406c93d90afa16849c692a2811b1ce45c0407b81320dfa027c02f1135009600a8269091a10e2011c281073604ac2124015811e008c00a8025009e4c140b7404f804a008c1f9804f080e0054a7990a90126094403d808d1fa2500c70290310e56067203dc1570029013e011802521ae005409283f329e642a4049808d2a5e164cb4b90b6804b005404981c500f6037c012804f024a02bc09b808d1fa601ec2038144815f005403d81c501be53cc2f8407b802a01ec248829d024501ee03d8285002a16640498125015e0dfc9fa84870ae102be049807b050a00549368419004a013c1d38125014a063203dc015007a023492f83ee804b00540928093038a01ec02d817b090a0a5c05780252c86053c1b28491248210cc407811482f7016c03d81c5002a037c0578504828b532400a413787c649441da8962824b005401181c50916436c06f808d1fad00560e2801521a6008c04981c50d6e005404681251f9e4334462969720de40bc0e090b5037608e2092c015091104764078f970df101fe21985e10da24eca011c08f004646cc01191c3002a0d72038c5ed00d34ba4081402380e20824a798023011e0234a6685ed00d2053c0244069812607147eb83af1fa501262d883cb28b2520426f8c3e8047049403f8037012610cc1d28069041201c422481b90d4602342d5808f0df21cbc024811d09464c640418129138e2554a848023026d01260dc808f0df220ec0388209011a16ac04986a3024a01fc01b83b100d2151c0e281450a0e05ec9fa80491f960ebc24383e5038e3f4c20381a283730234106807f00d2024c0e28fd7203a3ec43a481b91f89) (ReplayFast.packedGroup 6 0x33e04d8453027e0f7204fd1b9086256c477e8ef12bf63bca04ec09b08a607942a994d32aea050c00b85130b1a021204dc09b013e150c130941b10621554af584e10d560794a3481eb023e4cfc2e285c28137027c04d809d01ea46e404f854304c2506c41285550d56058427081e50b864b0c06785870b11033e04f82610aaa51ec04d809d007e52ec14f409f8136027c04e82612bd61574a69891f097211e40a1841b091a156424c88e7019e5074268409f813e05542b891c302f70f1404c83ba82ab055404d80f50139055604d84df0293470c06fc4cf0153026425c409f8136027404f80a90836010c26f40a9813e02a40a480df0136010c04e41498152042e04c85628153150c270809b013a02a404f809b013a470c0218504813f027c08585430d56432c0b085768217026c23c91b309bd027e04d809f2196137a04fc09b013a13842a1809f219602a6a9a8568813f151c04f812d0d5613840f2854328d20984865947b283615542be856f070a1ee42e2933e813f00cc2c286ab09c207942a184f90a8e0984865947b176a0f941f88527063213aa04ec0d904c9026e04d91b92bd6027c04e826c813f57ac054809a813b026c00a95eb23721bbc13d8261013a027c115803313d6094c4898be7120208fc9ed87630b9e31ec610873d1995033e1ef83e507e20ccc279853d089a0624b3585910595032615d84a2813b09849e182612372027431e823f013608cc377891f04f6148429980c90a2d02768dc809b04c20054377809d2a9a1d8ca0e81670a66145c1c7825313d608ac0c68913088a240450094df27b5027613d823f2cb602741fa81030193094c5f3409b813646e428c409b84c2026c48f840e8137026c2ae85968137432c2b195eb0a0e102c130801501360f1406781490bba0322067d3a70aad0326a0e8534815f13ac99782c48153099c04fc09907a900560ce8015001a071c04f91b90469027e00681c704c20674041809f077a247c260843904be0e94218844709f20a54174409fa78609a40ce80830dde04bc0a6809f04f6033c1744083841a02bc006c003001a00a64628234801b000c0ce8003001a0264224822b04b205340418439005258949be802513960404480927a8107000c04c905f089100360018099089208ac106814f0b5e0034038d1cb0871003612c87330d460e9421980290362121c006957328ae097a001c0710132020c0ed807100ba1adc37780a901f2000c11f85350bb653ac118835b019200fca5d810b063a132426183c50b0a2dea064c535081e18340aa400380e202a407c805d0262020c0c584350192103c24680ad0006256c37c91a50ece43540bd40c980e202a407c805d0262020c0c5843508063d9424380030df20d8c1e2817b131e264c00588d7009d02a6a2d8562810701c404c88c50a3101c6054907900e21414283808300e20324b018568819301c405480c92c9e0a02064c0710a0a017424680290a0d01c6054813900ee0944941803d0186470c02e843500e2158c1d684ed0ae208ac0d885e1074a111c27c800d277101c6941803d005a030c02e843500e2145c1c784f9088e103c39986ef04f614cc2908137052a06341628ac50ece1112038d283007a030c02e8435074a1234064844709f201c428c80ad12aa0846138840a80e30174246813900ee0944941803d0d461ccc01492e30a221764079807104e503261e28029042102a605485570192092405485068493017410fd1c300d610d446285630a32103c20580a5091a073c98e969706b50326054905f0a0d02a605480c9094614f408e905f0abd047632f855a819302a4399805d086a1a8c03584fd043e092415b823327c20cbc08e850507e2449c15f8615088e03241dd411d8152087c124805d09fa0adc21a806b27c20cbc37783b10216379c25e85cf0776111c08e873300ba10d4377825b04f60f5412a826715364eea124c05d025e1adc462965b04910f061198249918a053482f85e3047e18345d6421f8152087c02e84fd00d610d42b484eb27c25a5c293421fa3860adc02181978a0a197c1ea40a9918a02a408ec73300ba10d408e850505020f54aa8822b0062173c7ec411d80ba470c82f84ed0a2e070c2af8533074e110c54840a9880e23140418727015217b429d853f0ab606342e340a980ba13f403583a5080e10d40a685b900ee17b42398251086e087c9ff881504e5020e14095bf07a90176041805d049200f4054824b089502a608e805d82ae017203cc0990a0901a604c82b680bb53cc04186a300ba01a420785350a321cb4964803d015101a6a798083032e020c02e807904a2361c034407980f24c1401e826d81320a0202ec08304da01741288079007a146412a851084db53cc0418197a5d2145a02ec4070b5652e4041805d25d2146202ec40701324ba401985ab01060a04b4b9257187e09b44ee8f8d07ca121c407805c81bf0264207408381061cb435180df29e6065ca7581c32592094412c838ba60a141a0e1c3392d2e14120cbc63d03b61adca79860d047e176c11894eb0132103c1ad815587e20fec61c40df8106165ca7583c08107020c06f82190b2e00fc12583b281bf1bbca79840f058a026428280df0bda0e3c222818d0a65047604c8596810710cc1d883a503b61a8c37784290b56047429a873300520e2c0e1848707be))))) (q (q (q (ReplayFast.packedGroup 6 0x131a067c003047102d60458453019e02d422880ee816b022c229809b0116114c2c284510972000c2cc408b819e02d4045825f0b0a1122045c0cf010202d40b784350222117c22c8117000a127408c83a70876498c08f84f90b0a022a08fc09908cd02d604080cf016a097c0e382e9086a1a94036800d04ca115c0ec955712aa0034132845703b210d48e18269005e417c21c802525cd02d604080cf023e059409e80b520be11520b2c00506e104f682f843509f2116422f843703a200142318491082e05942e8411f88b2117c04080cf086e0c1c24d82d3065a470c06a84350d460e9c026842d07ae083c097896326321534a5083e520be0c9208cd6a707e5045e1558585069d0446067858310b6145408881af022e115405ac25f08b20aac1f280b5082610dc8e180d5010210ac1cf82870929045e088858304be116415580b50826145442d81af01aa247c040839f097e094424a806b1be610d4b5041118b0602d422980ef89a203b604d800d06f1033e22e844f08b6032600a8264816b117c228825e813b3de47be8f691ee613e41b68435074e110405a40958b66512c258813d25be114c02d809124b250fc98291c3239a497ca019267002e006c0ff815902e245d438687090b9a079427b8503011a56cc6a68dc91b6a374c69d8db11afe1104077408d82a216cc11b8827011a072a048c15100921da2047c441088e42f2046c1510b663e341798110811712d41f7828306060c3c233408183660042015d39d01020c142de8119043a00aa011c37d02650046008855d0d5e1e443c7878704c22094375802323720dacac94023904a1abc13086eb0b9e1ba42a1809b219657ac04580910045022e22e825c80f7546c193837701150086342823e80231574008401986fa0222008c09b0042004435584212bd6534caba8143002e45d400c939d0609006604d80212cee008404d9575002e45d400894d30286546c04d9575002e45d435686ab22d2108404281592c76534c0a190cb2bd609848dc84270b7a4d7417782e305b601ec00c872b0eca1d8c36b82072d7e0d4432a808d0b4a023c04c86f902c2164462e846f055d023e0ac809f0321023609f809901e9006604d9575002e021400c82612c5211d437685651062135c9fc407b81361aac2109575002e16f416d8085219657ac13091b90daa1b648f190d524360d42010c0110d561a840468021013657ac8658023076e10ec019807b086210741a7848d088601341f29315057e12b404784a280431aac01085cf06520252010d5eb2196492c010408d8d56026caf590cb00461ab404e86d5011a57ac86585cf01230edc21d83a500f610c420e846706064dd4048408d80aa008c210938f2c6a518c9cc80ed22ca0f7c17682db02b205e408280c907ce1094244848101f208cc04640c9887601ec0cf841c813b026c02a86ab0d5a108404a938f11c658d204ad5eb087600cc1d286ab2196008c13080950dda1cac04e8c21076e01ec218841d08ce0c0c19e9375091a0fc42d4409d8d5657ac8658023035e027406483e7084a11ec091924b073503263508421013601eca768466812b20ac36b8095013b0fa403d847c8023026c04e826100220324ad9936d07fe5264b0c84bb0c52033c37386eb001e0caa067c66d24561ba404a882b09550326008809b219657ac13080d92496033c08f85cf0bea17a4010845d03ca0324284880f26021ba400786810f321f4417882df020a13c2010c9d3004210ec019807b086212fc251841d069e119c0978117091a01341f282ff0a9a4c5208fc0d9004610ec0198c210dd6203c418819513a6047c03d84bf069e0f940bf41958dce003c06c8023087611740f284f70a12008403d81cd094610741a7861500d604bc221804d07ca0f4c0ca8962819f0364011843b00660f7c0678c210dce1bac0078677101e20c40d881e509ee05fc28481cd004300841f341cd887601ec21884a3095210741a7806b014a1e6424685cd039a4c720bfc0230876274c0d7811f00f605fa0d8c43b086e11740d7811f00f612fc0bfc773091a107208fc3e7084a0e6c23d820308f9033e1ef86830dd2203c41580cf042e03262f485f50b9e13dc28482bd0192120c25b922a819310ec03d80c8819f10ec04a81af071a108c9d7847c802357ac86580cf2496026c00884592932518cb2b81e4802303648dc802308760084141833d07de00441a7402180420e8a011c0230969033e925809b081256cc02a846d03ca432caf580d9019e1424b1a84bd242e047c98091af264e171404582db0f32158495687b309dd047e13086e70dd620ac16440cf80aa144c3c687830f2e0a8c8e3863501c2022a04ec09b08a6079404e87830f260e24287809b08a657acaba8017060a0bb4067809b04c246e422984750dce101c30740cf88a6150c2de409d8136114c0f2809d09ee026c8dc84532bd6432ca6995750252050c00b8513010a05642b0856d2896550c1ef872b0eca1d8c067811f0df204fc0b08189032216440aa817e8323128c7e495b11de9062678a8f732b62428a0bfd0af05ee3c820b0cf1d215656c47bd4155809a05fc14880f9261e40a209fd0d3216a40bc8539411219d047e04d944b2a861d8c1ef8099013f056404d91b9094603d404f8ef71fc63f6c7f3819126fe50b207acfdf1f52400c80380111fd9) (ReplayFast.packedGroup 6 0x9a40a5823504560d9caf3891b048a10e41fc8114804b0524224813900e20524224802904be003406c81c7076201044ad91a5077e121cb3d802480830ec40a484490052097c00680d9038e205421a80a1046a010401283bf132e15ec0ce87492c720ba2020c00d01b2071c8d4824503ae00cc0a48449086a08242508101008203348df83cd090e05a40b692e701fe0762050c00d01b2071c8d482450066178405693b323420284134848707be07640558101237a005c06b414983160192076c00d01060324014809b00ba0522034c3b30b2d00560348534801b06148e581852382026c041800d0b4610c401980150b02123407692e70b765a5c0a440ed801a026c4aa81870b3200a407695af045d061e4ad91a5091a10c40989317030e03b20c2c1850105061e00a800d0136524ca8184070b7608940268290830b053404d800d0293166406fc0990b41020e041814d01bd020e04180a908f2133c166809b05ea10d4974829d006204dc2634083815211e4267809b05ea4ba414e8031045605240c284df026212e482f84c70106106a0c2c09b05ea10d413280430836131c2f082270a46246a041c435010505260a491c109bd0526054847901360bd413292e9053a133c12c85ed2396132c20d8815091a0d22054c14909be133c0c2829d280602a20c2c4cf01360bd413294f3083610cc2d5802f045617840ab84c7044e418c48d417fac7607bc8ba40078c720b040299174800310d400080072c8105f61fe81d282df166ca6a844f02f20a6c96a83cf011105961a58326823b01ac0ee40e58e72177430d83e30cd227044df88ff12c253d48c640c5888e12ba061c6ab0a86154c2c68205231e182a05bc45303c902be0b288290b5602da041c48d044d01fe11882331f4100a6072809b015e039401480c30aae020c2d0821f00fd02be06180e5015e13d407280830abe031408e853c818b00a4072967900061d742ac40afa386020c01485a700fe039405785a30b02123401b812f014a1c9c1ef932f2b62256c0ac88d9029a4b3406240af82de05f403f812f09fa020c01480e50e4e59e400183df080e10d416282cd015e12343af895b05964694959417d80fe04bc072863d078105be04180e509da05bc27581778cbe0f220b7c029080e1c9a041cf810053039403f809b038e10d41748083037620540b7824506ce00a20b7c0e505d2067404181bb02de00541328209094240e20b7c0e50136071c352807f04aa4bcc4e58959120210d400a8265087200cc32f95e7048a08d4ab181d925ce121c0a58024810703940ce807f0136071c21a801504ca0ba41ce814d25d208d401881370416091203fc0e500fe0834297809b0e4e470cb3c85c107be15dc00186a508f21d742cb84f304aa58cc200821880ff14042ce943b029e1504982807f0e4e0d0c6db407f81ca14042ce943b090e4c14128814f0a82203c04d84a104120ba404181c70d4a0994a84827d046a01fc21c4165842602d4227850103ca06140fd413d84421a6a099d65b054903969f380170495025e3d88836804f025c5bd846f1702009c5c288710265009e04b8b7b08de2e0409e8b8711122dbc2718b8310fe2dd40d3822911c20bec1028b7903f20cfc38a80e516e22dcc5bf829305520bf4013413d90ca04ce2718b82812f04cc5c3886110ce21bc5c28b83012e2dd2099c4070afe216c09987fb02ca05bc2288b81285e04f4161808916e23bb45b7819b16ea0724147850682df21f44418b8306362dd20b2c39304522e0c4408b74827b113c383855303ce07c429b856b0f761ec42774133880215fc42d8b8510e621ec43b8b8316ea2e0426e8ca3113e0dcc235820716ee2df43bf813303c2146cb2f833526f602242a9821909e617642e0411f8dbe53c208cc6a50675044608886f8822f0fc424c41118222045c8ab905f221602048ac865f213d045e08b8cc92021045e08b912908d20d74462906108a65a44a7296690df24564885829922b5045eb4b84688223026480840ef88a6495a00fc45303e2166c28094d529921ac438385730e12021c262801f26bd033e951938d05350066429817d003102d600784a50097012c228800f2a6a033c05a804b08a2003c3ca87910f0a0b8c17082d72c5258ac23a85e52b36090c20084e310aa0e8431b8f230d5620dc30481df19fe3862067c05b0096114400795350132068a05ad2f90097016c00780b52c5202d4170879110b2003c17182e50b9206e413f80ef0346061c02581c5242e044439c858504ea2f745f186fb17c9012e06781bf05c20b8c13f81b9016a1e4442c800f0fce05dc0258343105606d49b485d682230b84171827f0372003c0e292170e7233bc67b86fb193903be06781bf05c20b8c13f81b90f22216400782d701de071490b82430e7208cc6368c670df63022077c0b505c21e4442c839d02ed033e17082e304fe06e42e4879110b2003c41d873d0ace329a05ac2e10f22216400782d70b7216dc05a85c90372068c0df805b070e0e840f440b5856a02d406785b70b72016c04c8d76819f16ac2dc80cf00b635ac6ba8d6301e6356a067c09900b502d62dc805b013235b2045c08b08a6026c045845108a6044405a80cf099502d604580b5089a114422980ef05ea16ec2d085ed044a0dbc11740ef8006133c2f682cd01de417c20d40ef8cbe)) (q (ReplayFast.packedGroup 6 0x1d431b8017276e05640b0806518a2315c3208c5280cb04cc11890291e023cec24f40598b22129c274830900be2e745cd88631721015e00180990446012c0c9819b033230bc5c88cb51966307c32290dd1951012e0b0818902aa3dfc85795b11e410106001845d066e0d2c03a801700f500de1f2849880630b7c08282c6804b02641ab401fac3e000a00ac00304361ab422e825d0a02166c92d80b5015d004e0068501017a0702007c78f00f900360068013000600542cd845f0a02496ca6a800f003d005600182010009004e0018081000a020400180131fa241c4b3380948027000c92c845f00263efc6d18da50b66053ca1f86f68027000c22f8631022249648d983b10026599ca1c925725d6500c92f943f0c1a003c1ef8171002e00b400d91750e1a1c242e680b70a0602347078ba51c25004e80681a11df61d2401b8013118a3eaa009c6a50866585c09b83df2326402a006c00d2002020423d909b229a004cb34914a8027197c866400d800600a41f3859f08be154c23985e51f7a3f3c80283df20121a943a49613118a3ea2001d45b0005002611580a08007002401280150006004c10c800d09e603b42bb80290136170402b85970062147200ac015004a12940044015802600240768543004a1d7c00680290096010404c8014809700240768543001a13ac2c0856302ee13b2020c2b70b32065c2834015826200bc20785a10a6a1be424683f101f9004e0048f81004900360128009261203b2004c009002a0e3c009833908820e9c00684f909da012c012809b0b46179421a84450b062054017804d00821494295812901724ba428b92ef0a650106004800d002a0e3c0098339074e110404d85a3086a13e44c782710a650056009800d0096002400a8571078e01041d783e3265e25742bd809b06f2176401284310bca09341ae4041a5f2009200ac4f9002a149c220809b0b02009421885e50b1e205402092f909d5010604d8581074a17643a085df07910056012809b091a00542dd804107be4cbc9d1895b065e469450283bf0601010604d85bb091a0094218946706b60c0440a8749077e265c2bd963907950056220848d006e009404d843107ca4b9c4aa895b234a00542f28058802b009404d84510b722814a9a84732cd2005411282390b060be409492e9047e53c42f18c510466168200ac48d09f210c41d28271077e0b52009c04b004a0fec2a88015002600941fd800d0096519c020803307e2019402c817a80cb158c04c856880b312349d1850b08e21662020c00900f2103a00ad6970049004e012804b00265a5c00a802507f601642288c290eba18ac97d827725360e4415684cd0ba90036006802500065a5c034400d8012000c10c85770a3a003404d85c10b2e00c601b8c010a5d0036001804b004a4be42794009800600241bd800d004a0024200857100060dec086835d01060eec098809b1eca55441bc8487078a173c1738255076900260128003001200c428e8065008100c60068031004a019604d803f07b223141aa403180ca0024018832e80cb0194041800c80cb002401280032d461472004c003004a012c228800929ca01a2004c02500960434004848708820e9c27c80650106026c28385a10df2158c09893a1086a08444c74083982e0092032c025021a1144243955129ca332c2e7809b0132247c2cc82510d7901762bf808b08e5012e001800d0083026c012847900ba1702009c04b0049002681980248007000ca7980248007019400484ed004a141420785cb0b26026c982925f2806168c128802d0a2e000c115841b2cce281488885e30026070c087804d0abe02941b4853280130194012809b0152010428385630b4216cc01b8433029e500c0018519099e1784228966708e614d4306823f07be46a4118835903ea257c5d6800901764d0a020c065013602a41d28041004a020c2cc83790b02500c01b8289045602ac17a96970b76039411285ed0472063411740ab804a500c14485d30bae599c2f1810f2d2e13d42dd80a5009a0da4117408380ca026c05480250866000c05585b324be053ca01802d01061144b338a05287211cc2f1860d047e596c39583df18a24b1c1dc86a512ba15ec0b5880f0a8a1374630887305a902aea8482810bc208ac09283d48153094405493050b320964a848280815309441c540658216026c0328025016a010405492f9013216542d083c50a6a043c8d492970aad02a605480250a2a017406f406580ca026c2d14065804a000c20d8041071e13b42c980250b56172c22881470abe04ac0c5815d030201942c59247088901960ab8b9e80831404012844f03ca03b4358823d004a1404227859b24b602d4135403181320d6a012c02500520192012c0c900ca01040dd80d9038e06743a4819d004a08340a7803104564ba411a4031804a08340a792e9046a00c40ce80d9038e02ac21c80a105d102ae01291cd0419028621982a080e3176c09a8578808301041228065004a083406c81c7033a0ba432f91cd0871010606c80fa804b0ba40328029004a06ec00680d901f609140ce81c7086a197c21c826f046a00c409b4025829211240128033006210e41378234804b0ba400680d9038e06743a48025077a01ac0a484490052097c40a84350d4a58e44e389cb139a555c48091a503b20efc1b68487025e) (q (ReplayFast.packedGroup 6 0x154c85690692bea044a031c0270922167c1d380291f92012c4b08043215e50b422190ab2aca17b485686f9019e1a8c08e8f70804f009c7e4804b22f212448e180591e263dc48258159029a0352013d0a928b6124401386f927620552013cf1301f2018c248804b12de0314857906925f242ac462823f205208c40188117021a139401340318e5600c40c140638922010c0ac815f010a018c7b84155a14612442f685e5215623140aa90ae819b0ff4066404b8922010c02586f90b6e058490690ac82c3124402586f90bda42ac0b090af2762428c085c8c529d640a2025c16102163f244c7849110b60204856828b1ee2012c854836d0262058ea2d8f1282c312442f290690df2058c0858fc9131e0a2c0b08f71003e42a2085c029215205a40858021214600a485484f9092242bc0b690ad086a05bc37c85ed21560b3c834416f821600840b690ad002e00a4854898f25520db20b6d0af214600a485484910b72010c0b8410b805242a424885b900860214085815902d23dc4857806b02da428c0b790ad02e3559409990ab000e1be401183ec82df00a485484f9092210d40db93e1133a42ac06285ed0df105b6b4b849082d312442f290690df205840b1c08121590586248898f138e010c21a86a506da205409480772382094478986cf02621caca9a8fc8808b1cac0a2804482bb0014232415b8102001205dcb931881000620088c5007e000405d402ba4c23dea001c02b0005033e0678002829705bc00140198032000a0a4c17d000505062de8002827f205c00140b7816e000a077c0ef0005037606e8002827b086c001413ba3a6000a075c0eb000504e61ba8002826b078c00141339132000a096d1bb0005045eb148002822b1bdc0014111ad5e000a086d1970005042e6c580028203556c00140ffa6aa000a07ed2df000503eeb31800281d303a400140f5ac76000a078d3b7000503b60e98002800b001400140dfaac2000a06bd3230005035638e800281a3512c00140cda81a000a064d43f0005030e92c8002810f021c001405380a6000a05ec45f000502260448002810b0214001409da2ea000a02fc1790005015622c80028087114c001402180aa000a000c0032aa217dc20180010b9e247c8e58f652d06465caaa944b04a204a424385390ece010ca49814301321be40108f1f1e32056c790402180be027401088e721b5017e86688e71eed00860b9809d02464362000c00326ce000c05e84032896114c23a87672aa21a04aac80212aaa247c7b283ab23960d04a4984db062200047e790011f52401c02f90088003000c05e955908a6100c23a87672aa255542fb85cf0e56512c2bf8f65090e472c09494930622136c48f83410d0200840008fd51f5e4064806901b00bf08ac41d80cb00c22e1a000c25100023f5c80e86bd201d000621a82510d46017c3668815138e1be40888fb3000208ac7ec8fc6817b100401f88c501770f0c001944b2aa21ef422984752caa02dc298847f0102474483c851328b6007204dc09b19d502e6001963b26ba04f42de4007800e000a057c5db04b22fc2056cc4d18ca152c62840abacb604cc86f40a98006114c0bf405180060bb402885bc812b000c04a8d988047000c16180230111028600191e922e9027e9d28fe68127024c001409b86be21a4657408daaf2000a045c00305660ac496186b5016d020eb15800280f757d4955891508c2567c2174079a31e000a034d33b0005019621880f080bf10d420692550d91016606a80028097000c2cf80ce808303e4987403798fa3ceca71905c806310d4038401d800623147c0859f2cee4efc22e8029003a26ac018804100be012c11f80372b261834061926f292611dc37c921d00321cac0ea813f1946016201bc05f00ca00dc034807900f601f478081171ec101f62ee8231175901ee8148f13046203e45d384e916d501e61f883eb214500de78e90ab1ef600dc85c406980062ebc5e28215044616443af86f880cb40bc85390cf0bba2f040d481ad16da4f3c5de405f80be5adc78c405f825a04c47754041813200c6001801d13563e042cf967708ba00a4020804b0062154ca4983df00e6027c00b96af0b7900c600188c51f02012c01483570c1a010400e89ab0946167cb3b80772c52524c11f803100be094439583df2cb604bc66b8c511dfe0504778405f847e596c5d6404ba83a17b498481c08083000c014801d1356128c7c09677118a3e8477a8fcf1f923f2c246812f09fa01047e9941d0bda3f541a386f88083000c0148fc9135611741f1819102b249c200ec003118a3e042cf80290a8e007cb1494930102101ca78948d008200741ab804b00af01fc185404b80060204b148c51184a012c63281e30ed22254443888d1862318c8ce8c608097058c437886118620d1463140318052151c7e78fdf001a03d200ec0032926101c040859f2c521cac4628f810132007481790cf21a2429c219807120dd00760018029003e0264462859f2c52524ca4680811f0253c420383df277e00c40949677016a117400e8341068a01d400b93b7010e05648f4816100961d7c0f193710df20c4c18a859105ba034402f81330276019200ec0030052007c04c88c50b3e58a4a49948d01023e04a78840707be04a4b3b93bf00ae49643af81e3003a1be42c88059106e025c407834d0f02) (ReplayFast.packedGroup 6 0x101c97c804f1e323c7c0e0805d1e423bd421886a31e36008c221883b09f22c5c069893b031e07f2008c00b004e3c2c0408f1f08661d0403888c51e010036022800b1e2a009c2f685b70bca3c7408b8f210eca54bc78f400b801600ac00680b3008a0074866400d809600ac00580570022009c083800d008a010c2d580fb08ee1cac0098fd121b6435ca0894032061004e0228027002a004a008c02b0096015c022804d004e0f941d880f902560044019801501f6437c462823f206a18340ab807c806700ac013804b07ca013407c8011008a04f435094d50e56009c1f2804501f6009c01988c500c50046022802700660ec407d90d7118a036c03388c70022255c8d490d880af009c1f2804500b601fc6e48f7900ae043c04186b701f613543b4407f808a009c01994d5029604f439586a1002a03ec4628f7d00c713645ef40578aba4362025c00b216a011401590b702963dcca6a872b0a0202dc35080291f96009c019801501f642ec85c8433235217644ae895b0af6236436484d32abd00ae005802b216a011407d802b001642d402285ab0056009c1d8804b0866004485d404b808a002c01590b500864dbc39590b90096023c2a9906b217601c4462902a809700ac0138045001642d4021936f2172012c6da83a500b6015c85d87692352051c4aa906b2bfa3dca02bc02707620042025c045004e00cc02183a50b621c6c3188c0d01a242e404790bd21760f7c8d486a30ffe10cc4aa95a504a250147b9402b804e0f94005802b0c7a151c0598045008603ec20385ed25f2013c7e780d10df2008c86980f910762e5407484e7020a33a4189830d062e032c6558c432406320a015c04d004e0f940058033009600ac7e790cf01f22314a5b8067118e255c8d4808121a100ae01383b1008a010c9b783e5009616ac462823f0056015c2f285430df2183403191a901563f5481a858b0bba3142031c0270206468486f40578056011446285ab0e56009c1f2805f00ae3f4c08190e11ef6468409190df02361be202bc02700c6015c7b094111efd018e0138fa128223f5a02bc04d004e0f9401980f924c223ac464896500ce50b41189036805701142d5895522f2258402b805f005650b47eb92611efd00ae0158fd280bf309c2a7405792aa45e402288c50b56010c013805b0a8604d4031805700be49846e681471ef5018e1d8860d07ca0134220895512c20f44256895f119a08fc0198067015a03e47d6405f808a16ac021805b00fe08c43699261028e3d82027c40701fd012e022800b004e0ec402d804f1b9a433c07785b301fa4c1492f814f2806047c00b801b0142018c025805e80c75924084404f888201340058045009e57ac031805f01f9018e01390d102ea434a02fc0910089013e022916f00b2009c1d2804b21a23ddc8378433235213fc071404b808a0324061804300b6025409d400b808a009c02583df07ca002c07f8fca8017009c2468515008a02cc00e804b07ca42dc1f890b90bda1be4021956521760efc4c988d7131e0f7c098804f0016464c85e404b8a2a0114059801d004e1234019932f12be2334025805f1fa242dc07c8131009a019c03182410822012c28a80450166007402f8fd10262009c218848d01f2091c997895f0066233485b804d00ce018c32487a9048213ec4ad88d9009e028c053895512c2513ca658dc71b8601142598987138a185c30e90d725f2436a031c0450a2a007402e8407118a039a02fc027265e256c8d295c309f23f2c2208027265e255421883a501023ed41388fd48097009c997895522f2145402280b3003a010c02d805900963de46e4904b191a05641ca83990222035a025c515008a02cc00e8027265e255402c805f08620e9427c82f90df204cc1ce8c8d1ee63df4220804a80bf009c21883a5025e3dcc7bc8081088213e47be804b84e23da2022c15b004f009c000804520be0fba022c02700960004063848901b202fc21a945b083204c4242805b066201b43528045025a0a5c81c840507e63d9427c85852aae4b92022c00106ca0cc4063848901b202fc21a848500b6017c4ed8f650f7a125c94588c5050a04e4038872b008a05140d286f880bf0004a2d841901f200bc1ef83f7052e01342d680628097009c000848b123e020412880bf00960d9402f83f7052e53ac031c8c50509017e0008365018e122404080bf086a122ca2d84190262276c7b285cf090e05cc8bb849d138e04044b0942d052d012e0008081017e031c24484352396516c20c80f9005e062c2028f65090e050c1bf809300d613f49b083db052d009e248810b25f2018c856805f2146124401390a7215602341ef804d009646cc46290692052059c2d6404b804e429c0628fc901f2012a085c063215a017c85190af0226042c8554113804e429c07d8490818b124401390a700860314502871b215e42ac01390a700c642b402f90a329d6500c81440c58922009c85380431b62016c06280cf8186032409d40c58922009c85380fd00c603ec3b4406380be428c2488027214e010c03190a90b5655948558c0d0aa61be4857848f20d1018e2488027214e0056100801480bf124401394cd214d012e8d98f12804f1244013804b2a06428a025c063009645e401380291f92056402f8f7109fa4c1c0b14063804e012c8d5849100860224131859f00c6)))) (q (q (ReplayFast.packedGroup 5 0x1048434037acb61a945ef80372076040c1b09046806f049c09b85db086a01f48824023802a00040218057005201648e180b52d2e03742dc804f01fe002c39583df004601b435288c50496059cb2d823f17be005c042809d01ea0564131804900ba00dc21a814d022a030c0458ba9101e58e44e3917923560e5cafa904b1e05017600080152386013c0058023118a1a9407f83df00ae059c06e872b17be092c00b809d04c6012405a809b012101266f28d83023234fa01bd03f1e5204648804023918a002c02785b901ba02d401480150002010c306965b047e00dc0ab80490122008c04d87d11b3a369479d80ac806f0164021824b002e03d40b2809d04c6013c11f800b2cb6000430691c302ce03fc1ef80dd0e5616e400a8057006e10cc79d83b917e231444ae806f0af6249c5d6816b054e203c28f838106a6409415c82ea806f41fc78690211ed6420c097807f0bb601bc5d6401580ba053406a8159006e01647b7945b1e2200048429697009e005419095b12139017601b8fc3013241d201bd45b118a000402180570016019400a801d20ba440c8a6822b00ba179497c9155004608fc306803722a203dc63283f10e9e23fc61c8c5f138211bc1c1866a80bb000488180570026454c8918071031a45442f69154802b002c46280430b56020c07d8157047e596c0398017010a017402f81410ed2024400a80e080bb023404194cd02ae01cc00b805d013a006c00081f3118a53c407d85ab016a04d438481f10b9a20cc3e88e131b22024c70b406580c6516c28a801d00160004032804f25f217b47f2901b201a03cc80c406580c6516c28a801d001623140008057047e596c306806501ba053402c80ff01aa0f7c0ac807703e6022c05095b1091a019c62340a19e120c7c7a340778b72053405a945b0086030c06480771a8a0452032cfaf1fca01948094077808601cc00b808502b203d406180b50002037402c85b901fe060c08a83df1aad015e12891b700ee002c02b825904aa053404c8f9e80af09440058077029a026402b409b8086033a04ac2db05b209e2049c5dd015901eea2d807a81170004045408f8172021a03fc22d015d01f61298c7680e308b407240679e760482006c00d0621018e04c800a80bb19dc050405b819a052202bc24f1fa9012e32f800a80730b440224033a8b610ba015d45b0839006648782570bc2073c21993c500721a94b0b828d001500560ab882d1941002e005804500d2005409f83fb0e1a043200ac00b008a004e1fd80ec802315fc203809b09ce1a3c05d400d81820062005d45b008a002c0138f1507ca010c1d2800d0df2004478e80fb2aca) (q (ReplayFast.packedGroup 4 0x3bcc7db968f1f79004e0118001000e016c00580151f723f6c7f995bf118a3e92007c0fb000d000e00380fb00c601d4039800f021a03441a6857f000e1d9c395800300a6025413181290016016c01180150002015c00988c528b6050c0b3823b003a128c00f801b1fbe3fb48038fa90bc20c8a00dc06b086a13f440a852b0036263c7dc8fdb1fde56bc7f9401f9f663f1c0de8fe8803710d429580bb131e0f9404f4013804601cc04a804300a2054c082400f880e001a001c09500e6010c0288023010a050400182ef003e003c054945b0161001e462800b000e46cc01180150002015c306816702ae01cc00b801b013a098c05a85ab01065334046872b23d20f7c04c801317be3e8c7f18ef702323eda009c6a10d4a17346ae8832800f008c00a800100ae2314a2d801d000e1794009802520fe3c348108fb72102420c84481310b6900960058f3b01323e7c7de8ef31f8e3efc24685288027002cb2d801300963cec092810280274444013801301323f8c7d180311fbd004e11f965b0c1a009462f400780022314306945b0046005402b8013000e0104086811707be16dc271800b02ce08fc67f8103009200dc00c9110809302647e040418026000402b872b0ed216dc068800b02ce0f7c01b8041186e02647e240419e1a40847db907b2106) (ReplayFast.packedGroup 3 0xe9c01580a5006a073c03680452bbe0ea447788b908821054023846702b203c2003c0030002057482f84928007000404c80448003001c97c80070016008c00a8001008601440018017005a00ec01e809d01ea098c04a935d020a018c007800d0742070407d8407021a0344395801f002608ac004801103ee47f404b808e80132054a1880091f7900465c280610021004e7cf8fa31f623eac0798fa8801f17b400340038016026402180030112056403980070016016c0118015000206ac0078013118a516c0a1801d0946006c00c8c751fbd006621a84fd00323e8c7f08fe708820a5200cc3e5003256c4778401b9f3e))) (q (ReplayFast.packedGroup 2 0xd4c416843f031a037c20b4009839e00cc21d805907c202940148455005e01b402283a7009a110445b9335122611844f595f524be105c1318017017a021a001c0010006231482f8303007e001c8e580c702520f9c0a18435094613f4004834f020203aa004c02b050600d40228137067a00242e7932a8013) (q (ReplayFast.packedGroup 1 0xa422a8039005e0c9402285d1039e08ac004846300420154034807901ea098c0ac81192bea01ec21e891323560544480892102ca07b415382b90702) (ReplayFast.packedGroup 0 0x20402b8001000a001c001843b03a200cc21d805907c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36192 : (runProg 6 (evenMask 217) (s36192,get4 s36192 0) p36192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 49] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s36192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3138 121),Z7474,(R u1 Z4 1)⟩,⟨Z930,Z3868,Z930,Z930⟩,⟨(R u108 Z1855 108),Z5331,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2584,Z6614,Z2584,Z2584⟩⟩,⟨⟨Z343,Z3283,(R Z7592 u85 85),Z343⟩,⟨(R Z1200 u85 85),Z4280,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z5469,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2684,(R (R Z7095 u85 85) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u108 Z604 108),Z3491,Z7755,(R u108 Z604 108)⟩,⟨(R u27 Z1400 27),Z4544,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z5854,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2830,(R Z7203 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z772,Z3713,Z772,Z772⟩,⟨Z1606,Z4948,Z1606,Z1606⟩,⟨Z2437,Z6362,Z2437,Z2437⟩,⟨(R u121 Z2932 121),(R Z7342 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3184 u30 30),(R Z7491 u85 85),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4068,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5352,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2616,Z7038,Z2616,Z2616⟩⟩,⟨⟨Z406,Z3307,(R Z7628 u85 85),Z406⟩,⟨Z1219,Z4328,Z1219,Z1219⟩,⟨(R u108 Z2156 108),Z5574,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2700,(R Z7115 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z666 u69 69),Z3545,Z7775,(R Z666 u69 69)⟩,⟨Z1467,Z4604,Z1467,Z1467⟩,⟨Z2346,Z6130,Z2346,Z2346⟩,⟨Z2854,(R Z7236 u88 88),Z2854,Z2854⟩⟩,⟨⟨(R u8 Z791 8),Z3756,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1657 u88 88),Z5075,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u108 Z2467 108),(R Z6420 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u57 Z2949 57),(R Z7399 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3234,Z7526,(R u65 Z69 65)⟩,⟨(R Z1039 u68 68),Z4136,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1969 37),Z5380,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2649,(R Z7056 u88 88),Z2649,Z2649⟩⟩,⟨⟨Z478,Z3339,(R Z7661 u88 88),Z478⟩,⟨(R u94 Z1344 94),Z4400,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2222,Z5748,Z2222,Z2222⟩,⟨Z2766,Z7144,Z2766,Z2766⟩⟩,⟨⟨(R u94 Z703 94),Z3589,Z7812,(R u94 Z703 94)⟩,⟨(R u94 Z1540 94),Z4664,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2379 u102 102),Z6202,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2870,Z7271,Z2870,Z2870⟩⟩,⟨⟨Z822,Z3794,Z822,Z822⟩,⟨(R Z1759 u102 102),Z5172,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2490 57),(R Z6472 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z2982 121),(R Z7419 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3267,Z7560,(R u8 (R u4 Z159 4) 8)⟩,⟨(R u94 (R u70 Z1141 70) 94),Z4236,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2011,Z5405,Z2011,Z2011⟩,⟨Z2665,Z7077,Z2665,Z2665⟩⟩,⟨⟨(R u27 Z518 27),Z3433,(R Z7683 u88 88),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z4472,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),Z5782,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2794,Z7168,Z2794,Z2794⟩⟩,⟨⟨Z733,Z3642,Z733,Z733⟩,⟨(R u27 Z1564 27),Z4716,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2412,(R Z6304 u88 88),Z2412,Z2412⟩,⟨Z2896,(R Z7308 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z894,Z3828,Z894,Z894⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨Z2560,Z6540,Z2560,Z2560⟩,⟨(R u108 Z3090 108),Z7448,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3149 121),Z7478,(R u1 Z10 1)⟩,⟨Z934,Z3877,Z934,Z934⟩,⟨(R Z1867 u68 68),Z5336,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2588,Z6624,Z2588,Z2588⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3293,(R Z7596 u85 85),(R (R Z350 u69 69) u72 72)⟩,⟨Z1206,Z4292,Z1206,Z1206⟩,⟨Z2122,Z5495,Z2122,Z2122⟩,⟨Z2688,(R Z7101 u85 85),Z2688,Z2688⟩⟩,⟨⟨Z621,Z3509,Z7760,Z621⟩,⟨(R u91 Z1421 91),Z4560,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z5870,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2836,Z7212,Z2836,Z2836⟩⟩,⟨⟨Z776,Z3719,Z776,Z776⟩,⟨(R Z1627 u30 30),Z4968,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2444,Z6382,Z2444,Z2444⟩,⟨(R u121 Z2937 121),Z7357,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3198,(R Z7502 u88 88),(R u65 Z33 65)⟩,⟨(R u4 Z992 4),Z4084,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5361,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2623,Z7043,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z417 1),Z3311,(R Z7647 u88 88),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4352,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,Z5601,Z2160,Z2160⟩,⟨Z2722,Z7129,Z2722,Z2722⟩⟩,⟨⟨Z671,Z3563,Z7790,Z671⟩,⟨(R u94 Z1527 94),Z4620,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z2858,Z7251,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z795 8),Z3762,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5079,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2471,(R Z6438 u85 85),Z2471,Z2471⟩,⟨(R u57 Z2953 57),Z7405,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3245,Z7531,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1047,Z4164,Z1047,Z1047⟩,⟨(R u37 Z1973 37),Z5386,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2653,Z7063,Z2653,Z2653⟩⟩,⟨⟨Z485,Z3353,(R Z7665 u88 88),Z485⟩,⟨(R u94 Z1351 94),Z4412,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2253 108),Z5752,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2774,Z7149,Z2774,Z2774⟩⟩,⟨⟨(R u70 Z708 70),Z3613,Z7817,(R u70 Z708 70)⟩,⟨(R u94 Z1544 94),Z4671,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2383,Z6236,Z2383,Z2383⟩,⟨Z2874,Z7293,Z2874,Z2874⟩⟩,⟨⟨(R Z828 u72 72),Z3811,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R u121 Z2525 121),(R Z6476 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7424 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3271,(R (R Z7568 u85 85) u88 88),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1155,Z4256,Z1155,Z1155⟩,⟨Z2032,Z5409,Z2032,Z2032⟩,⟨Z2670,Z7081,Z2670,Z2670⟩⟩,⟨⟨(R u91 Z546 91),Z3443,(R Z7687 u88 88),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z4492,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z5787,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2803 u102 102),Z7172,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z751,Z3661,Z751,Z751⟩,⟨(R u27 Z1571 27),Z4732,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,Z6320,Z2418,Z2418⟩,⟨(R Z2907 u88 88),(R (R Z7320 u85 85) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z901,Z3835,Z901,Z901⟩,⟨(R u4 Z1825 4),Z5314,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2568,Z6560,Z2568,Z2568⟩,⟨(R u108 Z3097 108),Z7452,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3166,Z7482,(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z3882,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z5340,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2592,Z6678,Z2592,Z2592⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3297,(R Z7606 u85 85),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1210,Z4301,Z1210,Z1210⟩,⟨(R Z2140 u44 44),Z5539,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2692,(R Z7105 u85 85),Z2692,Z2692⟩⟩,⟨⟨Z640,Z3519,Z7765,Z640⟩,⟨(R u91 Z1425 91),Z4576,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6106,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2841,(R Z7224 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z780,Z3743,Z780,Z780⟩,⟨Z1631,Z5005,Z1631,Z1631⟩,⟨Z2451,Z6392,Z2451,Z2451⟩,⟨(R u121 Z2941 121),Z7371,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u94 Z3202 94),(R Z7507 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1005 4),Z4100,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1910 37),Z5367,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2639,Z7048,Z2639,Z2639⟩⟩,⟨⟨Z455,Z3315,(R Z7651 u88 88),Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4368,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,Z5716,Z2188,Z2188⟩,⟨(R u101 Z2738 101),Z7134,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z684,Z3569,Z7804,Z684⟩,⟨(R u94 Z1531 94),Z4636,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2356,Z6158,Z2356,Z2356⟩,⟨Z2862,Z7259,Z2862,Z2862⟩⟩,⟨⟨Z806,Z3776,Z806,Z806⟩,⟨Z1712,Z5084,Z1712,Z1712⟩,⟨Z2475,(R Z6456 u88 88),Z2475,Z2475⟩,⟨(R u121 Z2973 121),Z7409,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3258,Z7541,(R u65 Z125 65)⟩,⟨Z1095,Z4188,Z1095,Z1095⟩,⟨(R u101 Z1987 101),Z5397,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2657,Z7067,Z2657,Z2657⟩⟩,⟨⟨Z504,Z3384,(R Z7675 u88 88),Z504⟩,⟨(R u27 Z1371 27),Z4432,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2257 108),Z5770,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2778,Z7159,Z2778,Z2778⟩⟩,⟨⟨(R u94 Z713 94),Z3619,Z7837,(R u94 Z713 94)⟩,⟨(R u94 Z1548 94),Z4684,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2392,Z6264,Z2392,Z2392⟩,⟨Z2881,Z7298,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z842 1),Z3817,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1787,Z5184,Z1787,Z1787⟩,⟨Z2544,(R Z6483 u88 88),Z2544,Z2544⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7429 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3275,(R (R Z7573 u85 85) u88 88),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1173,Z4263,Z1173,Z1173⟩,⟨(R Z2058 u102 102),Z5416,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2676,Z7086,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z557 91),Z3449,Z7738,(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z4508,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),Z5846,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2811,Z7188,Z2811,Z2811⟩⟩,⟨⟨Z755,Z3668,Z755,Z755⟩,⟨(R u91 Z1585 91),Z4938,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,Z6338,Z2427,Z2427⟩,⟨(R Z2911 u88 88),(R Z7333 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z907,Z3858,Z907,Z907⟩,⟨(R u4 Z1834 4),Z5321,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2574,Z6570,Z2574,Z2574⟩,⟨(R u57 Z3106 57),Z7457,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u30 30),Z7486,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z3930,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),Z5348,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2598,Z6698,Z2598,Z2598⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3301,(R Z7611 u85 85),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u8 Z1215 8),Z4312,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2147 108),Z5548,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2696,(R Z7110 u88 88),Z2696,Z2696⟩⟩,⟨⟨Z645,Z3525,Z7771,Z645⟩,⟨(R u91 Z1429 91),Z4588,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,(R Z6118 u85 85),Z2335,Z2335⟩,⟨Z2847,(R Z7232 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z785 8),Z3749,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1644 94),Z5038,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u108 Z2462 108),(R (R Z6404 u85 85) u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 Z2945 121),Z7375,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3211,(R Z7511 u88 88),(R u1 Z45 1)⟩,⟨Z1030,Z4116,Z1030,Z1030⟩,⟨(R u37 Z1959 37),Z5376,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2645,Z7052,Z2645,Z2645⟩⟩,⟨⟨Z466,Z3325,(R Z7656 u88 88),Z466⟩,⟨Z1307,Z4384,Z1307,Z1307⟩,⟨(R u108 Z2197 108),Z5735,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2758,Z7139,Z2758,Z2758⟩⟩,⟨⟨(R u70 Z699 70),Z3575,Z7808,(R u70 Z699 70)⟩,⟨(R u94 Z1535 94),Z4652,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2368,(R Z6186 u88 88),Z2368,Z2368⟩,⟨Z2866,Z7267,Z2866,Z2866⟩⟩,⟨⟨Z813,Z3786,Z813,Z813⟩,⟨Z1735,Z5088,Z1735,Z1735⟩,⟨(R u108 Z2479 108),(R Z6462 u88 88),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R u121 Z2977 121),(R Z7414 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3263,Z7545,(R u65 Z130 65)⟩,⟨Z1108,Z4216,Z1108,Z1108⟩,⟨(R u101 Z1997 101),Z5401,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2661,Z7072,Z2661,Z2661⟩⟩,⟨⟨Z508,Z3417,(R Z7679 u88 88),Z508⟩,⟨(R u91 Z1379 91),Z4452,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2261 108),Z5776,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2784,Z7164,Z2784,Z2784⟩⟩,⟨⟨Z724,Z3635,Z7847,Z724⟩,⟨(R u27 Z1554 27),Z4700,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨Z2888,Z7303,Z2888,Z2888⟩⟩,⟨⟨(R Z878 u85 85),Z3822,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,Z5192,Z1814,Z1814⟩,⟨Z2553,Z6534,Z2553,Z2553⟩,⟨(R Z3075 u44 44),(R Z7433 u88 88),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3279,(R (R Z7577 u85 85) u88 88),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4268,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5426,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2680,Z7091,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z576 4),Z3465,Z7744,(R u4 Z576 4)⟩,⟨(R u27 Z1396 27),Z4528,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z5850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2819,Z7194,Z2819,Z2819⟩⟩,⟨⟨Z765,Z3691,Z765,Z765⟩,⟨(R u91 Z1592 91),Z4944,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,Z6348,Z2432,Z2432⟩,⟨(R u57 Z2924 57),(R Z7338 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z922,Z3862,Z922,Z922⟩,⟨Z1847,Z5327,Z1847,Z1847⟩,⟨Z2580,Z6606,Z2580,Z2580⟩,⟨(R u57 Z3118 57),Z7464,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3142 121),Z7475,(R u1 Z5 1)⟩,⟨Z931,Z3874,Z931,Z931⟩,⟨Z1856,Z5333,Z1856,Z1856⟩,⟨Z2585,Z6618,Z2585,Z2585⟩⟩,⟨⟨Z345,Z3284,(R Z7593 u85 85),Z345⟩,⟨Z1202,Z4284,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5472,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2685,(R Z7097 u85 85),Z2685,Z2685⟩⟩,⟨⟨(R u108 Z610 108),Z3495,Z7756,(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),Z4548,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5857,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2831,Z7205,Z2831,Z2831⟩⟩,⟨⟨Z773,Z3715,Z773,Z773⟩,⟨Z1614,Z4949,Z1614,Z1614⟩,⟨Z2438,Z6364,Z2438,Z2438⟩,⟨(R u121 Z2933 121),Z7353,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3192,(R Z7493 u85 85),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5356,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2618,Z7039,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z408 1),Z3308,(R Z7643 u88 88),(R u1 Z408 1)⟩,⟨(R u8 Z1220 8),Z4332,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2157 108),Z5576,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u37 Z2703 37),(R Z7116 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z668 u69 69),Z3546,Z7784,(R Z668 u69 69)⟩,⟨(R Z1469 u30 30),Z4608,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨Z2855,(R Z7237 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u8 Z792 8),Z3757,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1659,Z5076,Z1659,Z1659⟩,⟨(R u108 Z2468 108),(R Z6430 u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u57 Z2950 57),Z7401,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3239,Z7527,(R u65 Z70 65)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4148,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u37 Z1970 37),Z5381,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2650,Z7058,Z2650,Z2650⟩⟩,⟨⟨Z480,Z3341,(R Z7662 u88 88),Z480⟩,⟨(R u94 Z1345 94),Z4404,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2250 108),Z5749,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2768,Z7146,Z2768,Z2768⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z3591,Z7813,(R u94 (R u70 Z705 70) 94)⟩,⟨(R u94 Z1541 94),Z4667,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2380 u102 102),Z6204,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z2871,Z7278,Z2871,Z2871⟩⟩,⟨⟨(R Z824 u72 72),Z3799,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1760 u102 102),Z5174,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2499 57),(R Z6473 u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7420 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3268,Z7561,(R u8 (R u4 Z160 4) 8)⟩,⟨Z1148,Z4240,Z1148,Z1148⟩,⟨(R u8 Z2029 8),Z5406,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2666,Z7078,Z2666,Z2666⟩⟩,⟨⟨(R u27 Z522 27),Z3437,(R Z7684 u88 88),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z4476,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),Z5783,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2797,Z7169,Z2797,Z2797⟩⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,⟨(R u27 Z1565 27),Z4720,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2414,Z6310,Z2414,Z2414⟩,⟨Z2897,Z7312,Z2897,Z2897⟩⟩,⟨⟨Z896,Z3829,Z896,Z896⟩,⟨Z1821,Z5303,Z1821,Z1821⟩,⟨Z2562,Z6554,Z2562,Z2562⟩,⟨(R u108 Z3092 108),Z7449,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3150 121),Z7479,(R u1 Z12 1)⟩,⟨Z935,Z3879,Z935,Z935⟩,⟨(R u37 Z1874 37),Z5337,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2589,Z6626,Z2589,Z2589⟩⟩,⟨⟨(R Z352 u69 69),Z3294,(R Z7597 u85 85),(R Z352 u69 69)⟩,⟨(R u8 Z1207 8),Z4296,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2134,Z5529,Z2134,Z2134⟩,⟨Z2689,(R Z7102 u85 85),Z2689,Z2689⟩⟩,⟨⟨Z630,Z3510,Z7762,Z630⟩,⟨(R u91 Z1422 91),Z4564,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z5871,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2837,(R (R Z7215 u85 85) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z777,Z3722,Z777,Z777⟩,⟨(R Z1628 u30 30),Z4972,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2445,Z6386,Z2445,Z2445⟩,⟨(R u121 Z2938 121),Z7359,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z3199 94),(R Z7503 u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨(R u4 Z1001 4),Z4088,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1906 37),Z5362,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2626,Z7044,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z437 65),Z3312,(R Z7648 u88 88),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4356,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2168,Z5616,Z2168,Z2168⟩,⟨(R u101 Z2729 101),Z7131,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z672,Z3564,Z7791,Z672⟩,⟨(R u94 Z1528 94),Z4624,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2353,Z6146,Z2353,Z2353⟩,⟨Z2859,Z7253,Z2859,Z2859⟩⟩,⟨⟨Z796,Z3763,Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5081,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2472 108),(R Z6442 u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u57 Z2954 57),Z7406,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3246,Z7535,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1065,Z4168,Z1065,Z1065⟩,⟨(R u37 Z1974 37),Z5388,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2654,Z7064,Z2654,Z2654⟩⟩,⟨⟨Z495,Z3357,(R Z7666 u88 88),Z495⟩,⟨Z1357,Z4416,Z1357,Z1357⟩,⟨(R u108 Z2254 108),Z5760,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2775,Z7150,Z2775,Z2775⟩⟩,⟨⟨(R u94 Z709 94),Z3614,Z7833,(R u94 Z709 94)⟩,⟨(R u94 Z1545 94),Z4672,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2388,(R Z6246 u88 88),Z2388,Z2388⟩,⟨Z2875,(R Z7294 u85 85),Z2875,Z2875⟩⟩,⟨⟨(R Z829 u72 72),Z3813,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1771,Z5178,Z1771,Z1771⟩,⟨(R u121 Z2529 121),(R Z6478 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7425 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3272,(R (R Z7569 u85 85) u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z4259,Z1158,Z1158⟩,⟨Z2043,Z5412,Z2043,Z2043⟩,⟨Z2673,(R Z7082 u85 85),Z2673,Z2673⟩⟩,⟨⟨(R u91 Z550 91),Z3445,Z7733,(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z4496,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),Z5788,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2804 u102 102),(R Z7176 u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,⟨(R u27 Z1572 27),Z4905,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2420,Z6326,Z2420,Z2420⟩,⟨(R Z2908 u88 88),(R Z7322 u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z903,Z3839,Z903,Z903⟩,⟨(R u4 Z1828 4),Z5315,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2570,Z6562,Z2570,Z2570⟩,⟨(R u108 Z3098 108),Z7453,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3170,Z7483,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z3883,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z5341,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2593,Z6680,Z2593,Z2593⟩⟩,⟨⟨(R u8 Z361 8),Z3298,(R Z7607 u85 85),(R u8 Z361 8)⟩,⟨(R u8 Z1211 8),Z4303,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2141 u44 44),Z5544,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2693,(R Z7106 u85 85),Z2693,Z2693⟩⟩,⟨⟨Z642,Z3521,Z7766,Z642⟩,⟨(R u91 Z1426 91),Z4580,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6110,Z2325,Z2325⟩,⟨Z2842,(R Z7228 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u8 Z782 8),Z3745,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1632 u30 30),Z5019,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2455,Z6394,Z2455,Z2455⟩,⟨(R u121 Z2942 121),Z7372,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u94 Z3203 94),(R Z7508 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1008 4),Z4104,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1911 37),Z5370,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2641,Z7049,Z2641,Z2641⟩⟩,⟨⟨Z459,Z3316,(R Z7652 u88 88),Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4372,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),Z5732,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u101 Z2740 101),Z7135,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z3570,Z7805,(R (R Z695 u6 6) u30 30)⟩,⟨(R u94 Z1532 94),Z4640,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2358,Z6160,Z2358,Z2358⟩,⟨Z2863,Z7261,Z2863,Z2863⟩⟩,⟨⟨Z807,Z3780,Z807,Z807⟩,⟨Z1726,Z5085,Z1726,Z1726⟩,⟨Z2476,(R Z6458 u88 88),Z2476,Z2476⟩,⟨(R u121 Z2974 121),Z7410,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3259,Z7542,(R u65 Z126 65)⟩,⟨Z1096,Z4192,Z1096,Z1096⟩,⟨(R u101 Z1988 101),Z5398,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2658,Z7068,Z2658,Z2658⟩⟩,⟨⟨Z505,Z3388,(R Z7676 u88 88),Z505⟩,⟨(R u27 Z1374 27),Z4436,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2258 108),Z5773,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2779,Z7160,Z2779,Z2779⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z3620,Z7840,(R u94 (R u70 Z714 70) 94)⟩,⟨(R u94 Z1549 94),Z4688,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2401,Z6274,Z2401,Z2401⟩,⟨Z2884,Z7299,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z849 1),Z3818,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1788,Z5187,Z1788,Z1788⟩,⟨Z2545,(R Z6484 u88 88),Z2545,Z2545⟩,⟨Z3052,(R Z7430 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3276,(R (R Z7574 u85 85) u88 88),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1193,Z4264,Z1193,Z1193⟩,⟨(R (R Z2059 u72 72) u102 102),Z5417,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2677,Z7087,Z2677,Z2677⟩⟩,⟨⟨Z560,Z3452,Z7739,Z560⟩,⟨(R u91 Z1393 91),Z4516,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z5847,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2813,(R Z7189 u85 85),Z2813,Z2813⟩⟩,⟨⟨Z758,Z3670,Z758,Z758⟩,⟨(R u91 Z1586 91),Z4939,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,Z6340,Z2429,Z2429⟩,⟨(R u57 Z2915 57),(R Z7334 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z908,Z3859,Z908,Z908⟩,⟨(R u4 Z1837 4),Z5324,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2577,Z6572,Z2577,Z2577⟩,⟨(R u57 Z3110 57),Z7459,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3181 u30 30),Z7487,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4056,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1888 37),Z5349,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2600,Z6702,Z2600,Z2600⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3303,(R Z7618 u85 85),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1216,Z4315,Z1216,Z1216⟩,⟨Z2148,Z5550,Z2148,Z2148⟩,⟨Z2697,(R Z7112 u88 88),Z2697,Z2697⟩⟩,⟨⟨Z647,Z3538,Z7772,Z647⟩,⟨(R u91 Z1430 91),Z4592,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R Z6121 u88 88),Z2341,Z2341⟩,⟨Z2850,(R Z7233 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z786 8),Z3750,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1645 94),Z5040,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2463,(R Z6410 u85 85),Z2463,Z2463⟩,⟨Z2946,Z7376,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3219,Z7522,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4120,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z1960 37),Z5377,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2646,Z7053,Z2646,Z2646⟩⟩,⟨⟨Z471,Z3326,(R Z7657 u88 88),Z471⟩,⟨(R Z1329 u30 30),Z4388,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2198 108),Z5736,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2760,Z7140,Z2760,Z2760⟩⟩,⟨⟨(R u94 Z700 94),Z3577,Z7809,(R u94 Z700 94)⟩,⟨(R u94 Z1537 94),Z4656,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2371,(R Z6188 u88 88),Z2371,Z2371⟩,⟨Z2867,Z7268,Z2867,Z2867⟩⟩,⟨⟨Z815,Z3787,Z815,Z815⟩,⟨Z1736,Z5141,Z1736,Z1736⟩,⟨(R u108 Z2480 108),(R Z6463 u88 88),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u121 Z2978 121),(R Z7415 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3264,Z7553,(R Z139 u68 68)⟩,⟨(R u94 (R u70 Z1138 70) 94),Z4220,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u101 Z1998 101),Z5402,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2662,Z7073,Z2662,Z2662⟩⟩,⟨⟨Z509,Z3418,(R Z7680 u88 88),Z509⟩,⟨(R u91 Z1380 91),Z4456,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),Z5778,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2788,Z7165,Z2788,Z2788⟩⟩,⟨⟨Z725,Z3637,Z7848,Z725⟩,⟨(R u27 Z1558 27),Z4704,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2407,(R Z6298 u85 85),Z2407,Z2407⟩,⟨Z2890,Z7304,Z2890,Z2890⟩⟩,⟨⟨Z883,Z3823,Z883,Z883⟩,⟨Z1815,Z5204,Z1815,Z1815⟩,⟨Z2554,Z6536,Z2554,Z2554⟩,⟨(R Z3076 u44 44),Z7444,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨Z300,Z3280,(R Z7588 u85 85),Z300⟩,⟨(R (R Z1197 u85 85) u88 88),Z4271,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5427,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2681,Z7092,Z2681,Z2681⟩⟩,⟨⟨(R Z588 u44 44),Z3467,Z7745,(R Z588 u44 44)⟩,⟨(R u27 Z1397 27),Z4532,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z5851,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2824,Z7197,Z2824,Z2824⟩⟩,⟨⟨Z768,Z3692,Z768,Z768⟩,⟨(R u91 Z1596 91),Z4945,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,(R Z6350 u85 85),Z2433,Z2433⟩,⟨(R u57 Z2929 57),(R Z7339 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z924,Z3863,Z924,Z924⟩,⟨(R u108 Z1849 108),Z5328,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2581,Z6607,Z2581,Z2581⟩,⟨(R u121 Z3132 121),Z7465,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3143 121),Z7476,(R u1 Z6 1)⟩,⟨Z932,Z3875,Z932,Z932⟩,⟨(R u108 Z1858 108),Z5334,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2586,Z6620,Z2586,Z2586⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3291,(R Z7594 u85 85),(R (R Z348 u69 69) u72 72)⟩,⟨Z1203,Z4288,Z1203,Z1203⟩,⟨Z2112,Z5488,Z2112,Z2112⟩,⟨Z2686,(R Z7098 u85 85),Z2686,Z2686⟩⟩,⟨⟨(R Z612 u68 68),Z3496,Z7757,(R Z612 u68 68)⟩,⟨(R u27 Z1403 27),Z4552,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z5863,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2833,Z7207,Z2833,Z2833⟩⟩,⟨⟨Z774,Z3716,Z774,Z774⟩,⟨Z1623,Z4950,Z1623,Z1623⟩,⟨Z2439,Z6370,Z2439,Z2439⟩,⟨(R u121 Z2934 121),Z7354,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z3193 94),(R Z7495 u85 85),(R u65 Z31 65)⟩,⟨Z985,Z4076,Z985,Z985⟩,⟨(R u101 Z1899 101),Z5357,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2619,(R Z7040 u85 85),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z411 1),Z3309,(R Z7644 u88 88),(R u1 Z411 1)⟩,⟨(R u8 Z1221 8),Z4344,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2158 108),Z5578,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u37 Z2710 37),(R Z7117 u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z669 u69 69),Z3547,Z7788,(R Z669 u69 69)⟩,⟨(R Z1470 u30 30),Z4612,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2350,Z6134,Z2350,Z2350⟩,⟨Z2856,Z7248,Z2856,Z2856⟩⟩,⟨⟨Z793,Z3758,Z793,Z793⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5077,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2469,(R Z6432 u85 85),Z2469,Z2469⟩,⟨(R u57 Z2951 57),Z7402,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3240,Z7528,(R u65 Z71 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4152,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u37 Z1971 37),Z5383,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2651,Z7059,Z2651,Z2651⟩⟩,⟨⟨Z481,Z3351,(R Z7663 u88 88),Z481⟩,⟨Z1347,Z4407,Z1347,Z1347⟩,⟨(R u108 Z2251 108),Z5750,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2770,Z7147,Z2770,Z2770⟩⟩,⟨⟨(R u70 Z706 70),Z3593,Z7814,(R u70 Z706 70)⟩,⟨(R u94 Z1542 94),Z4668,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2381 u102 102),Z6224,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z2872,Z7279,Z2872,Z2872⟩⟩,⟨⟨(R Z825 u72 72),Z3806,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1761 u102 102),Z5175,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2516 121),(R Z6474 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7421 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3269,Z7562,(R u4 Z161 4)⟩,⟨Z1151,Z4244,Z1151,Z1151⟩,⟨(R u8 Z2030 8),Z5407,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2667,Z7079,Z2667,Z2667⟩⟩,⟨⟨(R u27 Z531 27),Z3439,(R Z7685 u88 88),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z4480,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),Z5785,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z2800 u102 102),Z7170,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z747,Z3645,Z747,Z747⟩,⟨(R u27 Z1566 27),Z4724,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2415,Z6314,Z2415,Z2415⟩,⟨Z2899,Z7316,Z2899,Z2899⟩⟩,⟨⟨Z897,Z3830,Z897,Z897⟩,⟨(R u4 Z1822 4),Z5309,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2563,Z6556,Z2563,Z2563⟩,⟨(R u108 Z3094 108),Z7450,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3155,Z7480,(R u1 Z13 1)⟩,⟨Z936,Z3880,Z936,Z936⟩,⟨(R u37 Z1875 37),Z5338,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2590,Z6654,Z2590,Z2590⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3295,(R Z7602 u85 85),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1208,Z4299,Z1208,Z1208⟩,⟨Z2135,Z5532,Z2135,Z2135⟩,⟨Z2690,(R Z7103 u85 85),Z2690,Z2690⟩⟩,⟨⟨Z634,Z3512,Z7763,Z634⟩,⟨(R u91 Z1423 91),Z4568,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z5872,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2839,(R Z7217 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z778,Z3724,Z778,Z778⟩,⟨(R Z1629 u30 30),Z4978,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2449,Z6388,Z2449,Z2449⟩,⟨(R u121 Z2939 121),Z7362,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3200 94),(R Z7504 u88 88),Z35⟩,⟨Z1002,Z4092,Z1002,Z1002⟩,⟨(R u37 Z1907 37),Z5363,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2630,Z7045,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z441 65),Z3313,(R Z7649 u88 88),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4360,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z5671,Z2170,Z2170⟩,⟨(R u101 Z2732 101),Z7132,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z675,Z3566,Z7795,Z675⟩,⟨(R u94 Z1529 94),Z4628,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2354,Z6150,Z2354,Z2354⟩,⟨Z2860,Z7254,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z797 8),Z3764,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2473 108),(R Z6446 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u57 Z2955 57),Z7407,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3247,Z7538,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1066,Z4180,Z1066,Z1066⟩,⟨(R u101 Z1985 101),Z5391,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2655,Z7065,Z2655,Z2655⟩⟩,⟨⟨Z497,Z3359,(R Z7673 u88 88),Z497⟩,⟨(R u27 Z1363 27),Z4420,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),Z5767,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2776,Z7151,Z2776,Z2776⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z3615,Z7834,(R u94 (R u70 Z711 70) 94)⟩,⟨(R u94 Z1546 94),Z4676,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2389,(R Z6248 u88 88),Z2389,Z2389⟩,⟨Z2876,(R Z7295 u88 88),Z2876,Z2876⟩⟩,⟨⟨Z830,Z3814,Z830,Z830⟩,⟨Z1773,Z5179,Z1773,Z1773⟩,⟨Z2537,(R Z6480 u88 88),Z2537,Z2537⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7426 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3273,(R (R Z7570 u85 85) u88 88),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1164,Z4260,Z1164,Z1164⟩,⟨Z2045,Z5414,Z2045,Z2045⟩,⟨Z2674,(R Z7083 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u91 Z554 91),Z3446,Z7735,(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z4500,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),Z5829,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2805 u102 102),Z7178,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z753,Z3665,Z753,Z753⟩,⟨(R u91 Z1580 91),Z4915,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2421,Z6330,Z2421,Z2421⟩,⟨(R Z2909 u88 88),(R Z7324 u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z904,Z3841,Z904,Z904⟩,⟨Z1830,Z5316,Z1830,Z1830⟩,⟨Z2571,Z6564,Z2571,Z2571⟩,⟨Z3100,Z7455,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3172,Z7484,(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z3885,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1881 37),Z5345,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2594,Z6690,Z2594,Z2594⟩⟩,⟨⟨(R u8 Z362 8),Z3299,(R Z7609 u85 85),(R u8 Z362 8)⟩,⟨Z1212,Z4304,Z1212,Z1212⟩,⟨(R u108 Z2144 108),Z5545,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2694,(R Z7108 u88 88),Z2694,Z2694⟩⟩,⟨⟨Z643,Z3522,Z7767,Z643⟩,⟨(R u91 Z1427 91),Z4584,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨Z2843,(R Z7229 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z783,Z3746,Z783,Z783⟩,⟨(R u94 Z1635 94),Z5020,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2460 u44 44),Z6398,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u121 Z2943 121),Z7373,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z3204 94),(R Z7509 u88 88),(R u1 Z43 1)⟩,⟨Z1011,Z4108,Z1011,Z1011⟩,⟨(R u37 Z1913 37),Z5371,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2642,Z7050,Z2642,Z2642⟩⟩,⟨⟨Z462,Z3317,(R Z7654 u88 88),Z462⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4376,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),Z5733,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2748 u85 85),Z7136,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3572,Z7806,(R (R Z697 u6 6) u30 30)⟩,⟨(R u94 Z1533 94),Z4644,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2359,Z6162,Z2359,Z2359⟩,⟨Z2864,Z7262,Z2864,Z2864⟩⟩,⟨⟨Z809,Z3783,Z809,Z809⟩,⟨Z1733,Z5086,Z1733,Z1733⟩,⟨Z2477,(R Z6460 u88 88),Z2477,Z2477⟩,⟨(R u121 Z2975 121),(R (R Z7411 u85 85) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3260,Z7543,(R u65 Z127 65)⟩,⟨Z1099,Z4200,Z1099,Z1099⟩,⟨(R u101 Z1995 101),Z5399,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2659,(R Z7069 u85 85),Z2659,Z2659⟩⟩,⟨⟨Z506,Z3412,(R Z7677 u88 88),Z506⟩,⟨(R u27 Z1377 27),Z4444,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),Z5774,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2780,Z7161,Z2780,Z2780⟩⟩,⟨⟨(R u70 Z715 70),Z3632,Z7841,(R u70 Z715 70)⟩,⟨(R u94 Z1551 94),Z4692,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2403,Z6282,Z2403,Z2403⟩,⟨Z2886,Z7301,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z859 65),Z3820,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,Z5190,Z1812,Z1812⟩,⟨Z2547,(R Z6486 u88 88),Z2547,Z2547⟩,⟨(R Z3073 u44 44),(R Z7431 u88 88),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3277,(R (R Z7575 u85 85) u88 88),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1194,Z4265,Z1194,Z1194⟩,⟨(R (R Z2060 u72 72) u102 102),Z5421,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2678,Z7089,Z2678,Z2678⟩⟩,⟨⟨Z565,Z3456,Z7742,Z565⟩,⟨Z1394,Z4520,Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z5848,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2815,(R Z7190 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z759,Z3689,Z759,Z759⟩,⟨(R u91 Z1590 91),Z4941,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,Z6342,Z2430,Z2430⟩,⟨(R u57 Z2917 57),(R Z7335 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z909,Z3860,Z909,Z909⟩,⟨Z1845,Z5325,Z1845,Z1845⟩,⟨Z2578,Z6590,Z2578,Z2578⟩,⟨(R u57 Z3111 57),Z7462,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3182 u30 30),Z7488,(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4060,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),Z5350,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2606,Z6706,Z2606,Z2606⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3304,(R Z7620 u85 85),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1217 8),Z4316,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2154 108),Z5568,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2698,(R Z7113 u88 88),Z2698,Z2698⟩⟩,⟨⟨Z648,Z3539,Z7773,Z648⟩,⟨Z1447,Z4596,Z1447,Z1447⟩,⟨Z2342,(R Z6122 u88 88),Z2342,Z2342⟩,⟨Z2852,(R Z7234 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z788 8),Z3752,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1648 94),Z5041,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2465,(R Z6412 u85 85),Z2465,Z2465⟩,⟨(R u57 Z2947 57),Z7392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3232,Z7523,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1037 u88 88),Z4128,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1961 37),Z5378,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2647,Z7054,Z2647,Z2647⟩⟩,⟨⟨Z472,Z3327,(R Z7658 u88 88),Z472⟩,⟨(R Z1330 u30 30),Z4392,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2201 108),Z5737,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2762,Z7141,Z2762,Z2762⟩⟩,⟨⟨Z701,Z3578,Z7810,Z701⟩,⟨(R u94 Z1538 94),Z4659,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2376 u102 102),Z6194,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z2868,Z7269,Z2868,Z2868⟩⟩,⟨⟨Z816,Z3789,Z816,Z816⟩,⟨Z1737,Z5142,Z1737,Z1737⟩,⟨Z2481,(R Z6464 u88 88),Z2481,Z2481⟩,⟨(R u121 Z2980 121),(R Z7417 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3265,Z7554,(R u8 (R u4 Z153 4) 8)⟩,⟨(R u94 Z1139 94),Z4228,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1999 101),Z5403,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2663,Z7074,Z2663,Z2663⟩⟩,⟨⟨Z510,Z3420,(R Z7681 u88 88),Z510⟩,⟨(R u91 Z1381 91),Z4460,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),Z5779,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2790,Z7166,Z2790,Z2790⟩⟩,⟨⟨Z726,Z3639,Z726,Z726⟩,⟨(R u27 Z1559 27),Z4708,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2409,(R Z6300 u85 85),Z2409,Z2409⟩,⟨Z2891,Z7305,Z2891,Z2891⟩⟩,⟨⟨Z885,Z3824,Z885,Z885⟩,⟨Z1817,Z5231,Z1817,Z1817⟩,⟨Z2557,Z6537,Z2557,Z2557⟩,⟨(R Z3077 u44 44),Z7445,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3281,(R Z7589 u85 85),(R u8 Z308 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4272,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5428,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2682,Z7093,Z2682,Z2682⟩⟩,⟨⟨(R u108 Z598 108),Z3488,Z7746,(R u108 Z598 108)⟩,⟨(R u27 Z1398 27),Z4536,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5852,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2827,Z7198,Z2827,Z2827⟩⟩,⟨⟨Z770,Z3694,Z770,Z770⟩,⟨(R u91 Z1597 91),Z4946,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,(R Z6354 u88 88),Z2434,Z2434⟩,⟨(R u121 Z2930 121),(R Z7340 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z927,Z3864,Z927,Z927⟩,⟨Z1850,Z5329,Z1850,Z1850⟩,⟨Z2582,Z6608,Z2582,Z2582⟩,⟨(R u121 Z3136 121),Z7466,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3144 121),Z7477,(R u1 Z7 1)⟩,⟨Z933,Z3876,Z933,Z933⟩,⟨(R u108 Z1861 108),Z5335,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2587,Z6622,Z2587,Z2587⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3292,(R Z7595 u85 85),(R (R Z349 u69 69) u72 72)⟩,⟨(R u8 Z1204 8),Z4291,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2117,Z5489,Z2117,Z2117⟩,⟨Z2687,(R Z7099 u85 85),Z2687,Z2687⟩⟩,⟨⟨Z618,Z3508,Z7759,Z618⟩,⟨(R u27 Z1404 27),Z4556,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z5869,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2834,Z7211,Z2834,Z2834⟩⟩,⟨⟨Z775,Z3718,Z775,Z775⟩,⟨Z1626,Z4951,Z1626,Z1626⟩,⟨Z2443,Z6372,Z2443,Z2443⟩,⟨(R u121 Z2935 121),Z7356,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z3194 94),(R Z7497 u85 85),(R u65 Z32 65)⟩,⟨Z989,Z4080,Z989,Z989⟩,⟨(R u101 Z1901 101),Z5360,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2621,(R Z7041 u88 88),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z415 1),Z3310,(R Z7646 u88 88),(R u1 Z415 1)⟩,⟨Z1223,Z4348,Z1223,Z1223⟩,⟨(R u108 Z2159 108),Z5583,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u37 Z2716 37),Z7128,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z670 u69 69),Z3550,Z7789,(R Z670 u69 69)⟩,⟨(R Z1499 u85 85),Z4616,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2351,Z6138,Z2351,Z2351⟩,⟨Z2857,Z7249,Z2857,Z2857⟩⟩,⟨⟨(R u8 Z794 8),Z3760,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5078,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2470,(R Z6434 u85 85),Z2470,Z2470⟩,⟨(R u57 Z2952 57),Z7403,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z88,Z3241,Z7529,Z88⟩,⟨Z1044,Z4156,Z1044,Z1044⟩,⟨(R u37 Z1972 37),Z5384,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2652,Z7060,Z2652,Z2652⟩⟩,⟨⟨Z482,Z3352,(R Z7664 u88 88),Z482⟩,⟨(R u94 Z1350 94),Z4408,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2252 108),Z5751,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2771,Z7148,Z2771,Z2771⟩⟩,⟨⟨(R u94 Z707 94),Z3595,Z7815,(R u94 Z707 94)⟩,⟨(R u94 Z1543 94),Z4669,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2382,Z6234,Z2382,Z2382⟩,⟨Z2873,Z7287,Z2873,Z2873⟩⟩,⟨⟨(R Z827 u72 72),Z3810,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1763 u102 102),Z5176,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2519 121),(R Z6475 u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7422 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3270,Z7565,(R u4 Z165 4)⟩,⟨Z1152,Z4248,Z1152,Z1152⟩,⟨(R u8 Z2031 8),Z5408,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2668,Z7080,Z2668,Z2668⟩⟩,⟨⟨(R u91 Z544 91),Z3441,(R Z7686 u88 88),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z4488,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),Z5786,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z2802 u102 102),Z7171,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z749,Z3649,Z749,Z749⟩,⟨(R u27 Z1570 27),Z4728,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2416,Z6318,Z2416,Z2416⟩,⟨Z2902,Z7317,Z2902,Z2902⟩⟩,⟨⟨Z898,Z3833,Z898,Z898⟩,⟨Z1824,Z5313,Z1824,Z1824⟩,⟨Z2565,Z6558,Z2565,Z2565⟩,⟨(R u108 Z3095 108),Z7451,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3158,Z7481,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z3881,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1876 37),Z5339,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2591,Z6676,Z2591,Z2591⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3296,(R Z7604 u85 85),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u8 Z1209 8),Z4300,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2137,Z5536,Z2137,Z2137⟩,⟨Z2691,(R Z7104 u85 85),Z2691,Z2691⟩⟩,⟨⟨Z637,Z3517,Z7764,Z637⟩,⟨(R u91 Z1424 91),Z4572,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6102,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2840,(R Z7219 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z779 8),Z3742,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1630 u30 30),Z4988,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2450,Z6390,Z2450,Z2450⟩,⟨(R u121 Z2940 121),Z7367,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3201,(R Z7506 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1003 4),Z4096,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1908 37),Z5366,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2632,Z7047,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3314,(R Z7650 u88 88),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4364,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,Z5715,Z2181,Z2181⟩,⟨(R u101 Z2734 101),Z7133,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z678,Z3568,Z7803,Z678⟩,⟨(R u94 Z1530 94),Z4632,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2355,Z6154,Z2355,Z2355⟩,⟨Z2861,Z7257,Z2861,Z2861⟩⟩,⟨⟨Z804,Z3775,Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5083,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2474 108),(R Z6454 u88 88),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u57 Z2956 57),Z7408,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3257,Z7540,(R u1 Z101 1)⟩,⟨Z1067,Z4184,Z1067,Z1067⟩,⟨(R u101 Z1986 101),Z5393,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2656,Z7066,Z2656,Z2656⟩⟩,⟨⟨Z501,Z3382,(R Z7674 u88 88),Z501⟩,⟨(R u27 Z1364 27),Z4428,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),Z5768,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2777,Z7158,Z2777,Z2777⟩⟩,⟨⟨(R u70 Z712 70),Z3616,Z7836,(R u70 Z712 70)⟩,⟨(R u94 Z1547 94),Z4680,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2391,Z6262,Z2391,Z2391⟩,⟨Z2877,Z7297,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z836 1),Z3816,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1775,Z5180,Z1775,Z1775⟩,⟨Z2541,(R Z6482 u88 88),Z2541,Z2541⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7428 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3274,(R (R Z7572 u85 85) u88 88),(R u70 Z290 70)⟩,⟨Z1170,Z4261,Z1170,Z1170⟩,⟨Z2054,Z5415,Z2054,Z2054⟩,⟨Z2675,Z7085,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z555 91),Z3447,Z7737,(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z4504,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),Z5843,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2806,Z7180,Z2806,Z2806⟩⟩,⟨⟨Z754,Z3666,Z754,Z754⟩,⟨(R u91 Z1584 91),Z4921,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,Z6334,Z2424,Z2424⟩,⟨(R Z2910 u88 88),(R Z7329 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z906,Z3854,Z906,Z906⟩,⟨(R u4 Z1831 4),Z5320,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2573,Z6566,Z2573,Z2573⟩,⟨Z3105,Z7456,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3175,Z7485,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z3910,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1883 37),Z5346,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2597,Z6692,Z2597,Z2597⟩⟩,⟨⟨(R u8 Z363 8),Z3300,(R Z7610 u85 85),(R u8 Z363 8)⟩,⟨(R u8 Z1213 8),Z4308,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2145 108),Z5546,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2695,(R Z7109 u88 88),Z2695,Z2695⟩⟩,⟨⟨Z644,Z3524,Z7770,Z644⟩,⟨(R u91 Z1428 91),Z4585,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z6114,Z2332,Z2332⟩,⟨Z2845,(R Z7230 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z784,Z3747,Z784,Z784⟩,⟨Z1642,Z5036,Z1642,Z1642⟩,⟨(R Z2461 u44 44),(R (R Z6402 u85 85) u88 88),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u121 Z2944 121),Z7374,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3205,(R Z7510 u88 88),(R u1 Z44 1)⟩,⟨Z1019,Z4112,Z1019,Z1019⟩,⟨Z1958,Z5372,Z1958,Z1958⟩,⟨Z2644,Z7051,Z2644,Z2644⟩⟩,⟨⟨Z465,Z3321,(R Z7655 u88 88),Z465⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4380,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2195 u44 44),Z5734,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2753,Z7137,Z2753,Z2753⟩⟩,⟨⟨Z698,Z3574,Z7807,Z698⟩,⟨(R u94 Z1534 94),Z4648,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2367,Z6166,Z2367,Z2367⟩,⟨Z2865,Z7266,Z2865,Z2865⟩⟩,⟨⟨Z810,Z3784,Z810,Z810⟩,⟨Z1734,Z5087,Z1734,Z1734⟩,⟨(R u108 Z2478 108),(R Z6461 u88 88),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u121 Z2976 121),(R Z7413 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3262,Z7544,(R u65 Z129 65)⟩,⟨Z1102,Z4212,Z1102,Z1102⟩,⟨(R u101 Z1996 101),Z5400,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2660,(R Z7070 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z507,Z3415,(R Z7678 u88 88),Z507⟩,⟨(R u91 Z1378 91),Z4448,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),Z5775,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2781,Z7163,Z2781,Z2781⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z3633,Z7845,(R u94 (R u70 Z717 70) 94)⟩,⟨Z1553,Z4696,Z1553,Z1553⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z2887,Z7302,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z866 65),Z3821,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z5191,Z1813,Z1813⟩,⟨Z2551,(R Z6490 u88 88),Z2551,Z2551⟩,⟨Z3074,(R Z7432 u88 88),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3278,(R (R Z7576 u85 85) u88 88),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4267,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5425,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2679,Z7090,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z570 4),Z3463,Z7743,(R u4 Z570 4)⟩,⟨(R u27 Z1395 27),Z4524,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z5849,Z2276,Z2276⟩,⟨Z2816,Z7192,Z2816,Z2816⟩⟩,⟨⟨Z760,Z3690,Z760,Z760⟩,⟨(R u91 Z1591 91),Z4943,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,Z6346,Z2431,Z2431⟩,⟨(R u57 Z2918 57),(R Z7337 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z920,Z3861,Z920,Z920⟩,⟨(R u108 Z1846 108),Z5326,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2579,Z6605,Z2579,Z2579⟩,⟨(R u57 Z3112 57),Z7463,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3183 u30 30),(R (R Z7489 u85 85) u88 88),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4064,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z5351,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2615,Z7037,Z2615,Z2615⟩⟩,⟨⟨(R u8 Z373 8),Z3305,(R Z7626 u85 85),(R u8 Z373 8)⟩,⟨(R u8 Z1218 8),Z4320,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2155 108),Z5572,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2699,(R Z7114 u88 88),Z2699,Z2699⟩⟩,⟨⟨(R Z665 u69 69),Z3540,Z7774,(R Z665 u69 69)⟩,⟨Z1461,Z4600,Z1461,Z1461⟩,⟨Z2345,(R Z6124 u88 88),Z2345,Z2345⟩,⟨Z2853,(R Z7235 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z789,Z3754,Z789,Z789⟩,⟨Z1651,Z5066,Z1651,Z1651⟩,⟨(R u108 Z2466 108),(R Z6418 u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u57 Z2948 57),(R Z7398 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3233,Z7525,(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4132,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u37 Z1962 37),Z5379,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2648,(R Z7055 u85 85),Z2648,Z2648⟩⟩,⟨⟨Z475,Z3337,(R Z7659 u88 88),Z475⟩,⟨Z1331,Z4396,Z1331,Z1331⟩,⟨(R u108 Z2205 108),Z5747,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2764,Z7142,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z702 70),Z3579,Z7811,(R u70 Z702 70)⟩,⟨(R u94 Z1539 94),Z4660,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2377 u102 102),Z6196,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z2869,Z7270,Z2869,Z2869⟩⟩,⟨⟨Z819,Z3793,Z819,Z819⟩,⟨Z1754,Z5156,Z1754,Z1754⟩,⟨Z2485,(R Z6470 u88 88),Z2485,Z2485⟩,⟨(R u121 Z2981 121),(R Z7418 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3266,Z7557,(R u8 (R u4 Z158 4) 8)⟩,⟨(R u70 Z1140 70),Z4232,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z2000 101),Z5404,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2664,Z7076,Z2664,Z2664⟩⟩,⟨⟨Z511,Z3432,(R Z7682 u88 88),Z511⟩,⟨(R u91 Z1382 91),Z4464,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),Z5780,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2792,Z7167,Z2792,Z2792⟩⟩,⟨⟨Z728,Z3641,Z728,Z728⟩,⟨(R u27 Z1560 27),Z4712,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2411,(R Z6302 u88 88),Z2411,Z2411⟩,⟨Z2893,Z7306,Z2893,Z2893⟩⟩,⟨⟨Z892,Z3825,Z892,Z892⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨Z2558,Z6538,Z2558,Z2558⟩,⟨Z3089,Z7447,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z326,Z3282,(R Z7591 u85 85),Z326⟩,⟨(R Z1199 u88 88),Z4276,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2096 121),Z5467,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2683,Z7094,Z2683,Z2683⟩⟩,⟨⟨Z603,Z3489,Z7747,Z603⟩,⟨(R u27 Z1399 27),Z4540,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),Z5853,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2829,Z7199,Z2829,Z2829⟩⟩,⟨⟨Z771,Z3708,Z771,Z771⟩,⟨(R u91 Z1598 91),Z4947,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R Z6356 u88 88),Z2435,Z2435⟩,⟨(R u121 Z2931 121),(R Z7341 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z928,Z3866,Z928,Z928⟩,⟨(R u108 Z1852 108),Z5330,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2583,Z6610,Z2583,Z2583⟩,⟨(R u121 Z3137 121),Z7467,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36192 ok36192)
