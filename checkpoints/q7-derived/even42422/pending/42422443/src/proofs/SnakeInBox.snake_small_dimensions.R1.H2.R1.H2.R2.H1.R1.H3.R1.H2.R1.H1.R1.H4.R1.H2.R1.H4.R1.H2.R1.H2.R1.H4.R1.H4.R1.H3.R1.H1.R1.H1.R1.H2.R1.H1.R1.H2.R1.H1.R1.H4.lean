import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 4094042157) (lf 8855301948771138011194) (lf 4094042157) (lf 4094042157)) (node (lf 1744981) (lf 8781532965983954173972) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 900812294652502148) (lf 136352864600136) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030833321) (lf 103363220307976) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441861148) (lf 1802332) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358969585)) (node (node (lf 88520954912905) (lf 8412499009715336232988) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311917) (lf 96766418878476) (lf 68723839311917) (lf 68723839311917)) (node (lf 1603345246266892386) (lf 120958090969136) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3424567)) (node (node (lf 123708011454621) (lf 9297996775047603634216) (lf 123708011454621) (lf 123708011454621)) (node (lf 811075) (lf 120955809267726) (lf 811075) (lf 811075)) (node (lf 70926084202545) (lf 129756331606096) (lf 70926084202545) (lf 70926084202545)) (lf 3424615))) (node (node (node (lf 1089541) (lf 95668786282536) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9298167925027583557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 9445723839029763080212) (lf 121510330671253) (lf 121510330671253)) (lf 139105067180253)) (node (node (lf 1215997190170861574) (lf 136354475212896) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443220149) (lf 7231916385199915925512) (lf 16443220149) (lf 16443220149)) (node (lf 69825498701855) (lf 96767761055776) (lf 69825498701855) (lf 69825498701855)) (lf 3383707)) (node (node (lf 51129237020685) (lf 8855337961075482624028) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592315) (lf 7231916387398939181068) (lf 4362592315) (lf 4362592315)) (node (lf 130857387704486) (lf 8707854098070271393852) (lf 130857387704486) (lf 130857387704486)) (lf 3260741)) (node (node (lf 15369412771) (lf 9372080988917983051816) (lf 15369412771) (lf 15369412771)) (node (lf 12027736550504384708614) (lf 8191237152325639897102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141303419117745) (lf 140753327095916) (lf 141303419117745) (lf 141303419117745)) (lf 3391859))) (node (node (node (lf 1613957) (lf 131952938975276) (lf 1613957) (lf 1613957)) (node (lf 7449468943) (lf 9372026971011221946454) (lf 7449468943) (lf 7449468943)) (node (lf 15101239497) (lf 108863462883376) (lf 15101239497) (lf 15101239497)) (lf 141304358887615)) (node (node (lf 83418980840616371656237060) (lf 6346391615862070296604) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 8707754990291166740488) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 8117504229121800667168) (lf 70925010329633) (lf 70925010329633)) (lf 3326223)) (node (node (lf 990895282853224588) (lf 9150593952646429409308) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 7674737324360576057356) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 8191345268403510935620) (lf 68726792429613) (lf 68726792429613)) (lf 3342673)) (node (node (lf 6912548903) (lf 9150449846254446313516) (lf 6912548903) (lf 6912548903)) (node (lf 936859236700815496) (lf 140747018862606) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007157) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 105565599039546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688749) (lf 8117197971152999383048) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255152219) (lf 1605700) (lf 8255152219) (lf 8255152219)) (lf 70927023743073)) (node (node (lf 14429642899) (lf 9297915703657241051164) (lf 14429642899) (lf 14429642899)) (node (lf 16778772667) (lf 140746616209416) (lf 16778772667) (lf 16778772667)) (node (lf 141302345474257) (lf 7674728336952530599984) (lf 141302345474257) (lf 141302345474257)) (lf 3457321)) (node (node (lf 999903581619609750) (lf 7822194193255813709854) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557105825) (lf 129751768203276) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929839) (lf 8707854103567829532742) (lf 62129856929839) (lf 62129856929839)) (lf 3342685)) (node (node (lf 1333096278779019272) (lf 9372080991117006307372) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1712209) (lf 7231916391796985692180) (lf 1712209) (lf 1712209)) (lf 16980549813) (lf 85772107743256)))) (node (node (node (node (lf 286727) (lf 92369580261406) (lf 286727) (lf 286727)) (node (lf 7315365933) (lf 9298113878533520130106) (lf 7315365933) (lf 7315365933)) (node (lf 51132995510293) (lf 108861583835156) (lf 51132995510293) (lf 51132995510293)) (lf 68727732019293)) (node (node (lf 147337511141389) (lf 125358553464916) (lf 147337511141389) (lf 147337511141389)) (node (lf 8855301943827497320616) (lf 122054918258696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218653) (lf 1818718) (lf 139103322218653) (lf 139103322218653)) (lf 141304224751809)) (node (node (lf 101715631349897) (lf 6862999529118679597084) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187765) (lf 114358605185036) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789637) (lf 8781650074967428808752) (lf 15369789637) (lf 15369789637)) (lf 3359035)) (node (node (lf 8265006124671624773784) (lf 8486457129393218813992) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953868501719538221060) (lf 6936696425724523053070) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129722499121) (lf 122060555403356) (lf 62129722499121) (lf 62129722499121)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884109) (lf 9372026958916594040896) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967038163) (lf 130851816718356) (lf 14967038163) (lf 14967038163)) (lf 141304224522429)) (node (node (lf 14161191059) (lf 138553766936676) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 96766150443016) (lf 1564857) (lf 1564857)) (node (lf 12913288357932669026390) (lf 7305793446681575456800) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3326217)) (node (node (lf 88521223348365) (lf 8265096193911231774748) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228243487) (lf 8707655913298387664908) (lf 4228243487) (lf 4228243487)) (node (lf 7315742819) (lf 140750105870396) (lf 7315742819) (lf 7315742819)) (lf 3211591)) (node (node (lf 12148121733) (lf 6862999537914772619308) (lf 12148121733) (lf 12148121733)) (node (lf 44535120453701) (lf 8117459183229922230286) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011597390000) (lf 3539315))) (node (node (node (lf 4764803079) (lf 105564793733166) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155279) (lf 9372081019704308629600) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295834777) (lf 1441840) (lf 14295834777) (lf 14295834777)) (lf 1153061709118554302)) (node (node (lf 117110136316053) (lf 8855148809891132719132) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 8191291192222633558024) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8707854082677108604960) (lf 70925010214945) (lf 70925010214945)) (lf 3375385)) (node (node (lf 18144022421519) (lf 9150611967044938924060) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862567473) (lf 8707754992490189996044) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788191944845590572) (lf 122058944790596) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490133)) (node (node (lf 11745419427) (lf 8855337969871575646252) (lf 11745419427) (lf 11745419427)) (node (lf 181426532859970) (lf 103364025614356) (lf 181426532859970) (lf 181426532859970)) (lf 8121131061) (lf 3539325))) (node (node (node (lf 9740205143286557491204) (lf 131953878499386) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416605737) (lf 6493893499862860808200) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555817045) (lf 120959567364166) (lf 53332555817045) (lf 53332555817045)) (lf 70926889590881)) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 7305550241306580729868) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101206689) (lf 8707746005082144538672) (lf 15101206689) (lf 15101206689)) (lf 3195179)) (node (node (lf 18144022470681) (lf 9298113863140357341214) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 9445804899425009385484) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438324271) (lf 8781650087062056714310) (lf 69826438324271) (lf 69826438324271)) (lf 3318163)) (node (node (lf 97318121824393) (lf 9150539919346505515054) (lf 97318121824393) (lf 97318121824393)) (node (lf 184725470322760) (lf 8191147083631627206676) (lf 184725470322760) (lf 184725470322760)) (lf 2039929) (lf 92369446043676)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658348077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926672416781) (lf 9150666026733141884986) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916741) (lf 8191291198819703324692) (lf 14295916741) (lf 14295916741)) (lf 68727329366109)) (node (node (lf 11543879812) (lf 123159664394326) (lf 11543879812) (lf 11543879812)) (node (lf 1080969475564863656) (lf 6936696422425988169736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 138553499295900) (lf 1949806) (lf 138553499295900) (lf 138553499295900)) (lf 141303419248833)) (node (node (lf 6789122479188201341064) (lf 7379535384781250838556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547845) (lf 7305793462074738245692) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 1335331) (lf 9371900844932887904296) (lf 1335331) (lf 1335331)) (node (lf 125358554284229) (lf 8117360104038119899150) (lf 125358554284229) (lf 125358554284229)) (node (lf 141303419363565) (lf 130856648556636) (lf 141303419363565) (lf 141303419363565)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 98967589650476) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 8855464092651374805076) (lf 4228259887) (lf 4228259887)) (node (lf 14430150857) (lf 9445804903823055896596) (lf 14430150857) (lf 14430150857)) (lf 9445872513900345000124)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564823) (lf 7305793433487435923464) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 107762877497376) (lf 140202833862815) (lf 140202833862815)) (lf 3260685)) (node (node (lf 121506840682637) (lf 9298113862040845713436) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 103363488743436) (lf 12953575599) (lf 12953575599)) (node (lf 909419) (lf 8707755023276515573828) (lf 909419) (lf 909419)) (lf 3260747)) (node (node (lf 1026919682631073954) (lf 9297969755648862617644) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 13490512069) (lf 114358739402766) (lf 13490512069) (lf 13490512069)) (lf 811091) (lf 3424633))) (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410598) (lf 9372063014101892137072) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711950489) (lf 108864268189756) (lf 16711950489) (lf 16711950489)) (lf 2105473)) (node (node (lf 7822230218758660702340) (lf 6346436651858344083484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 120955406614536) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 129753110380576) (lf 141302345490653) (lf 141302345490653)) (lf 3490077)) (node (node (lf 52231030431759) (lf 9150620974244193681436) (lf 52231030431759) (lf 52231030431759)) (node (lf 96718788228421268288241696) (lf 114358605185036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138554573168868) (lf 129755526299716) (lf 138554573168868) (lf 138554573168868)) (lf 3473751)) (node (node (lf 15503515783) (lf 9298113870836938735660) (lf 15503515783) (lf 15503515783)) (node (lf 1712271) (lf 1212436) (lf 1712271) (lf 1712271)) (lf 7852564565) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 123158187999296) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124826914795126824) (lf 5903624711100845686792) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51133398294557) (lf 140750776959046) (lf 51133398294557) (lf 51133398294557)) (lf 70926889394241)) (node (node (lf 31338296188937) (lf 8264916049926136627228) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860085) (lf 9445372553860781031436) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181475939) (lf 8191246178216592326704) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 53328528777241) (lf 9372080983420424912926) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 7674512145478718750734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503584177088541573166) (lf 140750776959046) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3514795)) (node (node (lf 101716705222793) (lf 9372080992216517935150) (lf 101716705222793) (lf 101716705222793)) (node (lf 131956429430984) (lf 103364025614356) (lf 131956429430984) (lf 131956429430984)) (lf 206716776947768) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 9372062984415078187066) (lf 11879686285) (lf 11879686285)) (node (lf 16443482325) (lf 9445669795834234535956) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672121417788)) (node (node (lf 1215997190170861574) (lf 139652339056726) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1387172460663054356) (lf 87970057289736) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 69825498701915) (lf 140753461313646) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 33537319477261) (lf 8855274910680699322396) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401697964) (lf 8117288045344570212364) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1612349146651181094) (lf 8117459208518689669180) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3547567)) (node (node (lf 1859747) (lf 9150666016837537234984) (lf 1859747) (lf 1859747)) (node (lf 125358554259588) (lf 8117414147233648443406) (lf 125358554259588) (lf 125358554259588)) (node (lf 132507191877809) (lf 130856782774366) (lf 132507191877809) (lf 132507191877809)) (lf 3309935))) (node (node (node (lf 1155205) (lf 116559775957036) (lf 1155205) (lf 1155205)) (node (lf 61026184060943) (lf 9372026969911710318676) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255833) (lf 122056528871456) (lf 15101255833) (lf 15101255833)) (lf 70927023726687)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 8781532959386884407304) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 108862389141536) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 121508719730837) (lf 9298122869240100470812) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 8191237151226128269324) (lf 12819325087) (lf 12819325087)) (node (lf 62129722712109) (lf 8191291225207982391364) (lf 62129722712109) (lf 62129722712109)) (lf 3211601)) (node (node (lf 1026919682631073924) (lf 9297996777246626889772) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 14027399365) (lf 8707854072781503954958) (lf 14027399365) (lf 14027399365)) (lf 2056419) (lf 3539321))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 76974940848136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1117015867253129368) (lf 108864805060676) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841345)) (node (node (lf 2080579607) (lf 8264898035527627112476) (lf 2080579607) (lf 2080579607)) (node (lf 12752224443) (lf 8781650052977196253192) (lf 12752224443) (lf 12752224443)) (node (lf 15101321377) (lf 9445804910420125663264) (lf 15101321377) (lf 15101321377)) (lf 3277089)) (node (node (lf 122606352326799) (lf 9372026939125384740892) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744817) (lf 8707854071681992327180) (lf 141300197744817) (lf 141300197744817)) (node (lf 138554371768492) (lf 114362497499206) (lf 138554371768492) (lf 138554371768492)) (lf 3195229)) (node (node (lf 31339370061833) (lf 9371954890327439704108) (lf 31339370061833) (lf 31339370061833)) (node (lf 1958111) (lf 7231844334202947633172) (lf 1958111) (lf 1958111)) (lf 16712114405) (lf 3309953))) (node (node (node (lf 900803497552822404) (lf 139650862661696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 81372987424776) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 129756331606096) (lf 68725987057693) (lf 68725987057693)) (lf 70926084087873)) (node (node (lf 84122774184073) (lf 9150359765465805717532) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977645) (lf 81373255860236) (lf 35738221977645) (lf 35738221977645)) (node (lf 126459139874978) (lf 8191291214212866113584) (lf 126459139874978) (lf 126459139874978)) (lf 3473717)) (node (node (lf 106113677910173) (lf 9297942731852075089960) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602263833815416992) (lf 103363622961166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084202605) (lf 8707854109065387671632) (lf 70926084202605) (lf 70926084202605)) (lf 3457381)) (node (node (lf 1342130966160048162) (lf 8855301945472603127860) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 7674728321559367811092) (lf 14430150867) (lf 14430150867)) (lf 8389615675) (lf 117658213859356))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 9298059835337991585850) (lf 3288702989) (lf 3288702989)) (node (lf 51132995625029) (lf 9445615752638705991700) (lf 51132995625029) (lf 51132995625029)) (lf 17114816699)) (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 107761266884616) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492372788973043740) (lf 129757136912476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358904001)) (node (node (lf 101715631349909) (lf 9150368772665060474908) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661785629) (lf 103363488743436) (lf 33538661785629) (lf 33538661785629)) (node (lf 1603345245797105732) (lf 8707854091473201627184) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473719)) (node (node (lf 123708011454617) (lf 8265006128515753967656) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1163278) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 130855843250256) (lf 62129856716849) (lf 62129856716849)) (lf 3457383))) (node (node (node (lf 872488965) (lf 105564391079976) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 9371954901322555981888) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206549) (lf 122055723565076) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180221)) (node (node (lf 95668115988614) (lf 138553498501216) (lf 95668115988614) (lf 95668115988614)) (node (lf 16443154581) (lf 7305703361494888349704) (lf 16443154581) (lf 16443154581)) (node (lf 52232909938719) (lf 8781442900588476366880) (lf 52232909938719) (lf 52232909938719)) (lf 3178761)) (node (node (lf 51131384569877) (lf 9150485866255372320796) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523358271) (lf 7305703363693911605260) (lf 8523358271) (lf 8523358271)) (node (lf 127008761233574) (lf 122058407919676) (lf 127008761233574) (lf 127008761233574)) (lf 3293509)) (node (node (lf 15369347241) (lf 7379481350381815316524) (lf 15369347241) (lf 15369347241)) (node (lf 15503909063) (lf 107761669537806) (lf 15503909063) (lf 15503909063)) (node (lf 1153054011731837136) (lf 140753461313646) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424627))) (node (node (node (lf 1105927) (lf 136350985551916) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 9150666047623862812768) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950549) (lf 114361021104176) (lf 16711950549) (lf 16711950549)) (lf 141304358756543)) (node (node (lf 99516071190675) (lf 7895918118056491204636) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 8781541966586139164680) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 8191291205416773091360) (lf 70925010313297) (lf 70925010313297)) (lf 3195157)) (node (node (lf 990895282651824268) (lf 9298167905236374257692) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 8117459182130410602508) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 120959433146436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375445)) (node (node (lf 6912598055) (lf 9298023798844391161900) (lf 6912598055) (lf 6912598055)) (node (lf 745539) (lf 9445795893325266255886) (lf 745539) (lf 745539)) (lf 8389599349) (lf 3416479))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 76974940848136) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255168603) (lf 129755526299716) (lf 8255168603) (lf 8255168603)) (lf 70927023743041)) (node (node (lf 10671546503) (lf 9371702679952213475356) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9445804897225986129928) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 8117450194722365145136) (lf 123709890896033) (lf 123709890896033)) (lf 3506473)) (node (node (lf 999903581619609742) (lf 9297942726354516951070) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 141300197728433) (lf 130851279847436) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574823) (lf 8781641079862801956934) (lf 69826572574823) (lf 69826572574823)) (lf 3162463)) (node (node (lf 10920724719606218145800) (lf 8855274920576303972398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 62128917192777) (lf 7305703368091958116372) (lf 62128917192777) (lf 62128917192777)) (lf 16443547861) (lf 109961363914776)))) (node (node (node (node (lf 548871) (lf 94568603549726) (lf 548871) (lf 548871)) (node (lf 7315234829) (lf 9371900854828492554298) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879364) (lf 8707754996888236507156) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 70926889492573)) (node (node (lf 1206988891270258692) (lf 131955623329876) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1080961229026328744) (lf 1114120) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 138553499295956) (lf 129757271130206) (lf 138553499295956) (lf 138553499295956)) (lf 141304224555201)) (node (node (lf 10805780617) (lf 7084360458003596869660) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472891) (lf 120955675049996) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079493) (lf 129754184122416) (lf 134706081079493) (lf 134706081079493)) (lf 3391803)) (node (node (lf 1008911880453079196) (lf 8855392010868080934952) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953940559313576148996) (lf 8117288046444081840142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70926083956785) (lf 8707863122861712195676) (lf 70926083956785) (lf 70926083956785)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 131952670539816) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 9372062987713613070400) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430134471) (lf 140747421515796) (lf 14430134471) (lf 14430134471)) (lf 139104664527069)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 7231970428395444469768) (lf 1515687) (lf 1515687)) (node (lf 12913288357932669026334) (lf 7674728328156437577760) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3178765)) (node (node (lf 103914654638229) (lf 8412670146501176623132) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341871) (lf 8781442889593360089100) (lf 8523341871) (lf 8523341871)) (node (lf 893035) (lf 8117459212916736180292) (lf 893035) (lf 893035)) (lf 3227975)) (node (node (lf 15369412781) (lf 7084360466799689891884) (lf 15369412781) (lf 15369412781)) (node (lf 40136939708425) (lf 108861181181966) (lf 40136939708425) (lf 40136939708425)) (lf 1007733) (lf 3252619))) (node (node (node (lf 1543626759) (lf 109962840309806) (lf 1543626759) (lf 1543626759)) (node (lf 131404458762415) (lf 9298276032309361573990) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711852185) (lf 129754184122416) (lf 16711852185) (lf 16711852185)) (lf 1153061709118423230)) (node (node (lf 6641530511650192507012) (lf 9150296715071022415900) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 114358336749576) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 8781641058972081029152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408153)) (node (node (lf 34636831121423) (lf 9298185919634883772444) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567457) (lf 9445624755439914237964) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788193594314358828) (lf 8707863109667572662340) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359063)) (node (node (lf 15503515811) (lf 7896161321232462676012) (lf 15503515811) (lf 15503515811)) (node (lf 1712327) (lf 107762072190996) (lf 1712327) (lf 1712327)) (lf 8389566565) (lf 3359103))) (node (node (node (lf 9740205152082650513412) (lf 136351925076026) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695672361) (lf 7231763262812585050120) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057755) (lf 1622086) (lf 68725987057755) (lf 68725987057755)) (lf 70926889590849)) (node (node (lf 18143619768329) (lf 7084324429206577840156) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723839311931) (lf 7674485122781442850828) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821409) (lf 8781532981377116962864) (lf 17248821409) (lf 17248821409)) (lf 3244331)) (node (node (lf 53328528793629) (lf 9298194927933650157598) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 81373390077966) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438291503) (lf 9445732873716808532038) (lf 69826438291503) (lf 69826438291503)) (lf 3342687)) (node (node (lf 12416589993) (lf 9298113871936450363438) (lf 12416589993) (lf 12416589993)) (node (lf 184725470445649) (lf 96766955749396) (lf 184725470445649) (lf 184725470445649)) (lf 206716776947828) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 9298239979323086733370) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916693) (lf 114359142055956) (lf 14295916693) (lf 14295916693)) (lf 68726792364093)) (node (node (lf 11544002701) (lf 131955757547606) (lf 11544002701) (lf 11544002701)) (node (lf 1482805) (lf 7231844327605877866504) (lf 1482805) (lf 1482805)) (node (lf 138553297895580) (lf 2097280) (lf 138553297895580) (lf 138553297895580)) (lf 9482770506746634698944)) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 130851279847436) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 107764756545596) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3350935)) (node (node (lf 319523) (lf 8855446054063609479208) (lf 319523) (lf 319523)) (node (lf 116561655931012) (lf 96766553096206) (lf 116561655931012) (lf 116561655931012)) (node (lf 132507192107185) (lf 140752253354076) (lf 132507192107185) (lf 132507192107185)) (lf 3162479))) (node (node (node (lf 1122437) (lf 102266124582956) (lf 1122437) (lf 1122437)) (node (lf 3288719375) (lf 9150621005030519259220) (lf 3288719375) (lf 3288719375)) (node (lf 16711868629) (lf 103364830920736) (lf 16711868629) (lf 16711868629)) (lf 9445872513899808129212)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (node (lf 104465954029718) (lf 8117450172732132589576) (lf 104465954029718) (lf 104465954029718)) (node (lf 1144037465621446814) (lf 8781532972581023940640) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293453)) (node (node (lf 121508719763613) (lf 8265105201110486532124) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575583) (lf 7305793435686459179020) (lf 12953575583) (lf 12953575583)) (node (lf 1007723) (lf 8781541999571487998020) (lf 1007723) (lf 1007723)) (lf 3293515)) (node (node (lf 1026915284316078212) (lf 9371756731943835041836) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 110514274869385) (lf 8781587005880947834894) (lf 110514274869385) (lf 110514274869385)) (lf 1666398940121808978) (lf 3449251))) (node (node (node (lf 10134560903) (lf 139649654702126) (lf 10134560903) (lf 10134560903)) (node (lf 1071953480082833550) (lf 9372081028500401651824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711753881) (lf 120958896275516) (lf 16711753881) (lf 16711753881)) (lf 70927023841401)) (node (node (lf 7822230220957683957892) (lf 6420223628153316507676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 8781641045777941495816) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 130852622024736) (lf 123710025212065) (lf 123710025212065)) (lf 3408159)) (node (node (lf 10551960982613844549654) (lf 9298194926834138529820) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115691421873) (lf 8781587004781436207116) (lf 106115691421873) (lf 106115691421873)) (node (lf 1135039063399366828) (lf 130855037943876) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490135)) (node (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1827015) (lf 129752305074196) (lf 1827015) (lf 1827015)) (lf 7852564533) (lf 3473791))) (node (node (node (lf 110511187370117) (lf 131954281152576) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124835161333678124) (lf 6493920521460625080328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725718605853) (lf 120960238452816) (lf 68725718605853) (lf 68725718605853)) (lf 70926621089889)) (node (node (lf 10330428900450345598996) (lf 8412490002516081475612) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 81373255860236) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181492323) (lf 108863462883376) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 53330676293657) (lf 7822194198753371848744) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 8117234003248553295886) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13503584177088541540398) (lf 8781713137456840015942) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3375461)) (node (node (lf 828759099802173576) (lf 7084387492795500675124) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 8707709960891962720276) (lf 5839167571) (lf 5839167571)) (lf 140754200461496) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 9372080998813587701818) (lf 15906250925) (lf 15906250925)) (node (lf 14832803989) (lf 120956211920916) (lf 14832803989) (lf 14832803989)) (lf 114852565098911132447113276)) (node (node (lf 148436083138566) (lf 125359358771296) (lf 148436083138566) (lf 148436083138566)) (node (lf 12685090997) (lf 8707583853505326350344) (lf 12685090997) (lf 12685090997)) (node (lf 53332690034719) (lf 7231916398394055458848) (lf 53332690034719) (lf 53332690034719)) (lf 3318163)) (node (node (lf 51129505521677) (lf 9150422815860589019164) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401632412) (lf 8191075021639542636556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1612345298024710182) (lf 108864268189756) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3178821)) (node (node (lf 12148088995) (lf 9372026945722454507560) (lf 12148088995) (lf 12148088995)) (node (lf 1630279) (lf 103363622961166) (lf 1630279) (lf 1630279)) (node (lf 141303419347153) (lf 140752387571806) (lf 141303419347153) (lf 141303419347153)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (node (lf 3154436111) (lf 9298276022413756923988) (lf 3154436111) (lf 3154436111)) (node (lf 16711868617) (lf 1310752) (lf 16711868617) (lf 16711868617)) (lf 14093889002893577404478)) (node (node (lf 46732801155093) (lf 7379472332187444281368) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 8117459179931387346952) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 8707755003485306273824) (lf 53332690051105) (lf 53332690051105)) (lf 3244303)) (node (node (lf 121508719730829) (lf 9371909845535072895004) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 107761535320076) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 114362363281476) (lf 68727060930661) (lf 68727060930661)) (lf 3244369)) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 122055320911886) (lf 114912455598217) (lf 114912455598217)) (lf 2056403) (lf 3187075))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 5903588682303826657288) (lf 1450033) (lf 1450033)) (node (lf 1117015867118911640) (lf 114362363281476) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808625)) (node (node (lf 5838675991) (lf 8486258964412544385052) (lf 5838675991) (lf 5838675991)) (node (lf 137451705696443) (lf 9445732839631948070920) (lf 137451705696443) (lf 137451705696443)) (node (lf 15101305041) (lf 103365904662576) (lf 15101305041) (lf 15101305041)) (lf 3326241)) (node (node (lf 122608365609119) (lf 9298275991627431346204) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744801) (lf 8781641047976964751372) (lf 141300197744801) (lf 141300197744801)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 10920724719606218145800) (lf 9150666019036560490540) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1826959) (lf 7674566191972782178324) (lf 1826959) (lf 1826959)) (lf 16712114389) (lf 11677491246))) (node (node (node (lf 900812293645844612) (lf 123158724870216) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 9445399573259522048008) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725718556701) (lf 130855843250256) (lf 68725718556701) (lf 68725718556701)) (lf 116061638510497148122693696)) (node (node (lf 88520954929289) (lf 9297933718055750565916) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977629) (lf 8781316788803793485836) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 114361021104176) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 106113677910169) (lf 7822257249148155150376) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 107761669537806) (lf 565315) (lf 565315)) (node (lf 62129856946257) (lf 8781641085360360095824) (lf 62129856946257) (lf 62129856946257)) (lf 3539301)) (node (node (lf 1342130966965370924) (lf 8855446060660679245876) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916691) (lf 8117450179329202356244) (lf 14295916691) (lf 14295916691)) (lf 8523833435) (lf 123155772080156))))) (node (node (node (node (node (lf 548869) (lf 138548935098396) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 8855392020763685584954) (lf 7315267629) (lf 7315267629)) (node (lf 46734814781461) (lf 7674737328758622568468) (lf 46734814781461) (lf 46734814781461)) (lf 139654890217658)) (node (node (lf 147336437276676) (lf 139651399532616) (lf 147336437276676) (lf 147336437276676)) (node (lf 132504104607913) (lf 108860778528776) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441811996) (lf 130856648556636) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929)) (node (node (lf 10805780629) (lf 9297942725255005323292) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 107761535320076) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681093) (lf 8781641067768174051376) (lf 130307497681093) (lf 130307497681093)) (lf 3506487)) (node (node (lf 864779649745649816) (lf 9150449844055423057960) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 55531042054213) (lf 129751902421006) (lf 55531042054213) (lf 55531042054213)) (node (lf 70926084186193) (lf 140751448047696) (lf 70926084186193) (lf 70926084186193)) (lf 3506535))) (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (node (lf 15906349229) (lf 9150666030031676768320) (lf 15906349229) (lf 15906349229)) (node (lf 1761367) (lf 8781650059574266019860) (lf 1761367) (lf 1761367)) (lf 141304224653533)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925844) (lf 7674638242969750470664) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 69825364451359) (lf 103364830920736) (lf 69825364451359) (lf 69825364451359)) (lf 3211529)) (node (node (lf 51131384569869) (lf 9298059818845317169180) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 8117360102938608271372) (lf 4228341791) (lf 4228341791)) (node (lf 130857387475110) (lf 129754989428796) (lf 130857387475110) (lf 130857387475110)) (lf 3342661)) (node (node (lf 15369412777) (lf 7822203208151649861676) (lf 15369412777) (lf 15369412777)) (node (lf 1035945575462789254) (lf 8707745986390446866446) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1085498367919390896) (lf 3473779))) (node (node (node (lf 1006706695) (lf 138550008840236) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 9372026976508780085344) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101239449) (lf 120958090969136) (lf 15101239449) (lf 15101239449)) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 8264852999531353325596) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 9445624753240890982408) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 114359947362336) (lf 53332555735073) (lf 53332555735073)) (lf 3227925)) (node (node (lf 8117414157133615890572) (lf 9371954881531346681884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 8191246158425383026700) (lf 35738356162593) (lf 35738356162593)) (node (lf 13429734148749317144620) (lf 8707854102468317904964) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391829)) (node (node (lf 11745435815) (lf 7822320301741961707564) (lf 11745435815) (lf 11745435815)) (node (lf 876611) (lf 9445804900524521013262) (lf 876611) (lf 876611)) (lf 8121131109) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 8781280757807751200776) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765696389844770185298) (lf 130855037943876) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 6420241642551826022428) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 6493893502061884063756) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 8191237171017337569328) (lf 141302345474209) (lf 141302345474209)) (lf 3522857)) (node (node (lf 999903581552427150) (lf 8855392005370522796062) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197728417) (lf 140746884644876) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856897071) (lf 9445723866517553774662) (lf 62129856897071) (lf 62129856897071)) (lf 3211615)) (node (node (lf 11879653543) (lf 9297996778346138517550) (lf 11879653543) (lf 11879653543)) (node (lf 1513271053890756680) (lf 7674638249566820237332) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547829) (lf 131951596797976)))) (node (node (node (node (lf 286739) (lf 95668115193886) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 9150620990736868098106) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879316) (lf 9445624759837960749076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889492541)) (node (node (lf 94568470126724) (lf 136353669906516) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564880044) (lf 130851011411976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123160135106716) (lf 130856782774366) (lf 123160135106716) (lf 123160135106716)) (lf 141303956250817)) (node (node (lf 12416458905) (lf 7379508363183486566428) (lf 12416458905) (lf 12416458905)) (node (lf 106115557138605) (lf 122055186694156) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443613413) (lf 130853695766576) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 1008911880453079192) (lf 9150539916047970631720) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940565910645915652) (lf 87970459942926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242032) (lf 8781650099156684619868) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3260781))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9372081002112122585152) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 8781713109969049321492) (lf 122609976631495) (lf 122609976631495)) (lf 139104127525053)) (node (node (lf 115458788458643) (lf 138553901154406) (lf 115458788458643) (lf 115458788458643)) (node (lf 1515671) (lf 103363220307976) (lf 1515671) (lf 1515671)) (node (lf 12913288357932668993566) (lf 8117450185926272122912) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3195149)) (node (node (lf 121506840682645) (lf 8855392004271011168284) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341855) (lf 7231970430594467725324) (lf 8523341855) (lf 8523341855)) (node (lf 7449960547) (lf 8191246189211708604484) (lf 7449960547) (lf 7449960547)) (lf 3162443)) (node (node (lf 15369412741) (lf 7379508371979579588652) (lf 15369412741) (lf 15369412741)) (node (lf 44535120453641) (lf 8781541969884674048014) (lf 44535120453641) (lf 44535120453641)) (lf 1007715) (lf 3375481))) (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 9372081023002843512934) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950537) (lf 130853695766576) (lf 16711950537) (lf 16711950537)) (lf 1153061708313116862)) (node (node (lf 7822122132367603810436) (lf 9297870667660967264284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 8707800026287440527368) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976316379168) (lf 122056528871456) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3490073)) (node (node (lf 52229017165839) (lf 9371972895929856196636) (lf 52229017165839) (lf 52229017165839)) (node (lf 35737953509409) (lf 8117504218126684389388) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091621) (lf 8781650085962545086532) (lf 139104396091621) (lf 139104396091621)) (lf 3408215)) (node (node (lf 11745419399) (lf 8265096202707324796972) (lf 11745419399) (lf 11745419399)) (node (lf 1827025) (lf 114359142055956) (lf 1827025) (lf 1827025)) (lf 8389566549) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 138550948364346) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446957) (lf 78074452492296) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332555816989) (lf 129755660517446) (lf 53332555816989) (lf 53332555816989)) (lf 70926889525345)) (node (node (lf 18143619751945) (lf 7379472334386467536924) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504365) (lf 8117206980551277395980) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345375905) (lf 7674737344151785357360) (lf 141302345375905) (lf 141302345375905)) (lf 3309867)) (node (node (lf 35736342749209) (lf 9150666011339979096094) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 6493920524759159963662) (lf 141300197630113) (lf 141300197630113)) (node (lf 13503584177088541573222) (lf 129755660517446) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3440993)) (node (node (lf 11879653513) (lf 8855446057362144362542) (lf 11879653513) (lf 11879653513)) (node (lf 1513271053890756680) (lf 8707655917696434176020) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1693423836756607032) (lf 95667980976156)))) (node (node (node (node (lf 1204357) (lf 125354929586206) (lf 1204357) (lf 1204357)) (node (lf 11068532865974057410572) (lf 9372026955618059157562) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121510330785941) (lf 8707800032884510294036) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658419772)) (node (node (lf 94568470126724) (lf 136353804124246) (lf 94568470126724) (lf 94568470126724)) (node (lf 1387172460931514421) (lf 7305631303900850290696) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1826911) (lf 130857722298476) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 6493974566855176880140) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 8707746011679214305340) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 811043) (lf 9298167911833444024360) (lf 811043) (lf 811043)) (node (lf 125357748953220) (lf 8707655914397899292686) (lf 125357748953220) (lf 125357748953220)) (node (lf 141303419363537) (lf 9445804943405474496604) (lf 141303419363537) (lf 141303419363537)) (lf 3211631))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 9150666041026793046100) (lf 7449485359) (lf 7449485359)) (node (lf 14430150809) (lf 114359947362336) (lf 14430150809) (lf 14430150809)) (lf 9445872510601273245884)) (node (node (lf 46731190509587) (lf 138555109113976) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543157) (lf 8191237149027105013768) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8117459193125526880288) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 103914386137229) (lf 8855401011470265925660) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 7674728317161321299980) (lf 17114341567) (lf 17114341567)) (node (lf 1941613) (lf 9445624786226239815748) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 1026919682362589316) (lf 7084387488397454164012) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 114912455614601) (lf 9445669792535699652622) (lf 114912455614601) (lf 114912455614601)) (lf 2056437) (lf 3473785))) (node (node (node (lf 11208302727) (lf 102266661453876) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410574) (lf 9372081032898448162936) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1117015867253227720) (lf 1540156) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841393)) (node (node (lf 7822230220957885309060) (lf 6862945485923151052828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 9445723832432693313544) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 140748226822176) (lf 15101321425) (lf 15101321425)) (lf 3440927)) (node (node (lf 88521357582479) (lf 9150666010240467468316) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744829) (lf 9445669791436188024844) (lf 141300197744829) (lf 141300197744829)) (node (lf 131957302001836) (lf 140750642741316) (lf 131957302001836) (lf 131957302001836)) (lf 3359067)) (node (node (lf 1384489) (lf 8855446056262632734764) (lf 1384489) (lf 1384489)) (node (lf 1958087) (lf 130851816718356) (lf 1958087) (lf 1958087)) (lf 7852433461) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333661736) (lf 6936642379230459625480) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057749) (lf 122059750096976) (lf 68725987057749) (lf 68725987057749)) (lf 70926621089857)) (node (node (lf 10330428896601853558792) (lf 8486276978811053899804) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 6493920523659648335884) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 8781541988576371720240) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 10625756950164884652056) (lf 7822203205952626606120) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933595480224) (lf 81373390077966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1144046262788341934) (lf 9445804931310846591046) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3391845)) (node (node (lf 3154485283) (lf 8855274923874838855732) (lf 3154485283) (lf 3154485283)) (node (lf 6107603027) (lf 8781496937186935144468) (lf 6107603027) (lf 6107603027)) (lf 8523849851) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 139648580960286) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 8855446067257749012544) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443416773) (lf 8707854076080038838292) (lf 16443416773) (lf 16443416773)) (lf 114852675792886373586534460)) (node (node (lf 148437156880390) (lf 126458870415456) (lf 148437156880390) (lf 148437156880390)) (node (lf 12416622741) (lf 8781370829800298774536) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701911) (lf 7305703374689027883040) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 51131384602653) (lf 9297996768450533867548) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808193998979228) (lf 87970325725196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1612349146650951718) (lf 114361826410556) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3195205)) (node (node (lf 15369314467) (lf 9298275998224501112872) (lf 15369314467) (lf 15369314467)) (node (lf 12027664485213765386246) (lf 7305793436785970806798) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141303419347121) (lf 9445804944504986124382) (lf 141303419347121) (lf 141303419347121)) (lf 3457393))) (node (node (node (lf 1220741) (lf 123156845821996) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 9372062998708729348180) (lf 7449468967) (lf 7449468967)) (node (lf 14430052505) (lf 129753110380576) (lf 14430052505) (lf 14430052505)) (lf 14093889002893577273406)) (node (node (lf 83418980732527781374738436) (lf 9371720692151699734552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 8191246156226359771144) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 8781541979780278698016) (lf 70925010329681) (lf 70925010329681)) (lf 3260687)) (node (node (lf 846764701413179532) (lf 8412724189696705167388) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819226783) (lf 8707745985290935238668) (lf 12819226783) (lf 12819226783)) (node (lf 62129722662957) (lf 8781587035567761784900) (lf 62129722662957) (lf 62129722662957)) (lf 3260753)) (node (node (lf 2751782947) (lf 8265006130714777223212) (lf 2751782947) (lf 2751782947)) (node (lf 13490495625) (lf 129751902421006) (lf 13490495625) (lf 13490495625)) (lf 1859795) (lf 3219847))) (node (node (node (lf 13355835527) (lf 131953475846196) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 6493884492663606050824) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376104027) (lf 120959433146436) (lf 6376104027) (lf 6376104027)) (lf 70927023808609)) (node (node (lf 5838725143) (lf 8855193845887406506012) (lf 5838725143) (lf 5838725143)) (node (lf 137451705696443) (lf 129751499767816) (lf 137451705696443) (lf 137451705696443)) (node (lf 17248821469) (lf 8707709976285125509168) (lf 17248821469) (lf 17248821469)) (lf 3375401)) (node (node (lf 855771900802154638) (lf 9372062967922403770396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557171377) (lf 122055186694156) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856929895) (lf 8191345269503022563398) (lf 62129856929895) (lf 62129856929895)) (lf 3277149)) (node (node (lf 1333096279248805926) (lf 9372026947921477763116) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1958031) (lf 87970862596116) (lf 1958031) (lf 1958031)) (lf 16712114357) (lf 16107044931))) (node (node (node (lf 7379454317793297612932) (lf 126457259802696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 87970057289736) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861204) (lf 140751448047696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002361)) (node (node (lf 10805780631) (lf 9371720694350722990108) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311925) (lf 9445399575458545303564) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930162520133) (lf 8781587024572645507120) (lf 59930162520133) (lf 59930162520133)) (lf 3359031)) (node (node (lf 123708011454623) (lf 8855274917277769089064) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 108861181181966) (lf 581699) (lf 581699)) (node (lf 62129856946225) (lf 9445723872015111913552) (lf 62129856946225) (lf 62129856946225)) (lf 3359079)) (node (node (lf 1342130966965354530) (lf 9298167918430513791028) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430134419) (lf 8191237155624174780436) (lf 14430134419) (lf 14430134419)) (lf 8523833403) (lf 125354795368476))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (node (lf 4094009357) (lf 9150539925943575281722) (lf 4094009357) (lf 4094009357)) (node (lf 64327672045637) (lf 8117459186528457113620) (lf 64327672045637) (lf 64327672045637)) (lf 2072701)) (node (node (lf 147337511018500) (lf 123159530176596) (lf 147337511018500) (lf 147337511018500)) (node (lf 864788446912544936) (lf 120955406614536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218709) (lf 140752253354076) (lf 139103322218709) (lf 139103322218709)) (lf 141304224751857)) (node (node (lf 10268876937) (lf 9371729701549977747484) (lf 10268876937) (lf 10268876937)) (node (lf 68723570745373) (lf 108861046964236) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676963) (lf 122057602613296) (lf 15906676963) (lf 15906676963)) (lf 3522871)) (node (node (lf 1008894837821505688) (lf 9371810772940340330536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11953940565910847266882) (lf 140747018862606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 70926084186161) (lf 9445804936808404729936) (lf 70926084186161) (lf 70926084186161)) (lf 3178861))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 9298239982621621616704) (lf 15906218125) (lf 15906218125)) (node (lf 1540282755446358038) (lf 129752305074196) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141304224653501)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (node (lf 1396149973103722518) (lf 8117360100739585015816) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825364418591) (lf 8781496943784004911136) (lf 69825364418591) (lf 69825364418591)) (lf 3227913)) (node (node (lf 10478164998020239958036) (lf 9371846795140289593372) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341883) (lf 96766418878476) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 130854501072956) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 15369314437) (lf 8412499018511429255212) (lf 15369314437) (lf 15369314437)) (node (lf 1646665) (lf 8781532962685419290638) (lf 1646665) (lf 1646665)) (lf 1153054011731607728) (lf 3506547))) (node (node (node (lf 1543577607) (lf 139649520484396) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 9372063005305799114848) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711852233) (lf 122057602613296) (lf 16711852233) (lf 16711852233)) (lf 1153061709118554334)) (node (node (lf 99516071190661) (lf 8412426952121298173980) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 8117504215927661133832) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 120957017227296) (lf 70925010313249) (lf 70925010313249)) (lf 3277077)) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 108861046964236) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788193594314407980) (lf 8781641078763290329156) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473749)) (node (node (lf 15503532199) (lf 8265042159511796252716) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 96766955749396) (lf 876635) (lf 876635)) (lf 8121131093) (lf 3473789))) (node (node (node (lf 9740061028098481635332) (lf 125356808634426) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 78074452492296) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 140750642741316) (lf 1810525) (lf 1810525)) (lf 70926889590897)) (node (node (lf 14429642887) (lf 6641602571436743295004) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 7231763265011608305676) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821457) (lf 107763951239216) (lf 17248821457) (lf 17248821457)) (lf 3162411)) (node (node (lf 1318945) (lf 9150539910550412492830) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 9445795892225754628108) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574767) (lf 122059079008326) (lf 69826572574767) (lf 69826572574767)) (lf 3277151)) (node (node (lf 11342766217) (lf 8265006131814288850990) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580936) (lf 8117360107336654782484) (lf 184724396580936) (lf 184724396580936)) (lf 16443416757) (lf 86871887822876)))) (node (node (node (node (lf 548899) (lf 105563719991326) (lf 548899) (lf 548899)) (node (lf 59927477755949) (lf 9298194943326812946490) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804051) (lf 8117504222524730900500) (lf 14832804051) (lf 14832804051)) (lf 70926889361469)) (node (node (lf 10470137988) (lf 138552693194836) (lf 10470137988) (lf 10470137988)) (node (lf 1080969475564880040) (lf 6493974564656153624584) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1135030266232471708) (lf 1933420) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141303956119745)) (node (node (lf 12416393353) (lf 7084387479601361141788) (lf 12416393353) (lf 12416393353)) (node (lf 106115557138589) (lf 1146892) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676933) (lf 140749300564016) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 1008911880453062808) (lf 9298113868637915480104) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125908377215173) (lf 7231916388498450808846) (lf 125908377215173) (lf 125908377215173)) (node (lf 13577380161132323012656) (lf 129757136912476) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 95669054717996) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 9372026963314640552008) (lf 3288719399) (lf 3288719399)) (node (lf 999917328870719638) (lf 9445795896623801139220) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 8781496930589865377800) (lf 1564839) (lf 1564839)) (node (lf 17114603743) (lf 8191237162221244547104) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 103914654638221) (lf 9150539909450900865052) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 7305757406889440149516) (lf 12953575611) (lf 12953575611)) (node (lf 8255299691) (lf 108864805060676) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 810742502202294404) (lf 8264952087519248678956) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 44535120437257) (lf 8117504219226196017166) (lf 44535120437257) (lf 44535120437257)) (lf 1007699) (lf 3408249))) (node (node (node (lf 4764852231) (lf 131953073193006) (lf 4764852231) (lf 4764852231)) (node (lf 855780697969049742) (lf 9298276037806919712880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101141145) (lf 107764756545596) (lf 15101141145) (lf 15101141145)) (lf 1148555359906676926)) (node (node (lf 7822230220957885309074) (lf 9371657643955939688476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 8191345235418162102280) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 8781650066171335786528) (lf 15101321437) (lf 15101321437)) (lf 3522841)) (node (node (lf 52228882882575) (lf 8855473069064303984668) (lf 52228882882575) (lf 52228882882575)) (node (lf 70922862469153) (lf 8191291194421656813580) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127590573) (lf 9445732872617296904260) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)) (node (node (lf 15503581351) (lf 9150539918246993887276) (lf 15503581351) (lf 15503581351)) (node (lf 1958097) (lf 122055723565076) (lf 1958097) (lf 1958097)) (lf 8389566517) (lf 3408255))) (node (node (node (lf 9740205152083657170948) (lf 109964048269376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62126769446953) (lf 81372987424776) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718605909) (lf 130855172161606) (lf 68725718605909) (lf 68725718605909)) (lf 70926889525313)) (node (node (lf 31337759285257) (lf 7822194192156302082076) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 78074720927756) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 8117459201921619902512) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 53328528793625) (lf 9298239963929923944478) (lf 53328528793625) (lf 53328528793625)) (node (lf 7121298999747529801888) (lf 7231790287708884205582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13503521126143666995246) (lf 130855172161606) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3490145)) (node (node (lf 12416524425) (lf 9298276001523035996206) (lf 12416524425) (lf 12416524425)) (node (lf 132506252353737) (lf 8781442893991406600212) (lf 132506252353737) (lf 132506252353737)) (lf 206716307144760) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 131951999451166) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 9298276008120105762874) (lf 12685025453) (lf 12685025453)) (node (lf 14832804037) (lf 8781587009179482718228) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672658288700)) (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136852) (lf 8117288043145546956808) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332690034775) (lf 140753327095916) (lf 53332690034775) (lf 53332690034775)) (lf 3195139)) (node (node (lf 51129505521685) (lf 8412553052910864777244) (lf 51129505521685) (lf 51129505521685)) (node (lf 7084401006900703232156) (lf 7231844329804901122060) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808365639) (lf 8781532987974186729532) (lf 61029808365639) (lf 61029808365639)) (lf 3522881)) (node (node (lf 1368227) (lf 9371954888128416448552) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404100) (lf 7231970431693979353102) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 141303419363505) (lf 129757271130206) (lf 141303419363505) (lf 141303419363505)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 109962706092076) (lf 10000375941) (lf 10000375941)) (node (lf 26941189316623) (lf 9298239993616737894484) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101255881) (lf 120957017227296) (lf 15101255881) (lf 15101255881)) (lf 2089087)) (node (node (lf 29139004497941) (lf 139654620758136) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 107761266884616) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051153) (lf 8191246169420499304480) (lf 53332690051153) (lf 53332690051153)) (lf 3162383)) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 8117450174931155845132) (lf 12819325103) (lf 12819325103)) (node (lf 62129722712165) (lf 8117504248913009967172) (lf 62129722712165) (lf 62129722712165)) (lf 3178833)) (node (node (lf 1026919682631024772) (lf 7822257251347178405932) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 13490512009) (lf 120955809267726) (lf 13490512009) (lf 13490512009)) (lf 2007251) (lf 3506553))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 5460866824533992112136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008923978503880856) (lf 130854501072956) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841377)) (node (node (lf 1677910035) (lf 7822176177757792567324) (lf 1677910035) (lf 1677910035)) (node (lf 1414197357364871227) (lf 122054918258696) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 17248821471) (lf 8781713116566119088160) (lf 17248821471) (lf 17248821471)) (lf 3211553)) (node (node (lf 105014166282383) (lf 9298239962830412316700) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 120955675049996) (lf 106115691323553) (lf 106115691323553)) (node (lf 138554573168812) (lf 9445804930211334963268) (lf 138554573168812) (lf 138554573168812)) (lf 3178845)) (node (node (lf 26940786663433) (lf 9298167914032467279916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630351) (lf 6493974571253223391252) (lf 1630351) (lf 1630351)) (lf 16980582645) (lf 3539327))) (node (node (node (lf 756688309476966532) (lf 138551351017536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783085) (lf 8117233999950018412552) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555767837) (lf 1704016) (lf 53332555767837) (lf 53332555767837)) (lf 70926620958785)) (node (node (lf 88520954929301) (lf 8855211860285916020764) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860061) (lf 7231790286609372577804) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 8117504237917893689392) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 10625756967207516209176) (lf 8264925063722461151272) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933327044768) (lf 96766553096206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1974385) (lf 120960238452816) (lf 1974385) (lf 1974385)) (lf 3424613)) (node (node (lf 3959808045) (lf 8265006135112823734324) (lf 3959808045) (lf 3959808045)) (node (lf 6107619411) (lf 7305793440084505690132) (lf 6107619411) (lf 6107619411)) (lf 8389615707) (lf 116558702215196)))) (node (node (node (node (lf 89070240841860) (lf 94569274638376) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304812916909) (lf 9150593972437638709312) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295802005) (lf 8781641052375011262484) (lf 14295802005) (lf 14295802005)) (lf 141304224768237)) (node (node (lf 148437157003279) (lf 131956428636256) (lf 148437157003279) (lf 148437157003279)) (node (lf 12685058197) (lf 9445453616455050592264) (lf 12685058197) (lf 12685058197)) (node (lf 53332690001951) (lf 8117360113933724549152) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)) (node (node (lf 33537050976269) (lf 9371783744745506291740) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 9445453618654073847820) (lf 1564735) (lf 1564735)) (node (lf 130857387704518) (lf 120958896275516) (lf 130857387704518) (lf 130857387704518)) (lf 3227973)) (node (node (lf 12148121763) (lf 9372062974519473537064) (lf 12148121763) (lf 12148121763)) (node (lf 12027736542807803314182) (lf 8117450176030667472910) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057660081) (lf 130857722298476) (lf 132507057660081) (lf 132507057660081)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (node (lf 4228243471) (lf 9372081013107238862932) (lf 4228243471) (lf 4228243471)) (node (lf 16711868569) (lf 107763951239216) (lf 16711868569) (lf 16711868569)) (lf 141304358887647)) (node (node (lf 83418980840616371454885892) (lf 9372026936926361485336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639529) (lf 108860778528776) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 9445624766435030515744) (lf 53332689952801) (lf 53332689952801)) (lf 3293455)) (node (node (lf 990895282853224596) (lf 8855446047466539712540) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325167) (lf 8781532961585907662860) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 9445669822222513602628) (lf 68727060930605) (lf 68727060930605)) (lf 3293521)) (node (node (lf 3154452519) (lf 8855301941074556616748) (lf 3154452519) (lf 3154452519)) (node (lf 14027399305) (lf 130851414065166) (lf 14027399305) (lf 14027399305)) (lf 137455329886418) (lf 3375485))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 7231754255613330292744) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869907) (lf 122058944790596) (lf 6241869907) (lf 6241869907)) (lf 70927023808577)) (node (node (lf 10671562903) (lf 9150341751067296202780) (lf 10671562903) (lf 10671562903)) (node (lf 16778756283) (lf 130851011411976) (lf 16778756283) (lf 16778756283)) (node (lf 15101304993) (lf 7305793455477668479024) (lf 15101304993) (lf 15101304993)) (lf 3408169)) (node (node (lf 999887088878010510) (lf 9372080982320913285148) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557171361) (lf 9445732841830971326476) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574827) (lf 120959567364166) (lf 69826572574827) (lf 69826572574827)) (lf 3293533)) (node (node (lf 1333091880732508168) (lf 9372062976718496792620) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1071978771065127054) (lf 8707583860102396117012) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16980549861) (lf 1080987063388209219))) (node (node (node (lf 900812294652502150) (lf 131954818023496) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 96766150443016) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839366271999406669852) (lf 122060555403356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002305)) (node (node (lf 10268893321) (lf 6862972507520915324956) (lf 10268893321) (lf 10268893321)) (node (lf 35738221912093) (lf 87970325725196) (lf 35738221912093) (lf 35738221912093)) (node (lf 64328745918533) (lf 8191345257408394657840) (lf 64328745918533) (lf 64328745918533)) (lf 3408183)) (node (node (lf 106113677893785) (lf 9150422822457658785832) (lf 106113677893785) (lf 106113677893785)) (node (lf 680003) (lf 114358739402766) (lf 680003) (lf 680003)) (node (lf 70926084202577) (lf 122059750096976) (lf 70926084202577) (lf 70926084202577)) (lf 3408231)) (node (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 117661972979858) (lf 107762072190996) (lf 117661972979858) (lf 117661972979858)) (lf 17114833147) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p27202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe3cf86ee8f431f0c3d047938f861f023bac7c30ee91c2e3e1870a88cb1f3423247698ed21f62395c7ab0e551c0e3dd87028d2b1eec34a47638f761e4a3aac7bb0ec516ce3d485b28e671e9c2d947318f4616ca397c7a50b6511963aa846487931cc41e4472d8e5e0f22382c73307911c0e39683c8854f1c1415347018e060a9a37fc701054d1a5e37f82a680231a5c00846958d2a00421cac035072939a61958e689de31a1c7144797880212323b3c7970ecd3bbe02b810100623bb61db80789dd70acc081829d01953ba638e86a49d0f137c74341d3848a074a3ccc7690f313b9e20b83989dcb18e42b84ee3806a105c770c3bd07253b560808ed49dbf0d9c76b4edd809e0df435286b90e5201a4035809b013a0e7406d8329037e370276dc6a50d7201a404d80e9028e061a76bc0531dad3b661ab824b051d3b5e02a82b29dab3b540664dc19cfa01a415e8dc09dab006403b4987930e0772769c71f0a893b460988e8e9d9f0ea40158ecd9d8e0fa2765c0231d951aa638986a89d973b1c7614ec9884a03a422b4ec78e723b1635680849d870eb41f440819a4612f468e407f80fe004c0404ec1882e01041c94e9b8c2612020dcc0491cf906c60dc8017036130d674d8c349d7f1eb42f54707854e1c643834ebd803a034275dc7d11d731ec42f54b03960630ce619811b18a53ade35286ad8f7a1ab275ac04107293ace1a78d288ebb1d743cb87209d6310245ba406180c2007a757cb0d024a31fa756c6130a8d30de028803100ed0b7619c82dc95ff2bfc08c811d16152bfe61b812515fd3aae43c88710cba21d2754c34704e53a9e3098d909d4b042c0c64ea3820a061a3c0c7b30f013a86584812518e51e863d085b29d3f006c0d94e9d8d2223da74dc11916111e263ac87388d871e243de873880df1ef4361406d80de00040364e998d621b640bb46c58f561b123b6c7b10ed91d3e3d9874e9d2f184c6af4e9580a200bc03d46db8e261b6a749c60f1ac13a4630082da9d1f00bc0474e8d89721202745c35b03193a2601c808e8d6b1c4c35a4e87882e123236cc7970db11d663de87589d0b1e043d987d09d0704c40474e818046021a73fc133031d39f6011806a9cf739dc0434e79883e03323afc217050d0dae3c7875e86b70d6c1b582b29cef36cc2a346f58ed21bd271cc02b1c7139d601f8421072539ce0148115010905560aa8157056539c60e08da49cdf13141f6478f8ed21e3a736c041072d37e619d8df89cd700d41de83969cd317d432a85670c75399e0628e65858a0a92731c0690d6f1adc3dd86a29cc304140c74e5f855a0aa40b24e5d89a6124239ac7350791396e38e87389cb300ac72bc0871cab0f9c729c6b50e261d02728c4df0921385e04386af00d61a9e3d586a68f97385c3e54e4f8a8e393635c8e4b8f7a1e22724c2411a19391e22c84570d0239162ed8e269c870cd434183769c83046c62247158e2a38fe3e687ca9c7b38dc0434e3b8d721c763de871c9c7302141c48e378d6a1c4c3924e358e561eac35d4e338ec61eec39b4e31820e01e2384c7cd0e1138be06e874a9bfb33ec67983a919cd0a5e1588110816f02dc6fe82969c5b042c03c4e2b881e16fa714c2d11be9389e16885f28e97171c6d785ef1c2e1d2a6e0c1dd054e370436e4e2581ba36ba711c12517e138860918b0a8df713d428f469f8d3e1bea70fc3350c99384e2ff86468e8b1f0c3a240f59c2603d270ec5c70bdd386e18882c31c3317841524e178f9a1eb2708c2bf1c21385670681e28dc31e7c37047b18f661ec237bc2f90ded384e34e87b69c23078c707c5ef1c1b1b843cf87b49c170b0c1524e098f5e17ba703c1c103b91bde15f85c90bde0a540b1c6f70f5d0576199815c82bf057c15881629c0b05d436bc6ad0f7a1b5a38bc69f0e2d380e26d848c9c030cbc16c4dff9b5e07046d287518ea21e0e3cf87829bf7177416385f28d431a846fd4dfd8d9603ca6fdc74b1b5d1b2e37b86ca8a4713d429146f78f861bda6fcc6030c951bf635086fd054d1df63e6877c9bef03cc1538dc10d9137d62eb85f28f3b1e7c3ce4df3867e193412382b29be3042c03e46cd82362bca34ec69d0d9937be083807c930f1df43e686dc8d8f082c29585468c6b1f343a542558bfe1922129c253055e09520e9c19703a518ce3cb86c689ef18d42da863285bf180416f4379839613dc290437586f20aa41ba4985930e260c32e89849bdb288c5228675148d37ae0988de98076023a2f1c5e30a25379e3428de5866a192a094c129006e023a1b4c36906b20aca6f1c2271bc300e4048471f8f160b263d5871e83e70b240f98ddf855e0dc26eec037026e023a6edc03b0729376601d80909baf0b24167818c9bab08640484525838e14926e9c4f50a41374613886ad0f7a1bca373c7bb0dcd1a6604386af0d321c7c1c54dcf8d621bb63cb875c8d371a6c3764dcd879e0f4412c46e98f7a1ba26e5c239013936d66da86e89b9314c411a81f89b8f109c2d9874d0f861e82393c7bb0e4d37162be85449b8714ac2a24dc18f9a1bf26dfc1ed00f536f6027809c9b771aac6dcc7bb0d6d36de07d82b29b6b1ef435c4db38f1e1da43594db188ea173430b476f8ee21dba6d7c3f3084d36b60e382b29b570cec30182dc833b06740d3801e9b53071c2904da789de14026d2c4ef0a31) (ReplayFast.packedGroup 6 0x415e105808683e3081411982730de61bc43748db903e23ef2071c0e301be01e282ac02b1ff9414e3768484a0a300bc110504f8c7212aa73bce77011541361b0828ca097013c1ce50498c26120a823c3b900760e4a822c75d0905410e2758365031d410672983eaa07f008c02287b3013639f4034832901b209740df8718a07b0ea47f7503b8a5607f281cc0290242021281bc049073940d672d8388a06700ac042503183820782817c5c50bd540b600f81c905650cae195863aa057004c00d81b6a05308d40fd502787520f9a812c1310919408e2fe82d6a043173423d8616a03f17d431d43518cb20c8c1a8501d862a399a80dc0bb01e540661f48ff10139405e2ff864a9d1b11747464f958d5e1ab41648f950715405625b83e4a0271cac76150118986403e2bf83e4a01b13747f3500b8c0e155a804c7270d4e1182803c7030f0e151a6eac0391ba91e6e2c6879b0f031e043a790058a3216c421341938326070c0fc4195832a064c36f4f9580921a94394806900d60e7c15e8f9488c3012422e84608df31b8437c46df83ba1b7c280500380923d5c013837b0d4a1ca439c8069073a0f9c07584bf02e2021471c86af0e9a0b242e8838a8dbf1dd436f4f7f806e04dc04a4025804a3dfa800cfff1ca63fba7ffc0231ffb046c0424ffb9fda0f9a7bdc1311ef503f608680fd05653fe678b86a29fef05640c54ff59b763cd27f9c36d05213fc636087409fdf13141f34fed8d521d027f5c63f09653fa60248f5780463d5a7f3c62509153f962878fe384361552395c72b0e753f863c484849fbf1e3c7eec73f07d13f6e72980869fb300a40434fd784e2027c7eacdb90de13f4e0a6809e9fa300247de4fcf804e0eac3de8e3b9c760e2a7e6c107186d3f2e0ea828a9f931aa40354f219e420e2a7e3c01901a13f1638e838a8e0b14ac10285450f1e1c12383c7070f713f0e027809a88c3118422f802707560e7403480db07120e2c1ce839f080e13bc6e34fc18a561cb27dfc239013d3ef6295820503f13eee29581f89f730ae42f64fb7848236f2301c40107110cee301833b0c913d060168f408a171e4c30a422184420242282c5050a1616fa1e4c6ed07913ed635c8e4b1b893ece6db8f8d0d821d827d8c56f0f321afa7d7c41707620e4a7d6c4011f570b241c44fa9899e122a6e2c5271b8903fe08780ff05653e9e3568e729f4b3dbc0454fa380a21f627d0c4cf09193e7e01980511b7d36de25d8db69f3b1a9435687c28343068400f4f9b89ba122a7abc1151eae3dfa399c7490e653e661f984ef081a3e5e28087790e8d3e560e089871ce11d361f98427081a1d143a64f93883e0e4a7c8c14d02e937be0188dee9f1f00cc03c4f8d829a026a7c5c0310836041c066442988520ffa7c4c09b1b760212211c62b0846124a75aceb50b7d3e1e2878f549f0b143c3e04f83808a01a27c0cf6f01093dfe07680689efb089c0494f7b8442024a7bcce370e2d18ce31986b09eef3db46de419b8336007a7bac4e509213dce08587d89ee3021c7b7ce3707153db635c86ad010d3dae10185311d021ad439a4f698d6a3d9e1018e809ecb14c43964f638aaa156431285a69cf300fc73c4eb581520ffa06ac50f1d69033e06a8015019d3d867408eb71cf93d6e28685071eb53d7e31085be9ebb13bc0e085190ba21dfc3ba85009eb7124424686211c553d6619b8e909eaf3adc0424f5584363cba7a9c121081238e27a8c6ab1e9f36e479b4ee78082143c7734f4d9b7636f278cc0351e313d2e1de80789e9318942a847718d661aac34d8db90ee13d1e004809c9e8b0ecc28783949e8700d40858f189e8310241c447bb84361eea79fcf370d721ab40444f3d8082143c1cc464f8bfe193a79dc33b0c06193a79cc5010ef21cba79bc2331b793cd612087b29e671e0c3804f31883e0e62797c5930aa93cb627d85549e5700cc02881ed1e53042c03b4f27882210742df47bb8066164c0f6828b1db20a4412381090f7536de22e847e821304246db4f258e4a3c8e35a80849e431c9c38d4f1f806a107c77040bd81d2100405e4f1d807208640464f1b87f602b278cc3b300ae01e278bcdb901353c560508db503f13c4e01d8ee69e2307541384f0f8c16161c2a54f0d803201e2785c60b0b0e151a784c2331e0e1ae404e4f078dd214ac119872d001e07e2782cee907153c0e085807e9e033b5c03b4eff808a372a1c7c01900363b5c14e81b5071e034277ec45d0e693bee0cb801e9df30db42cb828e8faf1c443eb4ef7824200a40454ef5807e0e62779c5470a230f1c24045098a1214442df471788120e322d9c7170b653bae07d81e89dbf00f47754dc1806a015c1d9807a8fb300cc0f680768f9b0d5c76f47c3804602123e0c03f08420e623dec04501351eee76f8076820703dc08182b28f67011404e47ab800202723d4c2391b791e9e00e80ca8f4b149c11c85708f4707e40f8c009014107a60f481f105651e7e02286ab0eef36e404e4771813a00240fc47198046370234cc02b0d310e261bd8388871b0dec1c6438786f60e1a1c5c37b07150e861be83a0873f0df41cf439d86fa0e72388c7190e211b9638c86e48d9f1c6436747318f661cc237fc7b30dfd1c4e3d987768d831c4c360472d8f7a1cb2008c7bd00211d4e3b887528e931dc43a446d18ee21b423bcc79f0ef1)) (q (ReplayFast.packedGroup 6 0xc0c17447a5875e3c1215cc57d0f49058e15c8162a27b199c8a55097805a425a864c02321913d4e1bd8f528e2f00b438b4efb86663bea876c03321d90c8e191913ca2630c9c8985023864e408a769ced3071540762f0901c8bb31764713519f8a6207f28cec639116e21e433588b8a32f465c1f4519b86c20a428ccc7cd031d0ed602b83b51b7d465e72d838aa32b0cc412b51938afa15ba8c8c241013915a62b484aaa287159c2554e3388ba12dc2b0856921c638cc255504f8972413a751c4e91d4536a6019914289eb13d46d4518f821639fa269c4d3091946361db8deea1e300f48784f7980563de481c518b89860faa081c10320e942de86090b7206546261bd8e38a30f00ec04a439587660e528c2c3bb0729460e024908aa0c7418c7f75181875a42f2775d18100f23bac03d518180aa014c08481e900fd45fe22e9066a2fb04043ec4dbf806636fa8bdce371ded45e68888e53223d38b60288e2ca2ef015c7764fd18e6e36e439c86e904663f448754edb808a3b6a8bac0d90e3145ce061801ea2e312dc1f3516f880241e28b6c0451f1945ae1138558a18b431476151698af60fa27e5c22d1f95459e1be8fb89e6300fc7985165806a0ecc1c951638e361c941648db90d521cec04e806b04ca0fa28b0c4bf07cd457e1d5904aa2bb00ec20b8392a2b710048604fc99f921c928a4c4e907e13ee622e87029df705ec165451f87a60f6428f4163a292058c7dc405f80be3bea8acc64d1bf20cd418d46178bf2185a581c5cb0bf214ec30a4aff95fe2c0a732c49f1c49179e2f380c91cc9455e15f85eca2ab0b044f95153857e17c2185c30b05bd3ae675c87c4a2a31ec42f6514f8c6a1efa8a6c0e502c9452e2e185eca293172414a5147818a04f28a2c70905ad450e0f681b2a28317e416b513f867e193289ec6590c7b17d431e42e1866e0b82835d06b0f8544ee2f691398c2e44de3c987aea26b07541d3807ca26718a424851318bfa18f27cec023008a3e74035512f89f63e02163c2c7054944b6116828ea2573fd43e140678d4e019a894c62d0aad449e005809c9e7f080c79f51258836115a718c0311c61448e360876aa243027c7ea8272a23f046c044511d80660a6c0f781ae857709c415d8272a20b04ec882511b841a04940445119828e420288aceff0472445288bd0eb222b3f54138510580724412889c23304e1444626283eaa21f00e41118090a20b088c04a50298a6240a287fc049075a43fc7614789a20a0272240c789090144360c2844f031542ae3d981bf008a026c011806901b20ca485541498096052404d510b820e01fa884c18b008a03a40a38ff99ff201a2883c14701d2062268acb3d040e345274fc0131d3d441635f87990ae1440e3328570a20301141f490ff9fda01aa87ec3ad1d863fb40dc50fb805e024287cc2391ba2022273fc3611cfd43de220807ea1eb04bc10e808ca1e704bc04650f1853e06ba877c12b06ca0c72876c1e7032e06ba875c233013943a60f68290a1cf143428385bea1cb410481c50e3896e0faa870c035072d437e30985271ced43767a08e5b2021436e0e090d989de146a189c31309ed435e0a587bca1ab15ec1f54ec98d5e1a9c3558727009201a4764839ca1a718b42718133092143462748ea4a19f080c04350cd8a4e14bc79c4229836606c40cc82a10b7d024e1148092a1970d1c13a4ee1805e3b8274dc11d0976117474d50c98232022a863c2050b1214ac1f590c58d861512861c027075e0e22860c02b071142fe0c98da4a17b01241cf50bb8c0e150a85cc211010d42de0898796a16b0e243aec75d08f942ce27383f09e4712047918760a163189c2a9501b856e406a854c02321513b360148ecca15f0f2c1e6842e8daf0ea46b6417782ee1b5c73950ad875e011435586af1b721a9c04e809b00d6422c06c8329037e42ae15e8df6873300ec1cc50a9808a3fee7fd8068a14f01241d58068a14b007400b80d09d7b00f475e81b6a147383c0ee50a1874e3e0272ac3f308190dce72a808485970b2c1b9509f875e0f9a84ec58307d10a5e165829706e5426e26f9024a13300f4068801d03693f1e0188fc700ed1fbe17388568fc31f843f780bb0fed425e08f8084a12b1fd43fb83850ff9424e43d8887070a226a848c139019d27ce2e385ec86830d0432649ab82760252473c50911cd23ae42e887305ca21a2473c04107310c0e17f830305e627ca17dc2fb05d2239c17288ea85d30bec17482ef135526d610589a9840e349217dc8e913520bec4da49c382660c6a4d8d091138626c417289b8a12342444da82f11355424617582fd1351423e06f81649e0b009c782908aa11b0e2c72d83e6a1170ebc0138068a11300ac0434e63808a398c04e50878d5a1ce41f44f8180563e02842c2c90715420e070801ea103011404c507f8bea407c30b87930f9d41f653c8bff075e304a7dcc5c91f711a7e34f87c8a0f71c243df5079805638f41c45077808a01aa83ac03d0195029e05380ca8d330dec34c4fdd84e61bd47ee50739b7236f2838ced700f941be2938702a0db16241f5506b808a3c5c35545378a6e1c0a834c02f00f1419e09090391b9e11fa832d03d0752418e39c871d1e81418622e872ca0b3416439c505f8d5e1ab4164873907120f9c20084b5091d4176027839ea0b740bc40150598d5a) (ReplayFast.packedGroup 6 0x116a8f5d05923d30ea463550f3a0b20ea4023802b0406021c35687391ada0f4c6cb91af19a141666248047191e16240159015a10e42e2769c133091d0b0e16182b29d0700ac8d583e89ae741641f44c85a35642721f6c4c907d92a1635690ce8a9700e48794321806638b2004c0091f75011e63b8047161e0c841d783a9074e00e4542436b86d6152a542ce2d15090c860238b0f23fa00e41908d7307ba32141bd920323d64052642d1ff064335cc1ee8ed30072009c2c483e90e721c741c584fd2186174439b873f0f321bd40b3837b1d0607643748e4b06423212769cd730b120f74013816706f60f6c6cc852b040a427476987390e7e1cdc27f84fd1c961ba438e86f50f320c848614d739a1600e41ee8e83240a47a464183d707d21cdc1bd91b5240235ca902c3db1915480e7418d009d1713ac74552018e923b0a8fec047161e47f453f8047161e47f468583dd07b63b448f5837b1a02405468351ff87b6311a542c3d7150943ce11190f2a3fb47ec64791fd0b120dec8ff901515a147fe1ed8ad6a3fb47f4768858906f6320480ac45d1b5e40528fec3db191147ee01c8e82a19b0414865c12b053e033a6ffc049004e01ac81b839f2306036c6ff452d8a5a43321c3c71d070d42fe2f3901d091542462f382a50bc2123a829c33106e1011e0238c768e3f0e2c38f854888c30dec39384610e053d7600e90749c4b149c3964dfd8ea638926e3c4070806371a036c29f026a00e406780d301d2007403681d51bf9104e3488374880b01a403580e903aa42620bac4130809024620d9090808f02440ba8047161d3a9e25b83e520c21ce2738d1b517d139be22e8daf9f821ce24c3ce71038203c44c34047808e31223d0cdaf0ea242fa390d0530e411d2602480270e721cdc39d871d0e4e1a9c861838b217a3d740354047808e30ea34bccc71e822f72202c0a90851076622e8fc0808f2a2c64783dd03b2011a0c9c589041e432a023c589008e42747378d90808f1624013852b040a3b4c27e84ff0e721cfc39d86f50f321a9c0c98589004e14ac1028ed309f61ce438e90c3080213fc27e873f0dea1e6439d86a7008e101434b8e4b23f23a9c69344058e3a430c2c48e4b23f214ac1bd81930e5a11bc60f41d987ba076484e8c90845f066427c41d987ba323c54583d70b121ce4013871d071613f486185d10e761a9c39f87990dea119c0c9874918dd011e2c487391c9647e410280270e3a0e2c27e90c30ba21cec35386e901da0094202806d0012011c0ec8fbd207608bc2fc87a08e9301243a451f98a5608142a351f5868e22aa0b9c03902e545561f991458e663952845c5270a8d3bce1078613023a3bca74ad10515591a5e01c82230d2d369e27d8386915708d410082728d2f04d414f85b381a600740db40b381661a52190c527040a08d481487030a8e09cc15d85710bf20bac1fa85b306a1064e293871d21861ba4725858906f6081411a8fbd03f6128c3968547057609cc0c980090bf20c841fa908b0f4203ac34b4893a28a1efa3c2c72b22c11d260138ec321fe1ce439b873b03ae1c7439386a707120e2c85e9037004a17446d28e550e921e12445c5d10e0f369c6d2877d0ee5024663b817507ae2c3c0488c8e8bdb1c8c3c7854a869f08d44274091812230ea1a6c1911f750d1670685ec812302446244173844647ca048c5891d2a024403a887f07ba1692048c5891d2a0754028802f00f20fa439f86f507ba02442d2852503fe1f94455827104ea05cc0e1834d068a0d3c44f8441089a10dc44588af1126455406d87069d2b3a54028802f00ee112422783db0b120fa439c8e4b23ea0f742d2889f097e47de2628d88a3eb00bc04881ff07ba122c2d28607113e151c25f85271b3147ce09a808c92ef07bc0f382b2845f08bc118869684bf09a412f8976a3e3037c1594ea9841e3aa28f7c139091947b62938ed2a3d715ec68651e98b06367a251c531094536de01981ef1b6d479e00e81aea1230a7c84851e5841e3ab26e1c2051b85478e1d48b46a37f08d42b850078a4e15f48034dfd844643c26dbc29d035d1d0638586968db7045c2048db6894708d42b7417587ae0f6c1ee8c770b4a0e9c1c1837b075e0ea48df8dfd157e2d1c6b68d671ade1624028802f1d1e12fc86a8079113e044c39b874101d210e483786db02ea128c44951e19ab20eac56551df875e2a2a8eec4bf218d06860d681a0a3b706c470d8290a3b3046408a8bc8998304640928cc0a3af373c04551d3853e474a8eac207155d474e09591d186c20c728e7cc57024a3212619c119186529be08f8a6e9933323425e8c98a39b022c71b8388a397117454451c98afe364a56dc4b709862b6a8e3c3a91abd30de0808c36a38b087c3168552a2f745ec7a051c380563f6e7ed83e8a383331c0908bdca37f0ea465c51bd843e44a28ddc11b1b6d0de61bc81b303d636b28dcc207155946de14f8ebd036203a40ea806ca36b11742988702853707ac14d51b3875e00f40d881b703aa007483a80d301d210040368ee9218546c61d483e8a35f12fc1f551ad836e00740829074a357394c86751a9a082021214dc29b0361469e31681331cb9469631c88b2a34700ac1d49196a3430e2c72dce5b22e1456627d86070aa5452e14f81b0a1bf1ce481e4f078426437a782c2051e0d0c0e709915885d3))) (q (q (ReplayFast.packedGroup 6 0x82c00c84ed04b600ac0de83371b4648b457081ed077e3c0a19bc25b005617b48bd83370aee15e49268d910116138c1f883cb077e35bc7ca8ade866f00ac30183371a4d180e0158527246e31522f6c02b18522fc42bc860d1e0e1bac60d4537841613b4649802b247231da19bc52b246d06f65e08b75177e48f45cd40a5842e082c00c84ed0a6a00ac5c181bd014a044c099808b0d5e0b241c584fb066e1c8c1a6c1ed1d3e3dca19bc78b1f3a16640fec1d5242502960de8b83042e0d84105801909da14d401581fd03da0ed487482870aee166411680a5066e45ec6af8d911b26013c29391ed09f636a474f81911b7e3c549249216866f00ac6148c2b183614ac8f6860b0a8e13ec3c38da90dce0d32052c1bd06c2085c0fe90e90b3215dc0f68287041600ac27180a50316181c19e8259032e36a427d85ed071507f6015820b06c2085c5c181bd0e3e00642768a7915c245ec56883cf09c6029456f86070c0506f65c1821704160064276825b00561b943dc917b03fa39840de81330a6e35da0fec21706c207b4143824704960cdc0fe4e61959648e457047b9982648e461541bd80560dec0228e81246a1a6483c86ab0d5e1ab427d84ff0d4e1ce403581d5057a06c46fd87b9017202cc47c81bd21451ee6609925518551e2e04586ab1b72085c1b092351f3a20dc07481d524260a1c92491188e4729e48bd8ad08e3f3a0435586af1b721a9c84046e5842e0d8412d85350b4643a48ef8acb245a360a19bc10900361f6214ec4df231d07f601981ed242902961b084e303160c6c19c84e32452062c72e8164803313b41058b8319261c7c0fe802b2472029400c8698814b18341e78d1c803313ec015871f0032044c04586b30d5e1e3c164838908020294545810103da45f47e3829d0d8e15dc76c8ed6814b00ac089808b0d5e0b241c484010d4e1acc3c781fd0a6a04b427b8045080a37ec36388b50ce619d4451818110ed006601592390e3e07f401e80a5151607b48be8ed500320154029840107121c8c3c786c70aee3b6476f40a589fe096c29a802b06f60114740923520f21aac35780e908021a9c06780cd00d637ec05282bd0d2a06f40ee86e50f7231dc19b84f70bde22d238fc1fd00561c7c9128da28e3f00ac91c871f0c0e18343058d1d1a3e04b4929471f80561c7c089808b0d661e3c8458c908e3f324401e802b21161c7c3c581ed1f5a3b5238fc02b2472149c84585790f2239dc35a8e8124962b2c375c4e30c050b562748e6083fb00ac1b0821702560a7c8e883170c0e0b5401e852b0e3e13ec0db801d0322034c0fe84011f561baa92bc535136949562c283e88a87149c2bc8542a4a7138c2484e239c46306a928cd1d023e304a927cd29023e30aa926cc29023e349a840c0451f0639f407481d5030a42041434ff9808a3fe2925caad024a2b42924c3ef0b453d7614f8f5ca48f007400b80d2a48b1a9435c903e9da7137c76952438c1622c2920c3e91fe2027a23ec3c708f9180e01585790a4e151c73b878b02260b24301848ca47f18344584f5d9eba43c291ec5790a4e48da91dc12d1da948e62c28fdaa46f183408f8e76a11715e4845433789c604b42464103866e040a8f6c57923d948d67408eb71f0548b69068e80a297085c8a5521386c2484a7b8c4fb1ee113b691684ed24670e9c917c1ed1e0548b691684ed077e4872916d22d0aee082c91752319aee45ec609522f80563f6c63b5215a23a4852916c4ed06da07b4874828f03fe2e0c116802b243548465ba917b176d44b63ce872e813348440ff8291051a0754116809889db2e0c89684ed0b422b2c2d085970416360c915cff51d01483602286ab0d5e36e4353809b013a483403444ed970644b42765229a452063a276c20b09d902660228f9d1cfa044c351818b1b720262276d22b06da13b463b522b874e487463b44ed89da2a2c908c02b1d02011435586af1b721a9c034806b01d20754908522981be062a90ec5a1243944b6105912ca44f1cdc39d8db90d4e40fa896cb83225a00ac12d91df075e2b7c912c2412435477e04386af0d4e1aac6dc920923be2b7a896c20b225945d6022809b22ea01a229bc02b010e1ab439c86af0d4e1aac6dc837b07ce41e434c853708d22b448efc0450f66026c034823b047e45d2896d1df0056021c356859706da44b454552238c521a4a910c5270af6151a90fc2410ee31dc4043521d89da0fc290dc0870d661aac34d8db91e8f3d1c7dd5219880240d681a83e89b573a446d58692a42f051c0c5521582123c02909c21705213c1e0928f068a6f14dc1f44f17828e3c5a71dc045005640643d9853d1c7548460c6828f2103051c1169080a41f051c0c4520d81b20ca4121c2430e313e560158f94a16f1ab438e90b6a25b011435286b91cfa1ecc0ea912ca23308b488c818c8133051c04c4e2b883238aa8e6c02b0916124420081132399482e2bd91eca41315ec7ed4f6f811613ec7b752078272123a824c40908ba4122901c4df0836123a8f5c1210c1639da297c3ab037102ce059806889af135c7f54047808e31da231c52f08c61c0a82cc4df030d011e62480470b12323a023c3d720b20ebc1d383a9008e0c8455f4dd19ba242e2879c3a9075e2afa023cc3b008e00ac87990b90d5a1ce48d791eb24030f4c64451ff820e02428fec1070836) (ReplayFast.packedGroup 6 0x30ea065c29f21e2007408380ca9d8b07fc09581ed02020d848cd8185050e15dc0a3822d248136ce03b87cd0521040e01581031b6634745568ec5173536ce0818b8318ee07fc86b8db302d22a2a6d9c02b1f02021427d86ab0d5e1ab46dc86a70e723fbc1f48577238a36cc56850d7821e00ac56e8ec582d205ae762924482d300ac0b4909f02d605c47fc4103820631527e2c46d0e053dbe38d87251b721aa46d94e61896a0f9a081c1ff00560a7c0818b8d198a2a6492286ad0e3a02141c5811309f646ca081c29f03fe043c09591d306c20c5c7b786270c5a39843008a6d176246cc2a690e705220a3405481e50205398663b812b053e00ac7e284fb07161c9416486a90e760f9c7308fcb805627040ea90769f8b00f48d64f6f83fe00ac56e8d81177a46cc27d8fc524893b7e7c183e7013603a425a920e9cc32b442618ae088e314c4238872c9b6741dc7e587b2932708b40ea82888f171a8c0dc43b58afe0fa218ac993132e198c4c141b58c5a1562087c7331ede1e2c73087331ede0c540158edf076a442c08c808b0d661aac357869b05920e2c1c4810f036a1c9c6dc8db2836b39847b7852b21160f3c6b7410f8056398476f8733062a3dbc1da90d72216046404586af05920e2c27d81ed006648441df84db1b7e01fc08781b4a21700ac5cd8d1b009e021c3558db9079a3e3469150d78e663dbc85fc1ed1f8d428e0a68fc29edf31dc7b783dd1cc200ac76f808724121ab439c91610ebd3dbe63b8f6f1cc200ac043869920f2482435586ad1b721c9c39c9161214642fc1f3875118d542fe7308f6f0056482404386ad0e7245845df83d91775428e1e983d51b313eae02b918c9edf00646628e61003200ac043869920f248245c686ab19a636e43938e590ea20f5465c4e61862a495a6d2c28b05220cc41b482ca8ea341748258fc31b7a070c6d287511cc936ce29587a089a3091412480fe87db091c7d5431584161a646d985350e66085c1f6820b03da13447d18f9f09f606c41df8c130892113c8bd83151aed36ce29a8733042e082c0f684d100561a646d985771fb50fb6105873303da085c73083ed0d3213ec74f8f6f210200ac04386ab0e4e36e4359869b0d3241e4295908b0f42360c1ea8d589edf1ccc0f68217041639841f6802b010e1ab439c91611fb648e490485771ede0d8c144822d24353dbe6cd83d91b45134610b802b0706034c8a581131edd0fb610b873303da082c34c84fb1d3e0fb48408bb087db082c39981ed0d3213ec8a592110056021c35687391cc2458490483ed17762efc5e0863f09a2165c8514e61842e1ccc0f6820b00321a6427d8e9f1cc242046624e618032082c399803303da1a6427d802b010e1acc34d8217036606447dd822d1fb648e42bb8e6119a9428e1b19222a11700ac90f5081877e36fa837c5a121653f1e1df910a9f5b452c27d8f810226034a7d5c24b05653e567f78f739ca6415253ac115023229d22f1c38b071213ec20085e29c7736f42b2905c8f43013c82e904b1f6e05247c687a0862b473418a848c8e6703ac54545e3807a085c14f81390b65090e08d811514ed03ae2f183d10056082c04386af0d4e1aac6dc85e304b61ccc71d83cb1ee6011491a8f5701d630241218f949ee72dd47f48baa8487011486b8243013938ee1e58e3a8e6700ac105808704b602bc7b987331f2a31aa399c02b010e1abc16486a70d5636e434c84fd09fe41e479a85270e4e00ac3998baa9c77006412d802b171a38ec65c4f738796178a76fc019187536ce27d884123b614ec422473380921ccc81b80db00d11cce393837b20de40dc76f846107ea39542318732938300ac8a5829f21e213ec00e838b20ea1c9407486a91f05178e2f18c768f7b085c8db45e39516082c2f183dd138232422f1c20b0056178c0cc8b828bc700ac04386af0d4e1aac6dc801904b62e346d9823b047e45d20ccc0870d5a1ce43558db9246a1ef40b783e681a700f414f914b21e200740cc85e301a53c5604880e90f493c1e0b483e89dbf1c9c293903708c21d32755c7270d5539861b182889c7748b47ca41698e721cdc39d86ad1b721a9c3e187bd02d23e0a71bc36305190fb62c283ec9b6700ac71d879f010d1ee631b8eab0cbe199445040199b660e9c00c8f9f00321ee46d9c01907ba324400c83d1041631dc4e0c57b23851ee61eb8c6b07562a2a3c5c3bf1f3d1d7e1ed8d988ce31834845429b842e0a6a276c2bf214510661b0875e87cb12f41f240198ce2106400c83a709da48bc1e5872395c20eac6b8471f9dee38dc38b46eba36a1e1a338c019074e48bc545820b1d021acc3c786710c16106400c83a709d20fc42bb86c68ce319c400c83a7245e106427483f10b32082c6c88bb724562b42338c019074e10641e683cb245e13a41f885990aee082c33886070c1a494c0998aad0756346a338c67115be29b456b852721161e1c3b186e584823b92338c3ab1ade3a046d9908a836b006c0da8e9f042e42fc84846038c16422a20ccc7700320e9c27683af083248bc570441980320ebc10583a709da00ac2c2922f010e14ac35986ad0f1e1ce42a286c707d613ec303860d0c1619a43388aad15a20d8410b8ed30832270414d85f28bdb085c14445378036005c03c433780ae3dca0dec6ed0905029602b83a4803314dc1e78537014a)) (q (ReplayFast.packedGroup 6 0xac7ed83e903fe1ce43568e73212e06d465241c99bee36cc10d802b010e1abc16481c89b6737dc18e8db3040e1e8468e4db383fe37dc18e802b1b663e0404284fb0d5a154c79787390c4a0fa41038e5d9a4e15fc6944db39bee0c7488c8db29bef00ac2bb859f0b2637dc2cf85771b6607fc72e8fad07d21ce4356909718a939762ce85930b3e18b409983611cba47440da8d7f060637ec6c1919d1b0936ce01582a7063a2fc410380870d5e0b241c584fb06ba30a41e785511826189472c8719185612f445ccc0907a6308a153c02b0aee167c60990d71fb505a606b82e11706043c12d8169054e02cc54542a781ae0b845c18169117236cc1538a99022a3e0427d91c523710a9e087825b008a06547ab8199823e46f46524169917236cc0158a7917ba05a46098199010e41e491a86ab0d5e36e439386a7054e0f2c604419983fe44a4856416982d206626d9c10f0056096c2bb859f1b663b7c5658cc5022a065276fc02b1fb60fa439c87370e761ab46dc86a71ce640fc54c4db394f22f747838c129173043c12d8edf18ee167c1e683cf09c646f445c8f5503fe02cc6d94f558056155427d838b1f023dbc08f8aac917329e46118c2901320d5c1b3836d0c9a30ac31c88b3114a19b433988b91bea22da76fc10f0056096c87b80871dbe1abc164838b09f63d546d950f7a21643dc087825b223206548dc5119823e3152885c21f036943de53c819921af07fc0da90ad840e2fc2845d22714f1421627d8558863b04cc1b0821f0c5a0c748e281a523353f2e0878f531b1e1ab4739909719a20a746924fad840e34727b8c625062d02ce015837b010e41e435780b321093b7e01580870d5e0b241c5907906f60664059c5d1010e1abc35380b30d5537fe53a811f15210656015837b032937f61448b8985562e220b4c16902d700ac0b5414982920e2218bc553062e12423a4d09f00561ce439b873b0e3a1a9c3a4838b071211842e884030a5905de08a8176816748d402280b320ed348608f8d2097e72fcc0928c1c832b3e0471c80850d5e1a9c35585d1008a3e747c180b3832a02ca0fac6a503ea00426e3c71d2489065607781948293011438d8725059236e4354873b1dbd03e605c838881af00ac07c80d71706371c7b890bf02912b6e1df84db07e11e8627483bf07e105260158dff010e41e435986ab0d5e1a6c6dc872705920e2c6fe8ed51aee33141ae8d8307aa3564027905d20961e840a48f8d09de2b6a76ac02b010e1ab439c87191d8a3fbc8b88cb907a63332762ccc71abe45848854dfd9bfe37f463b9079080200c438c8e59096a15443158625020e3b1465c84c91ae13b1602b83b700fa3ad6713845a9bff3bbc6ff810f04b631dc83c802b010e1abc164838b0ba21aac1bd8fdb0e3239646af84690986100c1ae87030b1a13c4299912c9bff45bc0f6823a9bfb00ac2bb85931bef3f6c1ae8d829b9b086c2cf85549b8f2e0c07c80af1b8e0f2c545802b010e1abc35386ab0e4e36e483c9235054e31aa6e3cb8301f202bc545819918ed36ce1ae8ade854f00ac83b82bd008a457c85e8fc31b7a036c0e0832902060a9c7c68dfc97130aa412c4adb8a66371a081c2bd008a1ecc04d81bf0205270656d8acf097a2b52211c4230926188475a44d3825a134a4d1c11b024a2e22367c02b024a475c13f459986c2063a140c6cf01e509fe3078e8c847f0fa48c08dff0aba11820b6c21f2161035e07c810f0056035c018823f020e27046c083bf1f8e01e4021828119a2021c3f188370d5609fc6dc886f02da026a140c4e907e21664140827b1b3e09044d149c1821e1c648bb8d6c8e3300ac04386af05920e2c35687390d561c9c6dc90791fb61a5686b83e687df36e439390d686bb14c4845423f821e2ef211dc0312475035e07c810f00560dec12d8bbd15ba48d474080450d561abc83c86a7059241dc1c582bd0ba2065434a879f01ae08ec11f871883333a0401581992159040e06c83291bed03e61038c5506ba040c1f780f88f7b3cb47c043ef83fe167c0f6829f05160a4487683531b990d7607c81ff070607b47d64317822644ba07cc0f9020600ac1bd82e10b3e2e0c18b8e391f02021420084fb0d5e1a9c3de8a8a862f07fc015811302360c5c39286a91f962a2a18bc38b09f6471464042e1821e323a07cc103021e03e41708ca5006207fc0808d250b3e07b46d942e181f2040c0ff810f00562ab45cd8d250b3e3dbc0e4cf2d071503e6081810f05c207b40ff80f902560c5a07cc03103fe33442cf828b05220d4c1ae8f0101f20acc0e490f0862f04041b0919b00fe0fbc0c742e185c2044c0958a99171a3e747c081d509f6452a170c1031d8a0b840ff802b062e075416a8a9920ee1a94351871d1b720e2c27d8f2f1e6a334a18bc59f03fe466c4e08a9885c3167c0ff8b8d06c20a3414f91d3062e188c1704ec58206043c66882d586c20b52081c1031d8a315476a90f718ed442e1e98d88a1ef07fc0da8f95190106d601581b509f60e2c164873b07d215dc8de4ed5821e36040f6810f1f2a363c09c81ff0706034a762cb83020600ac1bd8ec51a3a329476a81131c723e0404286ab0d5a36e439387391dde0f9c1f48d1b21af38ec3a84ed583da040401880771daa4662762cec5198a04ac0808361031e07b476ac101006243dc76a4ec59d8a) (ReplayFast.packedGroup 6 0x11961d68ecb0f8615ec356873922c24812230c57b218903ae0758c60881b04e43168421092510162878f30843b008c14f803d009206e403481d501d206563d390f081d7090c0758195006e08720cac0eb0a62090c63b8461042e10140ca8b56880b0eac02490030e3a10120cac217009204e40ca84fb1e29101614f802707160e2406b84fb0802044c2028eb7206503ae12180eb18ee00dc1108ddd0a6210342308c52881b14c423080af09fe363a075c40d01d611940e985f70a2f081c68f44658a622d5c230c3ab1d923fba075c40d0a620eac12180af06fa29d468e8b5101d6330471c90331f021aac35785d10e4e1a9c16490bd206e145c2308e24881b090c61a84670a62009c1d580af06fa29d458780eb20061c7439690c3071617441fa840d0e861d1c3bc85010b5a13bc2328785230113fe10484fe986b3b5468e84670756090c057837d186a2c2471c90331f021aac2e88727217a40dc28b8e259f2e39522fbc0270756021c356900289ff009c1d5837d241645a427f84fd0e721cdc725871d1c4a1c9c91090c3206e17dc1fa91449dab0eac0878b509d931ce439b873b0e3a1a9c2304df780923b0c7f68024848737541214bf3858a4242121c24318ed268e4d186ae876b008c0348eb71fb1090e53a8243076a298c1d48049163a2be40769063004a1e945ab86a709f61cec6fb91b122d22d942bb8f4916c11cce39c87370e761c0c38e9008876b090c1d48383073629d41e083b50e663cac53c8bf3075204547678f810aee15fc27d8f4915c12fce0e98ad08e672fcc1dac02b075229d439983b503a634848018c1b184e3b2410d90ad0c5a0b521dac3a919a22f7410d8a991ea60fa484f83b5198e15dc25a8f7119a92a6639c873b0d5a1c7435387c3218602e48c1424394ea090c54c8a6316762be41d68049004a1a9c39d8fef22d237dc5ab8b6116ca189410d850f0b3a154a54cc243163929de39d8ec2848729d454c8ed5156e090c53b8f2b074e29e47aa8ec115a13d5626290e49e5729dc1f487390d5a39cc53c4a778af62b72121c21b0a1e3cf406a8401082e0e9c1218f2b1d9a0fa453b8739098a1d642ac860709093cae2bb8fe49dab0eb48008fe900462ffc60d8ed5082e3cf41058c26953329d454c83ad00463cac6688f2f84164822795ccb11e7a3f9420b857723823b2a783c4fb0aa13b261d49079010e396420084b51d913b7e39c909e9dab0eb48008fe91fb648242bf8c1b1856309c20b900c9d8b1ec48174e3794ea2a2a6ffca7514c537de264900e9b9b13242bf83ea9b8f0eb47f44db3875a34ea690c3ab1fd12fce53a8a988a87182c2a14b99857e07725c5c613090929d67cf83bd14e92c6e01a83bd1c592a4626483ea94fb15fc6aa4a7581be318210ec21d23e5037e6ea80de94e30ea46b74a6f878e12aa4d1c2c9071922e68f18b508fe7131425b8b1a81bf037c58747e38236320a06fc3d101bd1f665f981211a41037e79580de8f7b18e42bf84bd0d2b137c52244d186da13940c7437982723e2a16ac02b0e3a42141c540df9f46134406f41d39ee640f206fc3db05aa07b406f8fcd0d29037e02880a31f46037c0f6803307ae0f7410d828706660de40e980fe86f31bec1bc47a1843e167471b46978836403234ac10f1b0233446cb8c2722c23f2c39c45b386660582238c11b181d1056820808685ab0e9c7cf42b394ea37fc53841f5840e2a420e4c9a3171604645cc40a9882a02a406640d7853e035a0daca7d02362a1a0ccc8010fe6198c4034195853e46ca0b5ca6f1501035e01e80d682d304ac31692028293010c840414583d6079415940d787160e2427d84010b6502d620d8e02816704ac16a409981ae0b840b481b503320264087802b0106096c04386af059202d434b814922f602cc08a8ad11daa35dc1df88370fea087c0a241498292304c1ae83cf185102d6087825b02d645ec0598ad1016a042c38c8d5f00ae1f620b5c02b010e1abc164838b09f605246e68c128293306c01580870d5a1ce438c9171117102660cc81b502d20b8406b8098816b1e846bb4099829207fc04c8f531aee02d456887a1198e04543de40b5821e096c05a409983fe306c04c8bdd02361ef204cc149182602643d08a788133306c04c8bdd023605aa04cc149182605ac711836109d202620a4c37b02923d4c1038d1f032a331c08a8e731f0238e435586ad1b721c9c39c8ec50d2a0fa20cac1491ea6096c08780b503922b4205ac02b06f601140ca8dc7071202d405c8f8303ea398a0a4d0ad18363e545ee8149039307fc1b090e88293306c7ca8bdd005629e4845816b213e044c711847706c205220ccc16901ae06620dac16905c2035c01585770b3e06d47ed9230836b035c0b482e10b3e164c2ce8db30aee06d40e4802b07d21ce439b86ad1b72021423891c1022a3e5460d447180561ab404281130e3a0e242388f53212e02e468f8361021606143f18147076e3f0c6af447180561ab4042837b185211c460d4db396ea2edc5d88bbf21ba2f020dac199036a07266bb8f53182506d61f487370e76422c6dc86a71ea640fc568419996ea3d4c5db416982d22e0c17080d7005606d40cc80870d5e0b241c584fb1fc506660da81c903fe0a9c27d8f811b6604540cc4db397ba04648948bf0854f07fc2aa41b5839215dc2cf82a718ee)))) (q (q (q (ReplayFast.packedGroup 6 0x86c2114911961e315408c8c3a8847155428384231eb5068616282a5020e068448849279b660bd448d88ff124e23526d9c8d111ca23e4493c1bf118924864ab895b0cb6257a17dc2fb124219b432a89449243256c33989429223399c78e8910823b315408e8c3a92230d0c0748911151630ec6408b0f098e3a62488ccd51b262b845b28e99096a13141f88d8486d3425463043599242248c493865b192506861ac8145058a0a9408382c5054a030c7338911018e0da402f85e7034206ac73690b30fea24967b28e0d1b6634ba0d0c197051606cc0e681a09223399c488411d823a3202488cf1d15fd23b6492891105ea23b2211c4390845451625988c31a45450e1ff86050b7d0d1619a82c283b70afc1a281da839f0cc40e782c2a27b04141524061858a044406183c107a20182710ce6b02212cb61048b2c95e744f47108af2a27b047c711512f922a246c32e891e83a3252c48b82f511e5072e0e581d0927724ec896c099174507460e890f29c1b3d9455b493b804648d2443c47b08f2221a462cb990b862312499cd7716ae357c3c28d42919f15ec6c848c59c1a17aa461c8c3118a24cc2538944918b128424f893a91872314461849d119d091602d82450145449688c87fb08ea1fda88cc805111e11dc451474b81ba0afc3a5510b8c26048c2048930a1ef23c447d847511dd43ce06391728a1717e4193901f0f9e0814285432b8bfa38fc11a832aa157009c7ce8f53010a1abc35386ab1b7242aa86bc10b077a01fa776c05702163bb2862c45d096e4162834c10b00ae0edc83450bb829a117426286b90e721d9404f914322213a363058e8c86e70eb41b94ff9829a3fe2856cdbb1f193db60158f6d1f1942462ae90bc9d333ffc08d8e98a11f3f44836508b8dd23f0411a800f1f7942160a68fbea10303a422c50678e360b246dc87270e763f0c825849f07cd418e68e8d131a363f84598505f86f646d282cc40920cd3f861d4810e92e313147f08fee92c725bc4b1856712e141262fe863a8fa71e743e9504188ba011478443efa3123e0476786ad07de1ce481344d38836134a81fc15b12ed404e0279002a01f04841b94f7580923dd2804c069216e1a92449c10b20b10fbe1f786aa8c9f01fc03d805501fd18762fc88930c2918660df825d03b916ae30c85ab0c390cfe19f864e933319f470944f58cbe198c4cc43b380ae0ecc01a8f1900f610d427a80a4a00745847f88f8c99bb081c66e403782ce00da7b2d0f323c11be61be8f648bab0b3437c42998baa0a620b6c59d02d93fee09692029fdb0afc89e4fe983a6400a784c2051e113f8e1dc8ec09fab136c8924f219e421ea23a8cdb90e4e1d427e6c3b71c613f2e6dc870300163e327d9c52723253376105820319b91c661d487189f5b00ac1d48fda9f4f378c6604f8387d23fb47c145ad8b5a011a7d1c3b101a93dd61d68ffa807f00fc7ba4f9f874e3d4a7cbc3b922b93e5677884589e9700d47a54f938c16184c6944f0d802a3c320c2c101025606127c5cdbd1c6a412a792c33d211d005e00d801700f5268e01589a3011509ee0158f250719093e08583bf00fe13a41f8827b038a3e2c190824e9f170cc419e90d09eeb0ee47c94f739f4e1ae21a0c4c10c72204c1a088a4921f1ae44874761a376046c7d9876100021ad47fe44f189e23ce2702c1151c0a39ca7b8c6251ee93dbe09190489eab008c82b4ef9849a3be2798c23904e53cae108823324353c862c18db90e6e444278ac6f504e53bae35c87290e723baa779c6ab1b723bfc9064eeb9c760fa276ac5270afa4792515c57d224124fe2be8ea8921f08cc04f490b9fa20fa2484c4c50b12444439c87591c963bca2a4c58307d5144604486b30d621e3c37685110a911086210823a871f00c4775810122fa07b41c746f98d1a17ca0f0c2950df2078214cc2b701760a6217dc95912aa197449f42e985f60ba4487890905ce242a487c2f905da243a50fced51456287c3318a469457198433c8a2a9dab19d4339865b144506de01e829f036d3b26105835c8d9b1b348e08b1c8d9b1b345ab811518351b3608b86cc90470eb480040e187fa038405642679056208c13388209d6f080c88f4e55a026460271cd09d0b061ce47ed86e91b93000c6e440df81be026271bc67502c538967f88fb6812704bc0494e17875e42747f88efe9bef080c1ae4cc194ea011a61ac4b722fd2e2e43e8563110921c60158f81010e044c82f485b808a43aa42bc3ad1bed00961d680248f83215c43082f110ed1e9e7ea8ea88f0b0ea404c4747848214c410387708e87081c1ae46c9875e02621b9c02906e51a5e432885b05ca21c22fbc4bf1a9116b61d7810e89ff04745c5446580823eba0fdc2eb03f5118601b8c3a881b1a9c10e43f780460eb4024837d1c2e021c7ed86ab0d5e1ab439386a70e72460481b806907ce157406d82bd0e0603cc1fb84970d9218d421342439e4240da110c023241100de01b8e3681d713ec84640378486103401b822101d6376479881ff09f631dc647852708c110361218c77075a03ac58790011902119427f8119081a315227fc3ad1d961f0c2bf86ad0e7245841ed86971b3511961d69001004611946c791690af6482439d8ecb03fe084c3538113043a347a232c3ad08421f0427d84650226323c29391690af61ce472590bb0925) (ReplayFast.packedGroup 6 0x3aea122c801063e06ac0e888071cd21f443d8905a83a324744af89051296255c4ad85fd0ace127431d4061818a108c047815d068a007c70081d109f60cac27685c100c2060c13c83750aa619442ea82450a823374594424591fa23dc2b38e690a761f4c2c640618bce0914276848f00c2175423a8c448bab24740fb88fa8b8338040ae808f018a108c00f834503a20cac10085c0823b197408e45c1811e031421187ea893b3b143e8432b8bce336c2ea849d11f623bc47e88e911ca23e42fc86531a520cac3df8db11606170224ec49d19b517a666d82051a49178640288070ca6200a2eaccdb09f60b142ee82a50fd6081469285530d1a0bd6082837483a30314211808f02ba0d1400f8e0103a2336c17a85dd0bc206942ea849d11ca234413288f68bc3245c48081f711e50bd666d85e70ffa069417a849d84062cc217ac8fb11de23f447488e511f223442e6865306561eb48ab41d1818a108c0478e01058a07442f282a5020a069404780c508460b0c1998345003e0dd417a868f087e12cc4618c8885eb007c1ba85e71c02023c0628423048a0b0c199831f02ba0d142d9865109da127417a895b11c20da447d42f58ca2249c17a88c111fa234425082650b833a7447842f585ea097446a44ed91fe241417a88e4893b127427688ff05ea24122d9c5c70b9a256a276c49d09da246c17a895a89db17ac1b487ad11aa238c253ce3f2261127647d88fd11f23aec31e442382fe451a062c01f0bce0314744817f203a3e6c1ba44138a8235421b4c25d094d0d6e15f89f2818b007c062837502fe3a2217dc6690cae2572165c943119a12844af413f92b6233447089390e9624c2030c91500c2250a062c35b1d12031409f42798306104a13bc7fb0fce128440341a9928224544a2811d8bd61f2c898408f803e023c0c1837509ba023c0c1811c811f044c2f381a9011e123457f408f811e37740d4811c811f06a404741cd896e423a047c2c5022200cc089808f0bc106a6082811317e63a243ec41a18226221c88c419f99b6049458041618846058440e849d1021065e7578d22810302046944161893e128444c415d86620b0a09ec17b0b6503f619881cd0585018617a88f080bb194c4a2405b9242199c3298958803f03f4082801f066605741ed8160803f017400f80fd0186031c16283312059007e2f3825b034204f402d801f074e3c7407e805d00c210f422790f3033e065c1658345228a230c259820716b9018613c81a501463bd4579405d81fa041c08280c7027a3c7400f83a70bce006c13b81a503ca3bd4630806100ba06a213bc05b0bd204f40d0825b0bce0bec13b8e9e85f703f408281ab05f609f40e68da485f7179c0d0813d00b617a412d83688597234447782fb11c9016e07e813d0342007c70085e708a624bc02d82cb0ba225240d588f90586246c19884c783ee240a165c13d0342007c229844f128210f449b805b068a257424e8e011236179c4978105015e0b2c19988cb096603747328c390e9a1d4c26387d522610b2e161805b8342380409e801f08a6246c2f3892f087a24dc2278941020a02bc1578197059643cc328805b02ba232c06e8e65093e1d4c3ea913112ba19fc4ad85cd08ea1d3207ec13d1e3a068400f825b1c02179c16282a51c3616dc2e085b50bba17944738db3089e04441ab817b06da10f407e8145037623b446284ed12b6232c49b88f91292250448d85410bf2399417a8475229e186a276c4ed11aa238446888d905ea19a469448c5925224bc46b89310cd223126d9c01f14ea0e9c579c1a918c104f60bf80c51baa04f249dca7515de037c5d148ed84b609de13b83688bc3044c5f987d88547065c0d941a1822606840c18f1d054604145f942a3834204143ec41a182263c74488401f858a06841528105003e09f40d08e671e3a0a1412d82a2894f06fc27642a38bce0a8c48883698fd21fdc3f6880305f706fc5cc82bf0b8e383a151c68d1bf50a0e0928c808343007c2f085e506d20a8c1418e010bce0b142538e6d1e3a1f640d088ed05f631820d0ce6d03411f665798bf11662048468f43698bca007c1428283058a0a8c2538bf31d3e060c6df811085f707441c2824591de244c17a893083434254689401f834217942f382c5054639b46d984a71e3a007c0c18368803f068415185b7015a007a02fc12117fd007e16285e7034217842ee85e5054636cc706817b06ae0b0c122814506da0fc42538f1d1cda16d4074893b1b7e017c00f82770aa61f6417d8e0318c11f6663081a91d3200643ec41a981322c3a00fc197051606a400f405f87e21924123828b0352017a49dc2c50342179415184a70bce36cc706817b06ae0b0c0a283f101d2004c02a81cd1d3e086c49d4e0d894e3c7473683698d9a0da2701cc2b1a5236848858d929b67179c73682c5094e2fcc78e818312220da2253c17f022207b46df8e9f043204f20d0c2c5054a04140d0405f9e3a0d140a2824500be0a2c0ff81ab1cda129c587493b92760b0c02fc1e500be0a2c49281ab072d24ee78e8b0f136a0514161828b048a06ac73684a7813224ec55b4423914a224425388128343179c73381a1058a36cc7018423054a39d47068f1d1222318474c89b5212a06ac3f54e9994c60ebc5a84e0d9e3a24443fa4db3858a041c1524423858a0a940d08e670bce)) (q (ReplayFast.packedGroup 6 0x31c00f805d015a0c34187808d161506a602e80ad003e0c3418782c50826044404a8b57003e0c3c1868311063e01cc16284130222007c187830d012a3884205805d0622108c142825b035208a413c88048353150429f860b087a06a4518847b128d10f61aa8b1f15fa045c3fe4285858a007c039805d0816104c0888e21084610f42a0853f0c160a141aa84b386a6343a142c01f061e0c34162841302220254710805d00e60a145908af503521024518443d861e0c3404a8311050a2c8458a8af50812045c4984413803e0c3c18881830342007c1b0840b00ba02b4209854b040a2c92209c01f00ba01cc056830d061e2c2c6f4843c881701740568277003e102c0c1830f0622152c0d08b588817017413b801f061a0c3c1628111012a2c421f9c205164d0e1689b86168547173423d85f9057e194c89d417f82fe2fec08a8cac82ff046c0908bd882bb1f8c61e40c18052030202ec01f058a01740c1815d003e0c44187830d02fe0c7c02e818300e609dc87082a3020e0e1440287fd212a104a1c2c11b02422f5c1088bde863f21143f5847b10710a8e00f8285861a15620bfc05d030605fc039801f061a0c3c184831105c60b141518285099a1ff2142c2c5003e0b8c1888309061a01cc0bf805d054602b413b82851102223445a83850a8214ea142c5c5058a007c171831106120c34039817f00ba0a8c056831f0422150429e8229111e22c41f984ed050a17bc15f882c87e739b4671431f80e601740c1801f015a09dc187853b09664252151c183108620dc41f8845107217141c282a30ca6199c42388410872390c41d828507e6207c20582bf0e8a382202ec17f003e0c34187830906220b8c02e831f108620fc42282a1907a19a42d482a080bb007c1878311034201722d4d137205d15660f6807a80bb01cc056827700ba082c29dce6d1a8913b63da87af0ef21d1428185b1081501760bf8073015a09dc00f830f0622424c84a822900ba05ec266c20b096702b413b801f1992045414f8c1c80bb0c24171805d0a82320a02ec8a710ce205433485c30bf2023c83d805c82ff007c162817f048a0444238c3651bf510f641b883f10720e1462e4245853e007a0bfc073003e0c3403d8dfb06aa25da039c45300e501d6193856320fd01ce00f830f0622113c0d0801f00ea0d84039830d061e0234056817f1cd60efc1db8a75126505fe00f836102fd01d600f8311089e10f418781a100ea0d1405682c3066612cc122407588e201d2151c84510860a842e58eb880eb01cc00f830d058a0a7c1518075022111c600f8311061e113c0d08471087a02b413b830d06120b8c0bd854b099a363c1088b56899b20ec422883310861fac41c883d101617e43349021229e399224ec3d3078101ce16280c700e60442238c44f015a007c187831108e111d60238ce888e3068468044518416340a211c30f0622068218fd0f708460c7c4eb442388f611e44e6431f88ee2742150c8451066210c2e186168397072c1614229911e22a41c2888283d3269c1c289a4815b007c1868423005e066c0c1831108ce09dc17182c503d20074061845109ba136c26780ad0b76379c6d483770b520c7c1988229161e082c64741e9833610e40f44229905e21044228843108e159c2e1865520fd07a600f819b030608a419a8423058a1a141bb81e9061a113c03d4229803e0a84114402f805e26aa21fccb1022a2ffa114c01f0622066c2228423061a0c248a185b90b7a00cc03882288847007c0cd83e3830605fa1b7c1e70545066e00f830f06221242038c03300e2066a04ac02f01290cae1958813064a2192195c8a31142219445285c30ca6187203dc0331d3e01ea17dc47117b506860d0912485eb21b433488648597204c334881a84f32c5c08b8af68183048481c8633018109de00f8311061a1562122c1611b1107461d791c28353060c348837682ff0b140aec29f0221023e19282d6803f023c00f40c5a2a21f1202ec2f70c2d007e162801f00ba0abc1b7817f0bce1fdc162801f00ba0abc1b7817f030606a430380c506e219440bd81671c0216cc0ae86830ff6074440184750bd61edc3b784cd10021f9c1f1849f0fea10f43fc41d18c0e16cc328816708ea200c2f5876d099505763fd88030c0e16cc0ae41a9818a007c02e8e01058a0abc1b7817b06e205fc0c185e7100a19fc3fd81d105950316162801f00ba0abc1b785dd227901863d8915280bb007c02e8e1b035201840628423011e179c0e8c7f70b8e200a0d4c68905e9047602880a280c3007c02e811d00c20314211808f05860ccc1a28e010ff6057613b82790fe104760c1868b06e9018604780c50846200a02ec0c50846023c1618333068a38042f38061035605740e8805d122e231c4a6892b129224f425085b3023901760e8815d018a108c04782c306660d1470085e7065606a4897824505f601744a041a98bce023c062842303a206a4195c5c50ba224ba0d4c5e71c020d141618333011e0314211815d03a206a4165c7f104ee200c13cc11d100d06a649485d104ee06a2122c95f0596250c08e895a83a3057403081ab018a108c04782c306660d142f38453087e39b425988c3212a35220aec061018a108c04782c302ba0d1400f8e01030609e41ba86510d1e1fb42f3831f03560744122894d1256251c4a48e690b66) (ReplayFast.packedGroup 6 0xc3403884450d0a02340bb895512b2255c0e587ad01f9072e384902282ef007c171831106120c3c1868071088a19443488685011a05dc47c88fb11fa170c2fc832703961eb471f863b1cd2158c47281cf11e9072e2f588f882ef05dc00f82e306220c24187830d00e2111432886910d0a02340d4895b1262257c2d98ebf038f17f41938e3f03ee18ec4828563039e254a0d4c5f90a7e18542d985c3125d05de00f82e306220c24187830d00e2111432886910d0a02343e287c70f621e740bb81a903963fb40fb8903039e071a0e5c01f0ca21114038830f0622256c1ad8930838f09ac7f6853f12a225742b1858c835323e47f688fa82ef1efc71f82c5003e0b8c1888309061e0c3403884450ca20d543488685011a06a40bb88fd11a20c9c80f8dad0ac623d20d4c8e112be36b419385fd0c76158c4a941778f7e38fc00f82e306220c24187830d00e2111432886910d0a02340bb88e303520c9c80f81cf0ac6236a0bbc7bf1c7e0b1400f82e306220c24187830d00e2111432883550d221a140468dad02ee25444ae83270ac6407a0bbc7c50f6203f62e185ea811b23a448c891d123e244c48d853f0bea16cc75c861480eb1a443288071003e0c3c184831105c6023413b80fd00ea246448e891b11aa14fc0e38fec80eb03f413b808d0d0a1a4400f8651088a01c4187831105c605dc386870b0e221ec43e787c900ea073c0e581db11c6238473488d283b7454c26341cb92aa24b44ab85c70c2d01d60bb870d0f6203f413b86910ca21114038801f061e01d44aa892d06b623720bbc0fd04ee1a44328844500e2007c187831105c6072c4aa892d12ae05dc46e41cb81fa0234342801f061e0b8c03a81cf03ee408c48341a983ee234a03ac0fd04ee1a14328844500e2007c187831105c606a446f88db11ae238c47085c700e906a607e86850ca21114038801f061e0c4417181a90b6624bc13c8930835306a48ab87ad0f5e38fc3c9861712a6257c2b18327209106a64a8895b00ea257207ec08d003e194417181a9050a077c2e681cb0bf2185c3e287bf0f8e1ec43848e3f0dde023c07e86850d22194403881db12da091452841db8ca2455a07ec26b0a7e0a7c046801f06c6060c25a82e3068603a426e8215010603f20e5c28503be17340d4808d0d0a1a4400f835506c619440c184b500e20c3c18482e306860b14074831f039e0b0c0dd81cb0222018c26e832b03b603f45088f7d0a7e340a195c26b04ba278a18fc5cd063e286450a91570a7e071a18fc5cd0bea40843e287c70f621e748ab8a0d1422158c135853f0b19077e14281a9011a1a14348801f0ca201c4184831103be284c50b8a1b054309ac15f835b0f5a1ed43be86e10f3a0a844f281cf141e07042b1851d03c6163c1d6844f14050a8613581bf1731077e14281a9011a1a14348801f0ca201c418881df0e1238fc1498a5506b61ed437082a105af07dc4f842a180e2007c188868514aa1a44529808d04d6073c52681c117310a4e00f831105c60c9c2fe808f226218ec24a813d12c625bc0e7856312d5077e14281a9011a1a4400f83550ca2060c0388311058a1b743d6835b149e09ac149811100c60b0c0dd81de852701c400f8311011a0b1406380c300f607dc4f7428583521a1400f8651088a01c4184831105c60a145048a3f147608a43d69152845317f43848e3f011e44c41148968850b06a434286910ca21114038801f06120b8c1428a07140a282c2e18fed0bea44e2142c1a9011a1a143488651088a01c400f82e30bf209e451a8a3d0a7e16ac3df87091c7e023c898822912cd09e600f865105c60afc062c5c3018a185a0d4c2770d0a1a44328844500e2007c184831105c606a44c68991131625ec4c783270b8641fc2b185671312073c4ba4277834a01720d4c08d003e01c4184831105c606a2122d1310453125409e41a98d0a1a4432881a9130225fc4be853f0b9a17ac0e3d1370b5506a60d4899f1342171c2fc8eb9204106a681185fd0e1a1c443d887c9204226742e385ea811b007c3288183088a01c402e830d061e0c2418882e3048a069426e808d0d9a23e447788fb11d223440bbc5c7070a455a07ecbe7164a05dc64f408d803e0c3402e81ad061e0232038c01f053e01c203dc33101fa40b2038c05d08a6007c162807100f60442064c26b1a0102b6302850880f706b40d2864f06aa37ea038c471003d017602e844b00ba032400f830d058a01c41b08353022206a4161407180ba03242008277003e0c34187830906220b8c16280e9045202b40388111088a10d40b3817b06ca01ea060c0dd093e071a03dc29300f60304451886d1036225c24f832501ba071e0a986d50da61d3c38584270b5e023a060c4791136204c41e889110ca22842e28541064a03742fc832b05ae0d1438681bb0e261bfc28082bf09de20a40e3889c80f71ff43f5880510061fec2a08669185e03045b34071803e0c3402e80c9089201ec78d8070835300cc1b740ad815a09dc13c81a90406114213cc01f061e0c3411480ad164a09e40d4c01f061a210c41f8311108a017418482e3035109e60568277040a2d62114c039011906a622282a080e719a441e405d84f201cc0d480c7072e007c02e8277061a0c3c188808d050a2c1418f82290a822c42142c01f061e09e418887fd111211ec45442798352))) (q (q (ReplayFast.packedGroup 6 0x26a161c2c5058e18a416182cb0aee0d8426f82cd01322dec0228f8307d203a439b8f1703110b361f083dd0b450b0e1638629058a0d841f0806305960b34168828d049209541eb83c1106e21fc43788850cc60b0a166c09918c6319c5bd858505ad0b1e16282cd05960d8417a82c705c2318c2bd8c6485eb0b4404c8c6085af011480c899322010b46126828c859b0b142bb82cb058e0f7404c8d7318c50b1e16392191da50b1e6318f2f18c90b161b0821f0c5a469c7b891d1138637e416391bd0aee37ec16282cb875e3182162c2c507d21ce416a8c5f18ce137c25e8639148e29243358a22858f164c2ab42c598ca326416a8ede8587082c64b42bf859e0b4422c40a981523d7c24942a3844a06da150c58912150a661d68fee852b18e47728573078e1454254842501490a4e204847f0eb60b247968716850b15e4305836b1d19005e0f68559002e01fc0d785e51ccd030e293820b04821dc4001800101863eea13ec2111b8a1e1c3c88db90d6a372c00090b884f3011401383af22c508fe1d791710e4e08fa13bc3b901a9091684e8707230108a62be9114842b08e478841e380ae0edc6df41df8a56082475641db8406372486741cf859a17ca0e5c33d23e1071e2e782fd052906fe14c86cb203506ee2ee82c681cf039c84141a99c26155a0d0c613244105062bf918a819b0334068829f0281066e1d5809882f70e9c04c41778a4e1cd209fc45d096e3c8a09ec79f1d01044642688510cba214a07ec239222d031e277877f0eea140a062cdc31c9a43aa061cdb5013903060f690d6812b04bc6f4407b845a1dda03ac0231fb501ce42f82e510d901c6361906c80bb0ebc01380450a7a0fa480c8f8322021cdc0df82bd1b72186404d86dd0652036437e405b808a1e9200fc01f0a96007c03d805b00e2017421a8311061a0c3c1b0836500ea01cc0d08b0b0342023e1018c4480e72114039884280eb0684643405d80ba069400f836502f6059c03d805b00e20c34187830906220b8c03a408d954e29740908a7280eb01d440288030fe21fa43fc87e70fd6170c15f80dd064a17bc1b487ad0fda1bf40e781c10ffd01d603a886510d621b417a8479190d01d603a88131012206440d82cb057e11e40624075864a023406080751145023644b80758bf201d203dc05b033501d6047870d0f6201d445088a310520afc2e185ee80eb0c940608827112a225c15f86690be101860158e3d0719016e02e81a5003e0a7c02d8183088a007c186830f06220b14088809509261b3202dc05b003e0c3c038880280b701c400f830f058a060c03a80c701860184222830906220b8c09e805b11c2235446e86671d7206a202dc01f06220c3c0388183088a04f41628075018e030c0308309011a24744ab807b00b6257c8ab81c70f5901ee0c1833106ee10e403d8df3092a04fa046c2bf003e0c4418780710306111409e82c500ea0cc41bb825b0186073c186830905c602341a2843900f637cc0dd849501fa199c49689351c5e232207ec2bf04b6455c3da86e103b9023615f813d00b6455c04687b50f5e1b843c981a91c0e253a063c061003e0c3c07e88d3003e0c441878905061223fc2fc80711206170c0c1807505c60b1406387af0f2605dc12d8377066a241c10286530c2905de00f830f00e2240c18889050b86031c3da86e1057e01d40ee8311061e24140dd8345120e194c25982c281fb018400f830f061203f209ec5b30b8624c207ec1f70fe1018600f830d061e01843f540c3866209f41bb4061803e0c34188884500c201c400f830d1085018600f830d061220cc030801f061a207c2fc85cd003e0b8c061808f0e1a1ec4063c2bf0bdd030e00f830d05c6030c15188468187007c186807b101501862228071003e0c3418482e312e6273c4db82bf0bf2030c4e986532046018438640c3888a007c184830d136e0b8c1a2843900f606ec4e58961064a023c06e874080f712c409e407584ee01d407e807b08f605dc342801f06aa19442228071061a0c2417182c30376031c03181cb0a7e076c061897b140e3fb415f8e148187077c2e18a3d0186408c519870b039e1f3c73489e883bf17e430a861d0f8a0c9c3d88a3d1fda26420edc26b04c226344c8897b12ea170c0e7850b0ac626220e5c97313a6273c4db8fed057e17d42e183270f5a1ed43d78e3f0dc21e4c31d81e30afa1852063c3e3003d030e193856320461f5c80f407b803e111402e831100f6030c0d2898e8187007c1718311088a194403d830914121a1451f82290f5a01c48a98a3a80f705dc342801f0ca201c41868309062201ec4dc8a17143609dc150898080f705dc342801f06aa060c0388311039629542e382c300e2007c1888a55061a278402e82c5037601ec0d281111342018c1358e1080f7007c188830d13c20b1406380c300f60b5a0e5c1770d0a1a4400f83550ca20b8c19385fd03961eb40ed863b0f9e1c2c81141db80e2007c18885670ac6076c1ad89ef039e292a0edc01f06220b1445681cf1b5a25e20e5c7091c7e0a4a0bbc0fd00ea1a143488651088a01c400f830906220b8c0e581770f5a1c2471f81db08f6294c1498a1283b728e450285fd2262023c24a813d12c9072e527847b146905de00f844506221a440bb86510bd505de2e385c3146d03f600f82e3061e194434883110612) (ReplayFast.packedGroup 6 0x4447c0832e84ab18b42a7854d035a18843128163034e005412a8d2904d20abe243843707fe439a134ca1f055e0c541348a25143a1974514431593b626fc33b89d4855f287c18a898484ab0ba424482011926287c1a489be82c7058c1d381ad0066143c2a784fb055e095418fc3d5079e0f0212ac03d0072384c79d86270c4a19fc0a182e91a26095459842af879a127212ac6250c4e00f401c87d91f01058e0d6803d034e00e4287854f0a9a13ec12a82af0c4e189433f8163067e3cec144814305d2344c68f8b3117e2336c101871e82c70f3c12a81ad0066143c2a7854d02c60f5449242af84aa17fc0d680330a0e143c2a7854d0c96439c192816284ab17fc12a86450c7e0c7a12ac5ff035a00cc0d380130a0e143c2a7832b064e095419a90e7055e0cc2195c67d1bea0aa412a43278c8619fc3128627095e00f401c850f0a9a13ec1938dab06550cc6412883710b2220437b886e865706b401e80390a9e050c17443279a26347c5988f7917e1058e01e8039064e26647098f3b0ca2189c312867f02c50c9e19386510c4e190433e832a82c7050c3ec892305d2058c486432b9d2221644318881106e0bb40b143278bfe0c7c6fc8de5055237d442c8863110221bc41b887f05da38da192c013055e06a41ea83cf12490abe1d382af0c8a0f342908925085a0e9218fd01707b2192218ac343133613d4332844d06290c6622e8f08862315f410880fd047200046e8430fa15a39ca167ce4b0eb2130c305847d1e15071616781c4861b0d0c2bb826f04cd0b06111918681eb0b0407a8e1c85bb1a240e742cd882e123a15fd0870111049e8a081270da21c3a15bc5db039d02de15b80b681e71a7407942b19796019c58241e18ba6078205bc5c9016d093e28785548413117426290bb20c215842af809f0377448c255412f9dfe08e47d840e58436155a071c21104663cac2958003000207e46da90ea815b042c27483bf00fe02b46eb82b1059902b607281bb077e042c03f84e907e21164187921d01c60f34346818f02260f2c2ca85250b361a1c22b85db1c8e15dc0ea853707a225dc1868605015a13e42df840f041204bc1928b0f1892324487c8b8284130fc42bb8c6b18aa0df46448c8119221bac0ef40ad877e13a408583f100fe039422c830f243a038c4bb830d015a06ec346818f0226166c343845708020f2c1e884fb034a068c87d8319041226c459889a305b9082610485e8815b0efc08584e900fe0fc418784590d0e391c15f8457230a3d2c2088ed7061a02b2071c03301c506ee27483bf07e2042c03f80e5061e166c64740e5877e042c03f81bb0b6e039401989771dda056c21741bb828e13a41df83f10aee042c12783d1062216542cd921d063e10cc343868d0d02063c08983cd06563e6c19881e9045633740dd832700560cf42958e771d2e346a19ec02b01161aac6dc8fc317050c9e08982dd864e31620ddc1bb1aa108ae01a839283d300cc77641bb80560e0c69280830216063c089843301ca109421785bb0b7a0b74289822b19ba211c4d8808b03761aac7188727008631b41d0839d1b3e15ac0f44331865613a41df83f10622166c2ca921d063e10cc343868d079a3e6c647833102522c3a198c10b09d2063c127814321f60f2c77081ff18d60df41988c4f187e317c62e8c650c2611748034331990231546248c9117a2184c11a840913d50cbe1198b9686570f3408584e906220efc1f8831f0d1a063c0898433243a166c2ca807f03aa0f44097813300663bb41c98325161e15dc19583270056022c3558c811912417c648432b98822df487c8c6e864f30fc79f8b7a864b0c941f98b60864b082c1018d0a863f0efc27480e50216116c1fc90ae8623039427483bf021601fc713845b07f20f2c81f842e856313a415782b11d160c3c85785b707f23ad2187c4571c8a1162186c32f06724342038c4c300e23c3a184c57f18e10bd604c859f074e4522170c627053e089487741c5838a072a161c29f248e0a8a05cc4171da5019e03380b91515061e2729132817302e408a8c3b058e047c14e8c54817302e4014818718920b0c02382e11e562e0a170c187191d0b0e16182c685af12f4168d0b91ca641b20c3c113023e045461d8187058d0b0e7718c60830f0b0c62a40b980ce045461d8121015e020c08980b90fb22a1c08583bf09d2061c0c7835f06660b3676b8f8e8173019c08a8c3b02262a2c271810b077e224c1e883cd00fe063c1f8833324a645347ca409b9b72149c381800b1b95019e033809b07a22e0a04dc0b918ed019e05c8c77023e3154014811518760b1c03390d31e56323a033c1130052045461d82c71fc60b341e584e3008a025c168821706c239fc1e6818b01d2051c792809b050e1aec0ea806685a330fc1d58c40859b31242718361221239fa165c097013102e605c82c78242320205cc11f18aa044c08a8c3b1d0e0b2c08a8c3b022602e4161c62d1ca102e608a8c3b09be0b0c014811518760b1c08982cd017230fc6258b771db61c7402e838a817300a41088c63170a09e486180b91f06098473142cd858e021c3568edb17050b1e1f08047187e318c162c58920290b0e08a8c3b0052044c1b082c5058607fc04386af0d4e0b2c26f82c7225a39fc074806907ae01241ee8c6d1e5e31ba163c0870d5636e40229235220e)) (q (ReplayFast.packedGroup 6 0xdae1d5836a86df11ac381436b87522a921b4c02b1f490d7e0b38c3286b70eac7f44359804e429a0c3c133030d0cce1f0833286ab00ac1c542dd8bae0b72115c3bb04550d4e1d48748867f008c76e433d80463bca19ac02923d50cce29a85ac83c3070417281e0866334541058b2c85b70b6c1208235171d0ad61558dde838f0ad40e3432f99be080c599432b9aa609045d14327829a3e2218fc20f1a510b1e101802b04663dda152c5831fb50a4e6dc87271c750a2e0278f6c84ab008c73142438b0646c20dfc3a900560e2483c90350e36098483941ad87520fbc81941a79b763a020cac241013d053e01e829f044a04ac0ca40a9820a106c09680a8823f009c1d791a081470aac15290ec8027069c31380a3002600f428784fb029e06b460d8d1f023e0a2a0d6c14f034e189c0518013007a143c27d81ad17fe388c85041ad829e028c01e803300720084287860709f606fc7cf8ab7035a34ec1d39039079e354c12a8ef31745053e0d38627002600f401c850f0c0e13ec5ab8af916762cc42048123029e117414941a781460e9c009803d007200842878607034e2d5c57c8b3b16ca10241218293837e2d720d3c1a701460e9c009803d00660084287860715a22adc53c8ae10812090c56b81bf879a06fa0d3c0a30a1e13ec0d390a118c10a2e1d38f811a85069e05183a7002600f40d380390042143c2a684fb0d9a0a2c1638c1a851704845ff8e230716484c3928f6917d5090e22e84b9216906fe2878033093a028a0b1c2c71795028e12184b5002600f401980390042143c2a7854d0c0e13ec0df80a30526058c6a18ad1075e42320b1c1ad156e29e41458ad6814706fc0098163007a00cc01c80210a1e13ec05141bf848600f401c850f0c0e13ec0df831f064e0f345a84327896a0f346098d3b024210243908716863f06fc121801309aa35da0dfc243096a004c01e803300720084287860709f60a4c18f81bf064e350c60d83cb1abe34842748cc6864f12d414983271a922ffc22e81211e450c9e25a8f791846117479184e90d990a4e5ab8af916762d7422e84090eba1c5a145c45d02420a4a121c013007a00e4287854d09f6090c145431f9aee304c69d8d7f0242102422e814e85170a2c1f88b5085170fc4145429796a20a2e6bb8c131ef234ea121c01302c600f401980390042143c27d82430147028c1ec81bf05160a5c57c8b3b16c610241d78b8b20690a5e0df828b07c20a5c5ff8d5320721ab41e98d2f124a3bac1ed8ba2852f3de45e8428b9a862d5c60d83af058e3e02121c607037e06b46a18b57183636241d7838b1f020b2408f873b1a3e0f9c31384bd1b2506b60d68af916762d7438b83af1cb506b61218d49035a2ffa121c3af1ef20e2c72d8c22837f2b445318ab71ef229e20d6c121027d053e8228716822312e479140a38a0e147a009c621002a141c00980a321cd02ee08f8bfe814738ac214401381760a5c05186210a0e004c08883a3063d044600980bb052e028c31086250c5a058c01e803300720084283850f09f6053c37d83cf035a0a2c195401381760a5c08880a30c42189431681630a0e143c2a7854d09f606fc0098c61007a00cc01c8021065642dc7c0924f064a0c9c12192451755090e01082430092109484090088657298c5a38243084a0c7e715845485173e04927887b110a197444041ad9676352469d8d13156e35545ff828b1a5d004e0518621002606b20dfc0a30c42004c0a781ad874a10ac873414f8a1e318401980bb052e189431681630072153c2a68723063e0c9205dc2970222028c31086250c5a058c0d6803d006600e401080150a0e143c2a785df0a9a13ec6fa81cf05a63d6c8738e2b08ae044c21484250856318419580bb124a0f3c1978c6b0756298c5708a6d15ae2b7c4d1804f0c720c3c7c488bd1366053c0df432f94f20eac60440bb917626ec4d689c9138a271c05d867918550cae18f832704863e045a3432794c62ab404c820d15510c7e63583ab2372298a16dcceb04662e9a14bc4db090e122405186250c5a058c0d6803d006600e4287854f0bbe153416f8c5505d2137c0e7829712220b6c3f0907c85b724441ac41118c42141c71583d707a20f6c31086250c5a0442157cd29041a343a088c50f0066249401e80390042005427d90e707fe109415781111a52355416d8c2a855f2d1c53182431675044649281111a9234bc69d8d13156e2ffc145c4bd023e0dca088c38b05921cec7c0811324a2398424640a38066143c12a8621002a0abc28785070222028c00a84fb00720e9c31090e71c563d6c1ff8113084a10ac587828b1f0234ba145c22d1f1609a68968b92822318b4051854d0a9e069c1458cdb0c4a06b4088848909be0dd416f82e88223143c019831f014618942a6854f034e0a2c68780390c5a336c00a826902c604441038325864a20f4330867313bd0c964ed89dd0cba2752088cae51656090408842db823e3e0212ac3d104a30f5c1e040a384b6005427d854d0a9e143c01c8269074e18943168163034e004c12882df055209541ba90530666137c7ad8113014509a6310844721ce10ec1ff42518c5a188416d854f04b613ec2a6850f007200cc1d3862502c6069c009825506ea0dc4155831f09be09447ad811302f2028e051826904020c56420881f04ca20ba134cd291662) (ReplayFast.packedGroup 6 0x13b47d383dd03f63192276c05b05422e0a194c329179513a688285890a6a30ec12d83e115062a040238ea90466299a257d1fb03bd0a660988f7c83bf320408bcdd50532020c1cd800d1892378c08b8095191e16240ef8c54822f318c2c481df022d12a66ec83bd21ae068c6ed4481898a30ea14cc0830736003414c8c8088df2edc53a8ad085330a640b38461005a3d04204871b059240d46dc87270e7615ec8b880dd17060f7464843298a6a088c1f08047178e0a845b541c3a2e203720a9c77d0c6a401206ecfc31b7a41748258329038603740a987810da90a666ea82988743322c1ed8b848533088c1f08de3008e312c1d08b850486419c14c8c9488c3088c5e843a197a63d0464142239bba088a1cbcf8705830f6462f429987b2365a111c39b010604a400641e194d2011c550417387520eb45594135896a3b6a08bc54b189d01be12e89e6801b00345878dd500de30ec02d80bf098a03c68478c48817f0f745c1406f80b602fc027811701e20e9c6ed84fb00de162406240f180b602fc6ea80f0822f37546a183a901e30a8468040bf87ba2eda02dcde3191d00960238d44801b00340128c3b1706016c640406f9baa340202dc4c5095e3242012c00d1876009402d8b6116ae2d8c57780d5074e120202dc00d004a30ec5ab8b6316762bbc712903c804b30ec012806f00b6367c5de8f211baa342a02dcf7d0a1e035479e8113074e10044b8860722d500961f080251bc635441d483a0804b009402d8c8f187632445459051017e2e8c7908ce6817f4144832903d0e7e1bd405f8f21189102fe8288f7d072e2e4c2c191f480d747d45bc405b804a2edc6c78d9115a2350c82882431a01009624a8c3b004a13140788c60804b125461d8bb71b1e350c11380f10822016c2bb8f2c801b30ec01284c507b600341f08b6308c22d7422e8b2708de1522012c3db16ae00361be8c3b017e13140f0800d004a01ac29390d50e7241846ea8d071212348c11190fb151101ae61d80bf03c237546868909221e349a012c37d075a012414c873b0d4e0094035857b0a4e3a9c6ea8d071212348c1608135179d01ae14c87390eb201ac74d8c2902e6349a035cdd51a0e309448481731a45003629a84c506fa0f8403584a90a4e118486a84b30e72418426290d50e721ba467284e9022e08d400644a986fa0f84276845d095229d455c8fc121bd12a629a83e1008e12a467544ed9a9a3e9c56c406b8a6a0df41f0804905321ce439b873b0dd21a9c012806b08c212cc8da84e9898a33945fe89091a46088c274406b85321cec35387370e4e1ce438e8535098a0df403581d91a9901ae1f0806b008d078661d80bf098a37540f08de31a16365c2a4845d08df1be439c41e19bc6367a0b7c027075a43fc0e08422817f01bc6ea8d911a0215ec61d8d89235e1cfc88786f523ea347a037cde31b1d00362bd90d50e7e1e64293856f0dea1ce4374806f1c960814863908b02de47e4814827304e20aec001800d08de078405f44e9a18e05bc27d8191036d101e6f18d5081e3409c39d86a70e6e1c9c39c871d0752009c076841121860e2c20380f080d7096c03544e394ea2c9a266c047170910460138410898f3b8c54544b388c2011a1a5c4031a1e0d2c66d44b1899212fc6ce439f94da3b8c5d140ed80920eb40139027073e3dd439c873701da1c7439390c307160e742e88f98895f389486a44ab94ea3122254c37d098a39bc836449f897e227a24ec0ed1ff1121e3d482390f4d05be11a8fbc80d70ea402480271eea460403589870715016e7e7816f00b512067128fee88fb36e47db4403868e3aca1c4c38b0712174420184f081e30ea40248f75230201ac07884ef03821c1c2c186de88f72b4c2c18aa688f30a7c878841f020e4292239d10304e511c6103808888c73c3473c44598e6e438a22bc6030d860502118c3bd01a9049e3748e4b23f23f047dd903b08e608c40934077806643c400d810700ed0c5e31682d4819700c406542d585aa07fc7d688710aee3c1a16ac2d50e7246c48138577096a0c5a055c0ab21cd115638e8354881f00ac1d48fdb1cae15dc2bf84b5081e343a229c3a901bd112e2c1844a88a3459c3c341df9fbe077a227c6251a1d112e11c9018887b13ec6e1443b9e9e1cda21cc1410c1e130c24042438f523fc412141fb846a149c2c1909d1fba1ce472586e903f64882219c7f316310b3631482cc8733376c2208398885b12dc8074359875a465c81a91b11caa43fc27785d10e76070435386df057a0d62214c46322a9108e8cb888b2069104e1d6837d22d2149c399424583ae0912140c027075a46c487f9197206a395439b873b0ba2102427787270d4e140481b83590ef6036c15e828088230eb48d89197206a395439b873b0ba213bc39386a70a0240dc1ac877301b61a82207c625062e07fc8e6440b880243821b5c36b19da0ebc5514341892a05341a0412f8a4e15f409743ff9fe242121fcc115097e46a21f9cec71b990bbe434880105de21721f7ce411875071e17e81c687c746047558e80877704641098088864f046c19343a38bee32c2104c14d04110e7e813872b073d0e866b68cd1177a365c8098d80872f2e6c09a8b748727417c39b438d809e0c6207ac0db01e9071e2e781c70d3e18521c2c23900563dda1bbcd1d0752346a1b8c20719b5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344a02ac17f08a601dc8ff8f85059e037c02a407780ee0e9c06a84ec80ef08c4229821b02fe0b3c291807700aa11c621d8d4280ab114c02982cf001a01546898eeb0d5a11c203bc1ed00ed11e60298063059e0df422744538462103a227c5830a62080c11a80890d661aac35686f50f321a6c381873904e20aec13984a30ae240a42a490310cca126425386dc881f13b42278c4882ff014c229840f02fe3b9c167806708f105fe207845302fe3b9c5ff452381be0b3a23cc55b08f1103e2298053059e103c29f852300ce03541d3850f059e3b342bb857f1e92343a29fcbeb081e148e06a83a7089f014c23a82ce881f0b3c2278067081d11d61018e38881f114c0298bff059e0c5c23a8371081d11d629182ce889f114c167847500520b3c04286ad0e721aac6dc8053089e00cc67385830f5242745d183a709e230ec8d7850288eb11d4029444f859e0ea476782d50b0615fc2274475859e2ffc5f585831d9d114e118853f08ea0b3c229812102fe350a229c53f059e114c5ff453f846211d4167853f0242350c167802900a60ea46428d008a7f014c1678bff17d6148e1d4802b190911d6029855b08ea08c423cca75059e003402a8479035a00a404286ab1b720cac6de447997fe06b402a44758462014c16784790a4600a404286ad0e72339c6a1858308ea438c2818ba28a4711e4167837d17c22fec2c185311e7e11645b783db17f911e616783a91d9e160c5f58f531a010e3e0f6810100fe0e9c8be838f0f9a092c76c853f050d0fb60f6821708f1023e86b8c3a80a7023c0298c8e872f29d43c28d5080a708c41cb805302fe354a0e4cd47024230020bfc453059d032e08d8115183d014e10d81ed001a164c0299129019608ec48840cb8436164c89482cf0f76476461d4053859e1eec61d811b022a032c0bf82cf08a6014a0bfc2cf0f76114c0bf40cb8226086c53a81ed0392032c5b9423b883608ea1cbc2cf0af20d16006805594ea24ec1d48ba280a71eec61d859304360e5c0f6803307360e9c6f7801b00aa014c74f8db7035e148c1f68289068a15d21cbc04f20060e5a2bcc1ad18c115ae6dd90ce8acf309c0908d8e8ac73cfc167408f811e15861188c8e8abf107c08380ce8a7f15dc0ff82be88770494627408f811e318205fcc3703de079c0aa8892811f023c16780bf08760b1c685443b859e0ea418b82d50c4a1c641578371059e00ac29f40bf811e0f842af80bf17260f7468640bf87520b3c16a8625062e02fc11b858b04063eb211bc3dd178102fe1678da31a4e162c1068fac811f08dc6a88237011e30ec05f82cf1a86339c21d8d5508ea2ffc1708d13024a3cfa23ac2cf02423cfa21dc43b08e908de05f8c8f18920b3c38c81ff035a00ac1d481bf046e08342bb858b04c236f435c8db90e3a1cdc1aa902709f611dc2a98d1f0c4e364a211d06706a9023e05f808f059e350c673811b1e7d023e16781d3011e1c6205fc0bf1aa60b3c1d48d0d0846080c72c455f899a35422aec1671221156611285368a8303542208f3c8a7f162c11b453d883e432a151c29f025641d4067801d0802369c15144d78a6246fa0acc15909ad14ee5768ee315cd14de2c890b085270eb435186a7052629da292c67713f1147e1d486ab0d5e1c9c35382c9217a14bc8c190c106aa070415e84ef0ba21b7a28ecc27062e2fc20a9c1dd02a61b72237c3d91a4d00de04386ad0e721aac39383e108de2edc1d683e9217a00dc72b91610aee14546c884c91b1209342ba863f1b25144610f904c89ff0f8453a83db124a45c46a444078236184c27f84070a21144e1d6837d1dd61ab4042846d0e5a15842ae8dbd1c6a42f2285c57f1b31040e6dc81028a130df4284431787520c5a122d0890d5a1ce435786a70d561c9c1d490790d32174401582c5048a14ba211cbbf1b220f6c25b8d98846f0ea48d887371b721c9c6de905d046e108a22ccfb908b1125e24b87028a131c0c39390908a070f6c6a441db8d5a1ba40ed450180520b120c9cdef1a2607540c944f98b0a2a4227ac1591fd513a62628c8088eb162c8c5436f8a560dbc363446b875a008c162440b824a09fa167c00d161d01c6261906d0e7201c4167840789f6102a10cc61f1e4d07ee1328f4c83bf208c61d8023075a013c0588117026a0f9c25a8edb0d5a3a04194826b0f1504d639c873b0d5a1a9c740826b1cf9045e8b884b70e6e395c6dc8261013902c601183ad21fa3b0c7ed873704ba41ca01cc135187500360fd84ed03f60e9c8ae800c804b1afc1198f14802f00945dc400d83be005c041839b0752003427a84a91a85005e08b80b1080e3c7410c803901060e6c1d3801721ea0032203c47508d6045c1d4840688d7020c1cd800d016211d408b83a70752339c274820508d513a601c84f088d7013c29585891e12423c79b846b1c9d02c62748116802302c400844e989d211d6041839b08ea12a400644f5875a2b42278ce2d174513b61d48c6089d30f841cd8924898f38b45c144af9c5a2dd223ac1fb075a2a2a230ce7117dd037635c872901b90ca66dc872701b907ee6ea81fb1891088e23a8b9483f7077c2578c3b00b616240fd846110ae131a0fdc05b0b1212bc61d81fb10ae096c111832883f7077c882805b0b120fa439f86f50a6a12bc1f084e903f6313c66082a116f107ee02d83e1041e) (ReplayFast.packedGroup 6 0x6161d482cf03a604940aa82810342336c13584770a5e3ba4860417f82e6005c167805107522b4409281550406336a0b9c2cf075205fc167903300a206140b98ad0830b0b3c1d4837d20661aac8c486ad0e72409c234870300561abc1648533071105ce080818480ab0144568401780a20b3c00b8055150611ac61f4055802e14d402882cf07c20ea40158047058a07845c88f5301a605bc5b6401780a20b3c02a8113002e017c0c98d4519c62acc0b982250046087454286a48327044c02882cf023630ec5418c63011b0eb4167822505c20874353873b07ce130c633405f9a86017c167401780aa044c02882cf07c20ea4015808d02de005c11280d70e4a1aa410e8ad082df0b3c01583a9022601440aa81ff01ae1c94354821d1515023602a83e10326005c112808d023215dc06485530c4e34042c58d92819301241d482cf09f60d5439286b50d523a040648e7c82330124167802b07520df41f490352346395439b8a990ba205bc2778727082210a41ce408d844a0ea402882cf001a023410184751f5a1a64569811909f614da0c9c2cf03a601441d48f5302aa02ec14081a108ee064c86041a186a60b3a0c9c04907520b3c39286a91cfa09ac5f54155a0f211dc72c405580aa350c02882cf07c20e6c0aa82cf1876208c0474155811e0eb402487c31d961abc35686a70e7239f41f384c3078235546a88ce706ca0894135826f1375023e0288ab680ab014416783a9231240cc7c08ecf08021ab427d8739204e015461d90cd059e0144767903307523e0427d857707c205540478017044a154c3138119030b091428f4155859e014476783a91f0213ec2bb83e103fe023c00b85530c4e040408ccaa70b162b52080c2cf20661abc3538ecf0752012473e826b0a3d034e1d482cf20661aac35687390d5e0b243538f81047e462205dc20314e5023e16783a91ea62f4202ac3e103a60d6c264801708f6156456a405181763c7c05d805103da023c02a80bb08fa0b3a02ac05103da0b3c069818500aa30ec080917d00fe0e9c0c98089057e1aac2bb8db91b7a08b43e6828e80ab02ec069818502aa0b3c02a819301121aac35886ad1b721bb439c90a3023215ec29380890d661e3c15f8545074e13ec20f90e08327055402a8535136a0b3a0c2c0d30176014416780551fc229d40f681551736084c0c2808918761acc210838f0f1e2edc0d08bbe830b29d4031819307761ab439c86b10dda084c2628fef074e101a0aac0d301760fb402840d38176034c0608050823304647718d911dc60f646c44119898a3fbc1d3840708de348a069cc3b01a6015416780c3041602243558db9214632441ec8c8881ff3d3473940d381760b3c02a80511fc229d40318b751ce61acc35886ad0d361bb439c84f91782034c5df820b077a064c07f84c5080e2e6a07fc59703da00cc10b83630bda08b4123824b1f76064407f911d20e1034e167805500a23f8453a80630af644440c940bb80a20b3c02a8fe103da14d400683e1073602ec0c2811301a6418c08c8125187608ec62e40d3842e034a05dc2cf00aa01447f0800d07c20e6c0aa818505ee0b0405d906285ef0614167805500a23f8421f418582aa0144167805503da00cc00683e10736061461d8f290582418c10980890d5636e46de822d0f9a0a3c2bb9233057d0b06028804f03da085c8cd84190aee08b49199018830b0554167805500a23f8453a820b01121aac6dc8dbd21460b041954155868a01460288f1f05ed01460aa805108a6339a0aac05100aa14d41f08ce7008e2e4a05fc29f025641d2028c2cf00aa038c17b8397020201440898155059e01542c482111f5a06146a180bf17450e5e17b815500a20b3c02a858904223eb461d81ef8232079e0898107030a313c8ff8c5c80a3055416780550b1208447d68063081e0e9c02883211e7e064e1cf8bb680a30bdc16780550b1208447d68155081e0e9c61d8f3f042202242c486b30dea1e3c028841f087a39aa028cd43174647fc028819282ab0bdc1678055042216248bc8c3b02020e5c0898155030b0ef42314155859e0154108858922f230ec09280e3059e01542c482111f5a00cc06f8b7b07d230dc39f81d503de079c37a8275189e0d0c0aa8184872f0b3c02a82110b120df404486b30d561ab43c7873906de41b217bc2f708f20e5c16784a302423b8c68044a397d60bde167805508f20e5c25180e3059e019c02a85890066129c1f483a7095d049e10886ad010e000c3748e4b23f240ec17b8126894f0b3c02a82110e721ab4043800302ce16241be8ee3077a0c845b98125024d128e23c8397059e30ec23ec11b022a11f223ccc490ac611e223ecee3183511e61cb8055059e103c1d38033098e084404486ad0e7241b461d8ee309d10e5e23c8ce700aa0b3c071839688f30e5c229c055059e082c38c444f875205fa207c58904220afa1cbc05500660b3c1cb83a901be339c5ff8ba3187600a416884bf0a050e5e167817f19ce14045ff417f8a6a0f840158047058a09a206fc3a7075213c202ac56100a901de23e86aa80ab0b3c02a839700a63b8c2074053881e015416780531b1e01dc08981250abe0a7c692407780aa11e4685405380aa014c03182cf06fa342c2b3844e80ab05fc03b8f8509da05fc229807723fe07b47c2823b18760b3c02a811901be)) (q (ReplayFast.packedGroup 6 0x30c4287816c81630df41678173075a008c05880c881bb15ec61440c981da0b3c06e812502e60eb48008c3b001a101406440ed81da0b3c06e81250242044c0b983ad200230ec0068c2701aa3cf462a844108921662076c2cf01ba04845f580dd059e05cc090808f075a11d461440dd811e05cc1d682cf00923b2c0768135213a45c43af8bbe81af1cb406e408f86fa0b3c0b983ad0046023c058c46b01da082c29590571cae3f14355408f82e60eb4167900118760034047803900aa3a0400b812507d2014405880d71f0e032206bc08d19b502c61678173075a023c01c801722e240e400680b11f0e2f4a058c2cf02e60eb401c80171d020fa402883d917d1023e0478173075a0b3c8008c3b001a101405881250193023469240b1811e003420280b102e60eb41679001187601243e180ed0d5604d42c5872722e2368481b8425019102c6167817300460eb476583e91fb6044c092873b03fe1034692408f811e05cc167800d04b63e1c076812117a5023e0588577011d02c60b983ad059e400461d800d016202ec81c842d201e1aac2618727206e42f42128515046e032479e822f01a708642a840c99b2e05645de40bb87ba2dd2058c3ad0a1e309c21683a0811f0b3c0b98023075a3b2c7ed812104062f1a046c1050a79017e202800c80bb082c1674011802201a2028c26b04c206e435b8dbc80730b3c02483ad0d561abc3568db90d4e1ce46de8e7d07d2099419f4017859e3a041d69226801b31841678173075a0034235805d059e00347f0844e801b05cc1d682cf001a025c04c82cf001a06b4089817300460eb400b873906b600e4813401782e6003400b82cf0d5a01448448cdd059e05cc1d6871d0d5a42240ff800d002e06b4028808d0226008c06b806717d9005e167802301620d62006c173075a0b3c006825b030a005c352872906b614bc8c19037217a0af40e080db03ba019c047401782e6003412d82cf00460d6400b86ad211226a4028c173075a0b3c38e835509f61ab484481ff0aee1552006c01702e60b3c1f0805f0d5a42240288173075a0b3c02f86ad2112003423382d502321894157858b06e1017e1d682cf0d4a1ca41ad852f230640dc85e80db057a070402f8cdb0a3e077484b808f81e61b8a02fc2cf075a1ce41f486a50a5e09ac12240519a4a08341114017859e05cc011801704b60d642bb80510e4a1c74354835b0a5e07f461d405180be05cc12d818502260b3c01183590aee085c00683170f0a0eb41aa85e309f60a6c0289027096a023c1b092131cfe062c14681e50395023e1f08c3b0966371c6164051859e05cc00682e300a1017e16783dd0f09014654c851c802f0b3c006831702e601241d6846707c2011c1118119048a162c135813502022f0c2979027022618a435284b5091e1c748ad400d801a014400b8d4300be0236121808c80bf0b3c04b805f0f0a0eb4681805d8e320cfc02e8454811b0eb402782cf016209e40df81350e320d54813826b0ea21a8c297405f875a025c1678099059e14d408c80c90aee0a9c38c401780a20eb400682cf20020154089808f002e085c02f821d0d461a9c1498db90e4e1cec0e14017801a014402a8113002e0eb4167804f011a30fa02fc00d00a2015400b805e811f0b3c006805100aa005c21d408d8896077a02ac3ad059e1f0c76580ed03f63e7200bc3ad059e40040d68155002e36e46de805508260174211832880ab0eb4167900103420a0413080d280a3003404b8051059e01545598785059e01441638aa680ab00340288ab7012e0b3c3c282cf075206b40aa81251ea6014405d816f058e336a00bc3a9059e1c6c39b90c108ee409a006c0551a8601545bd82cf002e096c04780ed0242044c04683ad200230ec011804900aa00340bf873b02e21a9c1fb8e7d00d207fc0ea80e906623d740b1417f82260f9c8b884b508760d847fb8c5e82e3005c04783ad059e400461d825b01da0494046804900aa003439c873b0d5a1a9c7408e7d03fe07540b8824d08320cc2076c2cf004601241d687c31d961aac35786ad0e4e1a9c39c9037217a39f4034917103820af406d81dd0dba1df431a84270b62117c2848518811b023c00b808d075a096c13482ce811b0b3c00b8055011e0eb48008c3b01da04840898471011a2ffa0b8c113011e0eb402a82cf0392087468b40ed87360b3c3e186ad0e7213fa047c08f00ab005c16783a9021e05fc6c7801707520b3c02a817f0132086c12d83a9059e043c0c2811300560d642bb83e100a20e6c0768c3b07ba0f0441b8171204e12d46c882072392347c1b68ff30f42062c0e2818e82e30b3c01583a90e722a6438e8c1b01ae145a076c25b07520b3c08781850226371c1ad871d21820d5420084fb01da409c264835f058605b461040ed8e761a9c076817123050616167851f2065015602a817f8752005c167810f04b605cc0d080d3859e034c0e98281075211b423b84c3096e430438d87250e4e14243549037217a14bc8c180db03821e6a0b9c0511515005e0b982cf002e11c40b98d43059e05fc1d687c30d5a1ce41f384b50d561c9c81b84251d9605cc8009171098630ec0c28583171e0f6c6724185974635246aa84f51aa505fe0478173802e0b3c1d4802b02e605fc0c282c50666336c0928b90830b05fc0b98017030a311416782030489) (ReplayFast.packedGroup 6 0x15fc6864073831a01be11f8159001a035a029c02504c2154c287806f00e603ec0e182450a6a35c40e480531b0e2ed45aa835d1a7d01ce2a9850f21d2249400b406f8aa6143412285d90be60aac154810d00e609142a9850d0be60aa432682ab0bb237ec0f2850f09f614d407d8257006606bc00d807d088e1134068818f022e01bc0b98cda80e7096414440259bc607a4122826100e607842ab81ff0436387c1a181791a1e36146d18bc115c2160c022802482f3088c0c985e082c305e40b082428433212c43f887d0aca368a0f0c1cf0a1a1542039c1e900e5074e2a8803303460422039c0730aa1071e3268647055216d42f9418d846e035208bc1d3022e0862039c557043609140ff82610a6a13ec28781ab031a07840e1807303960cec0e382d9067244340898b0f06d235520c6c557035614342878261048a14d42f982a90c9a05b615482d31cbe0b640c68073089a05b40e342439a9e09ec5af417f82fe31f2111c18102a5063e1218053031d03ee2a982450df6143428789250782091c441887f01f621bc0e78e1f04462e2c0068d8281f719bc07d4261844a155a0fec4df01cf039c0fe88af0cba22ca073c8a51142196c44f4015802a039a0e9c66d03a5033620d9206807b00f4066425f848a3d8a12ec26510910666475909908861a5c33c866110f1050e3ec8143033104966288125160d09366ac8d671a5e2d1c6af824b88ba00ac25b81251e45091e11783c1106d0886100823e802f005c110424587aa032208bc0810692077c5138df90cae28a2037c24500de045a122c9d9137a19644eb406f84be01ba100c20119b6080c59741df8692077a100c201040e2c8a121cd65169634d47bc8c0c81cf0ff4073423f9ae22d1c6af8d671a5e1b3c68d4237888e3cf20e3c88310b2221443785f50cb2071a117c3a701aa24920e2c1c51105088e441888110fe199c6b840e781ce10ba110cb47013234ba0b2c1650319042602b83b71be103ee1368d0e803f03ec00f90ed0211070e0e182210cde19d445a422190ea199c43b421d804e00b40158a56836337ec71381b08397072c6c24219843212e42618cf883f731240fd8314843333fc25e8cf68427099c18a825d04d6213a0fdc1fb10560974427415382a607f44598657116107f63398661116d07ee13582611041054e0a988a283cb00548f341bf837e079433a8663116d0796457865f1165078668e8cdb1a52162c0e1c8b1115e19ac4394155838605520efca0113f20bc4513416d82da34720eec9ff0a4a27ea0e9c6790cc228b20e5cd55075e2b820e4cd0f040234a20e2c8810ca622120e1c1c305da1fba0e1c85505f221820dfc87310ea196c43c41b985da28020dbc0d71a3906ce17c82e713e9035e5a880d71a7501ce3e0807305d60bf442a41ad8f7222ca0c9cb0f050631520c8cea11a39063e5aa8d7d18323de469f416d82da2ab20c5ca1f1bda290c32f8a1c830b12dc643417f96ca2b843648d5482e705cc0bf89fd05f228820bfc305060227da0b9c9af13ae0bf44de4171843614340d28e0b052105be25f8a9682db0ebc6894163808a41dc35b809c82b3005c68d4117822e260a0aac83110660b9441a4117932a19644cb4103808a008c19384b7075e3d4c84f811721521cdc081910082a7227c33388a0826b141477a4119808a0c9a080c1d5186d03de7718b4281e7015c7e640ef87a60322076c14d1c09037626484bf1ad5023e204808f1ef1036e83480c881af35dc6c286cf1afd034e22e90588177359c60484090175032600b8c6a817730d460440a7807a0a7c09580f7014d02c60859042811f45642424069820a015202fc14d187501767a890ce80ab089405f801d036d01267fe8c3a804b00948754039844a0a7c75e40379bc62c3a00bc00d18ed00460138fc9071500361678173001a00e402e8e80801b015400682cf02e6004401183ad002e014461d803700ba088472b8bbf097e1d7a01bc00d059e05cc008846b00aa005c0288c3b004601241d6855b00ba3a047b083e31cae1aac35781c1097e1c9c353903700d20af406d8152802f00dc0088017059e05cc01183ad119e01747ed4037811e004400b82cf02e6008c02483ad00ba3d847ed803703aa161461d8d931df22eda02ec05d0021015616781730022008c02f8011016202ec02a857b192102ee0b9804900220b3c1d68f5708d6005c011837d0ab601542c2820b1d023d841f18e57076a1aac0e080ef0e4e077481b86dd0dc61df43b78519099614a424b40b182e60b3c1d68011017603740118d72811f0b3c0b9801108d6312202fc03920ad00460088c8e80a304b4743401180be01440088c8e80ab05cc16780671d95004600b800d0a1e3b9c02a80110aee3f946804055802e306a008c2cf02e6008c02483ad001a01041be90fd1d960fa47ed81d50e721cec0ff81b30d4e06440084051859e05cc0118017075a00340288055011e08347408fdb0d5615dc2c58727217a1454647850f1e7a3b9c11780d31b25023e6928ee71a3d0156167806702e60b3c6e38c3b002e003476583730aee162c25a80551b1e368409982cc80ab0894127405198363b9c6134017859e05cc01183ad001a0df4800808f016200e402a8e81002e40e409283e907ce45c42898051098611b4064853901ad03260648405192903266168bef17ea))) (q (q (ReplayFast.packedGroup 6 0x384c2a840a98afe0f9439c875919b6067c13f40819bc6086c009806300d215fc31c8651048a2cec01383af07ca1ce438e838b09f6154c7098251145d01be03482450afe18e432882250155016602c801280cb01940408245002601a4328806f015203443de40a98c7212f42bf80a914fd02060408065048a01a431c84bd0afe02a40378cdb00d2004c328824501ae193489f8157023a2aa206bc57f097a18e452280e501ae0c84085844d088210dc45f8a51147203d452040e5954e102c376873d07ae0dac808406f80d215fc31c8651048a086c0374081848a004c0348639097a15fc03280a90ca2020461f40d18c9a44fc0ab811c815706a4459408194ea086c55581a9010102a6328802307d646a439c873f0d5a1da404381ff00de336c18382ff0cf501be4598e1f227e0a32032c0690afe12f431c8651048a0894032822500de01a42bf86390026194412280ab00b2034409580a881a30dec06880d706422f9c1d3901108c21cda068c0d114e5035e19083a721ba3402068c4bd01a62a9a055c225005615fc1d78f2d232d01be11280690afe12f431c80130ca2091403780ab14ea339a055c059154101be01191a9022602a2034c06f0156004c1228069097a034425e858b01ae378c5b140d9874e0c82068c58b1a2e0d246f18b3f041a0fac39c873f0d5a1bd47408fd904ea2ae40808c0080d301a431681331ca101a61228013015612f42c580d10126035c5ad806914ca024c190810b074e0f9439c871d1e820a8c57d4069804e0ebc08f903509f610240348afa81af00ac8d583ea81a300341eb8d328157034403740598a22092410f83610522051402c85550aae067431180aa81a3004c12280d101ae319468684bd048a3dec5b1801314ea091456f83af213e396439c81ff0e3a3cb41aa40d7848a354c06b8d0519b603646f18b2a81b3183c12540d781ae37545b140d794ea12f406b8ad3155e475436740d7a13e1ce435691cf0f85034612280d1063a3432068c013048a02fc68684bd048a29d429a83d715be36440d08d6e817f09146a940b78e7e1bd445540a9860622ca037c2451b0501960d4869480a715fc8d240138ca2004a00bc0d1002e33ea009cde3002600cc1228eed07bd009650f81ac802f16046c14013802e004c64982451c2601bc0df8df5055a0aa416984df02c9004e009801700ca02a40ff82250a9e101412282531c26014c01282dd01ce06040c98c551002034406b4025837e175c7148df51bf618c4012810d0c02066466d40a9849e0194009824504a6005c7098053015202dc03481f303f502de1228e1301520c2c16e80e70302060c05b81530a1a141c311829f017e033c1fd85be816f0344420884f03ee21a2054c1bf1c5237d46fd82130552040c66d8e9102a901960098245002e384c03281ff044a02a406a818d0a82039c1d880fa8153384c029814305ba386c18580b7036d01961278013048a005c709806509f602a402981bf1c360c2c05b8c7680a7094c68780531b0902a62eb81b080cb094c709829700ca0b7470d830b015202de0b380e701a206040be818305de22bc42e8801102e1f9406c80b680cb094c03280a980a6343a032c2531c2606fc0688e291bea213c4158213021a0b6c3f2821d232e01945544081840e277200fc01f004600ac55591cb08722ae200fc4c3027e142c8d440138436045c773801f002e004c16e8117048a384c0fe406f85ba07f2009c017022e086c2aa8245043603943168e130026141c0b0806f1a3a020414481a505d212241928a1f02b1020612280e51c262e2404084df143d01be0b085070026091410d80e521d201bc054828903d602020b0c62d05bd02a6122821b21d201bc283801301ca18b47ac8b89010318ac31682451c26137c192818b010205640548e1882b307740d981b8829f07540b141179fca045c10d801f802e053c00f834d02fd007e10d801302fe0d5c1b3801e829f086c874817e822f086c12280171c26181c08b830b06c20b740a981590302053c0068e5d00de078c126415985ba039a0a9c0e70302064440188010cb6201a0a7c8411166200443482f3032e18e462b4117848a005c709821b01ca06fa081c105029d03967148dfd1be901be2bf8b631aa61b2456f405380a601bc1a740739ab601cc69e406f8b06014e5b48d9d178a36546ab810315c500961338025061a0972012c87304c6213a00bc0170532056400b8245004a387c072815300a6045c15b806e82a7098401280e5056a09148ca8e1f002e07840f4806f039615441228e1f09f6374c10c84df022e124420084310226058208bc48b0302124a037c4df02a50096072802500de014e0298d0e80df00940f482450396155c0ff8b651b462f04570833d1d01014e6b8800d16aa2ed41638d3e804b070c12283df048a071c130855703a615446fd85350a1a05b42f940179bc609140298e1f004a098403780170a82039c07d401784c20094029801700de08841228e1f001a03ec11181910bc101be0e7818d0a1a154c0ff806e80e72d4c1638bb2802f09140298e1f004a086c2a9850d039e005a00fc1ed003e3c0200bc0fb0436154c287807303da3c0c1d3801680e708bc1e081c480a7378c012826100a601cc08b81598a1e154207dc0fb1ae1045e0ff823f038603ee0068d8480e707fc03940d18b16) (ReplayFast.packedGroup 6 0x37463b8117000a32240238133097e13742c4889e82673b445c640dd991200140238c770b12045c76880dc822f045c093c0471705045e587802b1e5502a61ff854880a300046e54005800a323a010d069024d001600480051a8632240108589015100160108c89008e045c0028bb700a2423a002c117008e0084002813315a203145db4133801a41a46af4117804232242c4845d06f636bc8714021801234ec6448021008e045a010c0091a7635dc0108047000a322483481331761024e1bd809282671174662814d0265024e0499084804335dc0108d5882673c144874021808e32241c68bb0800b31dc0028009004203da08ec00d166503de0068c58804331dc6448005008e03dc1bd800d168612dc01040f78056003407b82d0821b024c3d44005823a2d5c08e8005008e043464484b701f90476002810d191200ac16884b7008e038c5db4005821a16246448009000a2cdc871873707ae04745734005821a3224004800507ae038c5cf40c5875e0a82054c45d21c602a439c40058b1212dc22e90e305a21ce40028fc08137031404d410d801234ec023810d16a1049e0068d6c8233008c08c40098012323a010c00d0b1214ac8478459175100260108c771912002478984fb1bd6477461d400998ee322401080090b12049c83687391c96227c21e8398824f003407bc4b71abd037602f815f102d031615c84a51f7d0026010803b18ee32241eb8faf0b121f741d88ddb0a5613ec22c8589040a370c3c386e7176e03141198008804331dc07b8021011b00345a34021804200d47d7808d01ee2d5a046c0f701ba008463b85891912119c78c808d026503de63b800d042203740108589191203dc61d84bf235e45e4168873900521ab404483bb07063b8c0f38c0681ef084463b80210b12370442081a3072903d600680f681bb322463b802101ea037458d8ee3001a2d0c0e68ae881eb037407a40fda11e2bba07ac0f507ae0e0c07e908f0a7503f6836858907ae117439c8fd11f822bc427587de81eb162425b820507ae0e0c29d8ee3006a04240ea83d516b6149c07e8239001609c47eb86f309361cb206ec21102ce162406e906d05a21ce400280290d5a049c04440dd9e862c6c771800d096e01060718ba8804331dc644804100422d9400685890fba037461d84bf235e227c39c84dd03b22d0a06ec58901ba296c25f91af113e1cdc26e8a6101ea0f5453240dd8b12037426e889f097e2c7206ec08d20da1cdc6dc8b1d22da0f5c577408d897e10ca010cc7700820034644808d004230ec56280dd00460b42010cc8918ee01040468589042204fc54f84bf22f20b4456a80211f5d04fe01182d1097e3352046c211001a16240468c3b097e45e4168889f0046137455d408d87620844760808d027e41b439c86ad036a022209fc4b702dd02361d88ec100460b4425b8051897e331a020c05116ca31dc0288c89001a01045628023058a0b441d384b71d823592020c0410b123ebc09f89c115aa41b4872873914f61ab4046911b1a5104fe0208faf0046061416840a98fba3f02028cc8918ee04fc0a08ec101520e9c0288589001a0fa439c86ad168e0844740816b01110506275800d1abe162425b845d21c61f7c6d7413f80823ebc2c484eb113e12dc6404133913e11148b2411f8406444a08bc1171595047622e852b0632002c38141179aee41045d8410d81c62ec2081c04f169a0c6457540e781ce2d32080c45d0e0903ee027830e81eb15f429387dd1f71039e0718bae803b038c5b84015803a0052072c0b9211d035e0718bba817347dc66640b783aa0422055c2110afa149c11c827d0622372c15c87a91f7e0aec2b781c121b6012c1968f32815318a405c40938d8205da040c39507664592037c02700dd01fe01583f280df0ebc8cb4069823641546e7808e80cb109428a83a480b31cfc39b87990eaa0a52029c24519a5007e08d900b027d004e0298d7f003e014c009824500b20194034806f1a46162c1a4807f1da22c3203fcc8d1512348c1d780b7213901be6f18b3880d3014c6238053003e01647bd8b5c80cb024c00683d71689016602980130ca2091402c8d2300ca162c1a4820d001a01bc01590890d661bd413a827303aa08b404082a503a20e9c56b811d10e63bec03f40659a46317c646806500d22a22032c57f00c902061eb8d6880df00341eb8d2c80cb081c0e8401f80a631d4122801300a6019400f8de31619007e6918083032e007c106800d01121ab439c8d9902820f5c6ae401f8106065c691801f191a15fc015837b040e14c404581d10d561c0c0378cff14ea2b3a037d1cb00d329d4623401f8106065c6918ce51a8229d4307801e80cb014c0498b5d00b3014c122805918be00ac2c58203219e1acc35686f50f321ce46cc8531046a11cc2a4405980a60164623405398ee01a43288245097a15fc032806f00a644fc26f80a880df01bc03280690afe004c328824500a6384c06883d7010212f4006854907262aea054c23513d9020601383af1e0e465a037c06500d215fc0098651048a014c79d8e1f1c2606a42a883d7001a08940d581df1a21014e029806880cb01bc03280690afe18e40098651048a378c0408a5d01a222ca040cde31bfd01be037806500d215fc32882451bc602045908027075e0f9439c871d071613ec0548b250f7a)) (q (ReplayFast.packedGroup 6 0x5e00b8cfb001a07a4679401780623b4400b80ab07ae018405583d7002e021c06c800d07ba11d469940ab810e02ac006801700623b440f48b328157021c0188013004a005c0198577048a16943128b7b0406003404a80571da2042c7fd82b10156319204ac0951739021e69d80178062005c7688b0e80e71ae42008386802f00ac00b8087001a0f5c0188ed1002615dc01280d9030e01ca043c031002e011c009802509ca18940c38d1d041a03648e640178162091400b802b006600c476880130aee00940c380b7040600ac04386b30dea04240ea8271017708d45df40b7801a037c5d68201054902c612280330062004c2bb8025030e02c4101802b010e1acc37a8109042a3242058c0310026005c006802b1da215dc8f4807384023f6a00bcb7f006201cc0198013004a005c0c38d1c802f004c2bb820d016e005a039c24500623b446fb807280c3047459a404b848a35ba018c0db00620f5c63b80f700620f5c63b8061161e00c41eb8031048a31dc009802500960f6c00680ba80970f6c00680b1024900c6018804b166e2e7c12280511a8d012e0188b0518ee00c400680130aee012c122803100a2354a055d0f9226a0afa04ac0511a65012e5ce804b16de40e435683d30e72438c5d0404b801a3bbc5ce40318062012c5ab4059897a0162038cd6121721aac6dc86b30f321bd40558d60809700c41228bb71bee3642018c03118ee07a40464041842204340434031802615dc63b8031048a0104025813280830104019810903aa080c00b404b96ea0f4c87284b7177501060068df71add00c6018801301620092018cc771dde004c00682450aee0234100802b1fb600c406f805114e1009612285a6803b13ec13d4017a11203bc3594013802600747a280168027005c00e804b07a6004a010c74319b5005e00b81431886005e00b8b1b0049005e01082450096005c02040218042009458d8bb08043025c122804b04a60082012c01d048a012c00983db004a162c020c00d04a6213c11982351759009600e804b00260f6c122825316fe008663d82390b02213a00ec021003a342a010c0211e860084771804b004a162c00e80210082012c012801d0042162c0068b491ac2130c8728f1f1815010604a80d6804b31e400ec02109520084771801d004200d402580251dda00342c28b2319de130c8728f1f17c5009667d801d803a012c010803516363bb4012860b001a0102012c02121ae007402585870ca222c471480351dda161c01288b08083010407a4025840a00341de8b1b0216161c01284b500e20fac7e88ba8803b012c01080350ca2042c58d83bd1dda3c7c86b80d11c520814064802509b20072068c0211636012c2c3924301910076102801d15d62d040818b4e803b034400e40258ca2116c20e862f0bfe0c94189802481a3161c0a98ef708021acc870878f09f63c3a010c0211a160544025802101a23b44328854b09ee012c2c2854b247e336a06bc65109ee34940068e931161008606b81510042034206bc0d11da2012c2a5815120d200342c5865109ee0504458860d1a3103460688d0b01a230fc0688b2702a200ac025800d0b0a33cc1e98d07097a082c20a40d181a20544025858b0066035c59e800d1a620f4c1db81091a960c840ea84bd174a0fac39f80ef8dea047a06bc0d116c203440a8804b01de0f4c2c5820301ad03be2c586d71d05035e0158415097a365a068c0d101ae2cea068c151001a035c025858b01c603441db832116f503463288b9d07b60f7469680d1234a34ca02cc05907d5035e06b8cc102a2012c07783d316ba12f407e40ef81ae33040a888b9001a0a8457440d782a23304025802b05ae03bc1e980d681df003407741538242182c77b83350d620f1c0de415199f636040a8854b02a2012c2c38ed10ca2347427b923e82a305445d8804718b505466c080e3161105062c48f931161037e06f8baa81df038c5be404b81de012a055c0ab1ac5043635981410d55039e1be810c819335e40738cf6809700246f1804a80c300346344051847214c410181db0ee21ae4028404b801208c402580c916ca343c1eb82451aaa368c6fb8bc080972c3c00480c909d6012c0a886251e9213ec7f384010aae07fc0308c3e82a3339c63b8eef02a6341a025c009019231dc275824500960d9431386930c6e3cec0ab83d704a6044c0a88d5305b6160c4274151a0661acc3cc8c910b06135a025c00909d6012c3128f4909f63f9c200855703fe0184630404b819231dc27583d7019209140258d531a92160c6a184b7113d012e1db80570216091477781610b06012c691820d0fb22eec87c81d5006601f2025c02b0736160c3ec808523521acc35584b70dea1e646dc8d1f176e372c7df820d04720134025815109420aec2b985710e0213cc3c1851a82c336646c890c5185105660068c6a824b357c0158d671ade160c25b81252351055e112831a816304ac0584155808e339a0a9cd0108ba12dc82c8bea82870034679400998920016004800518c1050637a87991b7202aa08bc2111fb1037607480c5897e03b2002c005191d02a625f80a8800b31dc02380051912045c06e80c502822f04023858909ba127c5c64141808e2e1c09884e50b1204fc01383af0f2e40d209fc04714d904ce0068baa818b31dc06e80c51515037602380dd1782) (ReplayFast.packedGroup 6 0x7c04b805901320e9c032806b04360014828801702ce1b3403f90330d561ac46dc86ed00d2015c1e98f8f01d201b42ce8195029a02e46c4808f184501a6006816700d6471c2408c091ae216740344065803e0164035821b000a41440f68017001a036c03291ff1f56157403f8d7080cb007c04b805901320e9c035821b01b6001400b800d00ca015c1e98f8f01d201b403f857f1b9a045439f8c230f320342036cc2b018a366a032cc0901ea35c200fc05900d6086c00281ed002e00340138065011a01b46e68d2f1a8635541e98fab0b3a35245ff8029003d01b602c824100d90196035821b004e036c53e8017001a01ac10d80db00ea016400281ed004e0fac39c873f0e6e1ab43cc87551ce601947d58c5880cb005c0068075004e00145fb8c0300ae0f4c1db806517f90236013807b82363172036c7390e6e1ab46dc87ab01090166036837b000a01ac828801700b202345ab83d316ba082404d405980d6086c002905101b602345b283d3076e01645ae4017802e30ea02cc24100b1005e035802707c2001400b821b03da031c0068033245e3bb41d38f2906120fa402187cd0e6e01ec1434037806e01aa039c06b000a07b410d80331e523a7c28684fb003606bc91783a70086137c11d829d1c1605c41438ea50a9a08b40a3848b00e60282063c59d1fe501b6002806d00d5027e1f08245098a12fc6c6409b96ba2d5c04f91ae80cb053431c806480eb009c25f84c91a6a0f4c6a7406594de0192036d05101350166002857f00b101ae647806d00ea01ac00283e11982035c063805707a60edc7c7810716ea39cc3568739177612fc86a83d5177d031e006806b000a0f8466080d7175501d6002806d00d601d41f08cc101ae2e3203ac027000a0f8400c801680d7031c013806d01b2162403a83d301ba01ac0028211004e0eec88f808903ce2f2a06ec589004e39cc035c6ad0e7201aa063c0c701b3009c00283e101b229d40aa40d9804e2e8c06bc06d01c601b400283e101ae015c06c801319420f4c1db80f31a0e3e3c06e8bea81b3035c1ea800503da035c7d5806d000a035c06c8019021e0e9c06f80571f1e03a40618c2907a603146cc40df81860f5466940d9800a07b406b806d01be03647d5800500ae009c1db8f8f01d22ffc0b38027074603b46a440e1800a015c01383d3076e3eac6a68f8f01ba300206fc0d7004e32c419b800481b30f4c06bc143000a01b40f680d700ea043c00c80d918760e9c00680051ace053425f8f6d008637bc7c78c0901d2381206cc20b00d9035e036800d00ea3b241ec8d6e8103010c6df40658ada0194256406d800a0f8405d8cc1170601b406c80bb161e035c04084bf01e101b600283e101ae01b2040c0d707c200140098cc101be341c5dd80e51776020468340df87c200140098ccc81af00140f1815881034414691820f0101031e002802707c2096c0098cb08177009c630409b804e2cea040c58904663aa43788db90dce3d1a03ac02701ed01b60098c3a804f0f84122815901020012007cdb9013500160ac83d507c2009c00780050a6a16241eb825b0b4a094c06b406ba35e352201dc0c721b100160068005157e00340028d6d1bc60f84122800d000a35bc01d80d5074e009c007800d000a11d45a3403b800a009c007800d07c22ccc1228d330b06096c117832f00e9001601d8de307ae00147d18027001e0f841228a6b14be014455c403b95ba0016035806d00763ebc05d83d7004e003c5de83d3000a216c6dc87371b1e438c6cb406d804e003c1eb80bb177a216c03686b881af01bc42740bb9f4601aa037c233017501b65b086ad1ecd01ae03580271aa101ae6f183e1004e003c12d83d7048a094c16d87db00d60f4c59d858303b601447b587390f2a2e841f5849909ad01ae12d82db174e2cfc022809d004615aa023cf7f01c1009e54580d7008e0ebc0378027054200346b683d51b3d011e03783e101ae096c093400584b60f842bb858b0009009e54580df07c2035c12d806f004e011c077806d075e160c84e873f0dea385c882806b187503be1f0825b008e385c5de4027875e009c2c1903508020f8412d80471c2e03bc84d806d875e009c2c190351c2e01b47588bb680db0ebc0138583206a100484e873b0d4e1ce47258e1717023b540368b7881df096c26640df80de037c0778a631bee01bc1f0825b027d03be70b83e104b6011c0778aee81eb045403f406f951602ac06b8027075e14d41bd8583213a01bc81a87390e7e1e642e8853101ea0fd439640f5846a14b439685710ade17ec2778f3881df0ebc23a409f813e1cda06fca8b01af035c62440db8b3a18942ab40d987a6056206bcdd5001e2c3c1d780b70131034629886e4801f31840078c8108ca0562004c5a50011003e0078c48813f36e404f400f801e2a2a04fc14d013e021a064cdb90482449c8da409f9c66027a007cc61015602dc6ea80c902b215ec1cd80d10af6149c011820b20ae39ec22b86b30d561ab430886090f1e1e6434d873907d6438c1b7800f07020dfc0fc919f0e621cbc11e87d10f0644c428d856c819303240ac40d195de3cd46dc873721c60f4c5ae40c98762035464740b787ae0562055c0ab192102c610b8f5c81570f84122408788ba3f2a038c57d090d01860388ba88027004c12285a50462005a018c10d022d)))) (q (q (q (ReplayFast.packedGroup 6 0x35a408480f70215026604c80d90052013c193811500360f34081409981b200c408a8d051e7e358a018c0d90102006c0578099018203540778fe3006234c2077c0810132030407e80d5022a006c014808301b634b484286b90d5a0cbc04540db89b6105c1dc839101b6122a06ac23901fd0306060808118c903067f1801a8133006c1e68099009e020400d80af1fc6046a04cc08100363f8c66f408180360f3473986ab1b72020406080d9013233d407c8cf0813303040408e730d5636e406a40819ce61aac6dc8081009e0c3c00d80d9079a3edc6cc40818102036400d809709b602641d380fd20de03ba07ec3cd003503be6b88d6701c235ba06ac0d901a902060778e730d5636e47db80fd01de030473986ab1b72006c0888f53074e0f346788f3504822af4040809c82230f346ae40fd81de39cc3558db901f309047e940ef9ce61ac437686ab1b720364077814d0db603f2077c0d900360f346cc40d59c9236f2060c2331bee39cc3558db91b7a03646b7401b81b2012c00d8063004d006e00d8e730d5636e41208fd307a600ba00dce730d5636e47db801a817f02fc77f80ba81633dcc3d94087897611740a680870ad23f4a031c06301b2012c12080c10f661ae4356802902c5018e060815300c603e40b090390d5636e43d9823300c501be06c8d9880c70f3406c80631b3201bc0ae8159243a018c0a980d9005236446d181111b3d018e0ad80c11e6a054c03780c10d721ab406a8d0100c605646c78019016103560a9806f01aa05640618d8e81ab0354077416380ce02120b0c0d91b2105760a980d90182340481c86ab1b7239243d9415b8182055e7fa903882ab03646a94095812a337a0a9c15300ce030406c806f02aa055c7fa903282af01bc06c8155018631240ac8ec11aa1055662681591d82325400c8c6482a703e40a0c0d9192103e60608203008a069c6e5406f80de03041d3814101f208e406c8097013239220a0c3b918c101be1dc80d9074e01bc1658d5280df0ee406c8d5301b20e9c0608d0d012e01bc07cc0290f66095435c86ad0e3a03e481940c1818202b454540c78b3e1442060c0330182019404b815502a600640ab8099018e05041e58ac082af025c0a9809902a60e9c0ab81598b3e45220abc1550065054e0aa8aa91bee054a0aac12b012e07b40bd8f0282a7054406c80ad0095054606c8ade82970834864411d829a04748b640c18182004a088c45d0242182c0884145879a01a20a1c6c1023d01ee0a6807b20d505061d58adc827f32c46a18fff156d04ce6778c9d15460464678412b815a004a093cc8b02ba017c7c440b19eaa2aca053c12b06c2029c058818902b60512008c4fb03aa0042092c1370169047e1bd8efc823b12ec0dd411b97c20c3c6724117815a3342087c013014904361128f5c82172b0c08c8d62821335a43b08d6282073cfc68440fd9f86358a07bc401045503d62c381f0809b15f42938239068e083c0388ea922421bcc378814d0296392c6dc87630a8e19c46e28dcb1f660ae427e804d0c7a3a1428d40f181862fb2007c763001d005e6ee801681df030c68140ed989e24fc63140d1822a0342075c0e11a6903a63a180ca81cb08e4293857d0572151c15d827306a21c5419140e18ca2156c1a0403180622fda06fc0511939010654d8041151d037604c806481b715341f840d9879e091206bc25310190016002819081a3001417d40cb800a3472063c005159903160028c148177001467040b9800a33f205bc00519ed02ae0028d788153001466140a5800a2b22051c0051a6d027e0028d3881370014655408f800a2fe2046c005182101fe0028c1680fb00146074075800a2f6a039c00517c901b60028d3c80d700146bd4069800a31da032c00518b501660028bcc80a7001463c404b800a31ea023c00518e500de0028cfa80670014565402f800a35fa013c005198900960028d5a803f0014602401b800a356200bc005158d00365a88005815602dc00d80bb0056007c00683e1000a096c0098583002e2e345d580f307a62dd41fc8bba803f001425580171705006e1f0800501762c3c7d383e1000a006c12d80130b06007c05d8017171a2edc888800d0e6e2eac1e9905f1775006e035800500364144624401b800a138c00d401f816e005c035802504b6006c0068f7d026e007c5be402580d6005c002801b20a22e4a00dcaef002f001400d80f3000a0f8400d8057006e0edc7c780e907a6009400b82451b320314614402587c20014012825b0026005c0294025806e005c1f08245000a009400d805707a60edc7c780e9020e009c017809f019640cc35886d91f223662017c01707c20914686806b004a006c002805707c200dc1db8f8f020e03a41e98017048a086c06d84b11b3203b46144027806e005c1f08245004e001467581ed01c1009600b8005005e015c1db8dbf07c209140128004805f00dc0068017000a00cc1f0806b048a009c6998cf514e230ec01581ed043601cc0638f291ac635d474f84c301d500960098ca2803f001402b83b700d6089c01983e1048a00bc12f850d0a0e028c29080a50856011c2df819d0c4201f42ab8435201a009200dc00d07c2012c00bc017001a006c054920118d5006e624805900d6086c00281ed012e0f8400f8099074e01947d58def003643c43a1837680cb) (ReplayFast.packedGroup 6 0x446fb820301b20b1c0148013079a35a2008c01101b2313466d874300050076008800301b2032c00e87430171007601580d91bee01740124011820e04ac00880030106089414f8091003a100401c803d019e13ec78681132141007600e83a720f2462410183ee803b3e3c786902b20ea044c00e40118042082c62580111bee000a010c01106ba000a009d0890d5636e406c828b1fa608cc67a40118022000c01580d91ade0174686401181e6000c06c8007002237dc06c8040802303c45f74003800e000c0098021007e00441e68be88043339c008c0510021007e7e383bf09b6106c8fe83f11de2122a009c0650006001c0098f1f0119004e77180130022001c1e98f1f00ea01cc068801f0f521ae43568089042208c4062401181b2001c008806300d9004606c800700c2036400183cd1a99000e00380030026004404d8f1f00e90046008800301b2001c010807f011e421477186b900fa1ab43b0911f0802084479e80c48043000c78f80648023000c00380731e3e02ea001c007015a00440568003005e02b401f80510069000e24a8203000a000c06c80070042306c3b0911f08021aac11580811801008600180071dc62ffa001c0d9007e319411c90850d721ab43748531040607e475b800303de022a008c01117ae00fc64d40118022001c5f0822b1dc610043b08be6802300fc61f40058022030c647800504ee008403b402f800e2f72010c00515160044017802100a601243a18d2280a7025c17a4049810630ec02f906b0226476405a8afe804300bc0298021002100be0298005151600440038049178e311c017816900aa3112017c007178e30ec08c802f188901260028a8b00460044003859f00f22f3c8de80b318fe3fd40244079843e00142cf8a8b004601e40ac80c723360e9c116814e80f32a2c61d8119000a167c8de8c8080ef014c0028a8b004600440038c5f187e2f2c2cf8077016646f403d8c3a80ef1d1c627405380a20042017c4db083647ba002c00700b200bc54580110106014c03b841f080a01e408c912b187643340024079818602aa03bc04700aa0192029c0110836030c029840500ee03a40324077827218b4249406788ba413a02ac53102863cd200cc62d0199004606c80111b22036402580d91b32054406c804109b6106c00c906b0226123200cc14700be04b4751401181b2010406c804b00ce054406c8023008a01bc193801118ca30ec64a801901c63132008c3cb01b235bc0a8804500de008c193846700ce036463283ab187642ac0828113239e0154008810c80cf0364020803f0095018e0258061807e2f52020c0071851006e7fe80810d55001e00d83cb000d00a606c8cbc800f036403180070052334a01ac0d9196500a6014800700c6025c65c80351962066c03340358036018c00380351fc6331a01ac1570053018c003803501b22a7401480c3153500a6003803500c62a5400d80410b3e018c01480af00c22a5c8de82b300ee1ae435681f5011501de03180d91f6e2a72030c06301b22a7403b90388083018c06c8a9d003600a40208a8f013a1ea454986b901b61ab481c8a96806b001c03180d919a6006c01a9185000e018c0308067994232e404e8cb080c3006c8c2800700c6018425a84d509b632c466680d3198d0186031801b000e0efc1f8859f00c100d601a800700c6036403c80870132021c058806700ee40ca058c063005202bc0418c9b0f52080c35c86ad0562022a04ec2030709026665182c71965021e77180d900c6331c09090390d5636e47db8f3f194501e600d803509f6001c03c827700360f34771803101b2018c043812120721ac4376809919b2333c7468cd6813340e4359878f009e018c0148127012b150c66a408780c6332c0618cc880f30364003806319a6006c01a837d000e018c03c859f079a2b6c0438cad195e40e48da86aa810f006c2cf8adb09f6001c0318f79198d01e603180618186334201ac4fb000e006c03180d9197a00d46548f79196a018456d859f018632ea030c063000e036406f8cbc806b018c003801b006a0f3465b403580c6001c7718cb520721aac06c80c9197900c61df906e800f006c0188fe300360f340a0803100360454014806100f23ff435586af1b721b1404091910772010c0038045006a2af2040c7551b72021a03cc0611aba053400d8031077204540148e73061e41ac3578043000e2aec3628035845600d405e807880c300a40308ffd0d5636e47db814080c3050407d80610186362a030c03104ee006a018c08102aa00a4030804f0062020404a809901fa03041878d408133006c56d859f013102560308081012a018c03b813e812b01840188081012a02660618d50812b006c2cf91bd022a00a47db86b90d5a022c1038d1280c303640188081003634cc0308d2b09b6025455882410161025606c8d33077e0f3483780eb1a5901860408031003600a47fe86ab1b72036469982411e6a02740a48ab08063020404b80d900c2025403080990062020408a80d51e7e338a06ac0290181018600d83cd00c2026401880290182013c06a830f19fd030603b8ffc80c302640188063005203f40308ffd01821aac0998db91dfe421455e40618062036400d8029012e33bc13b80608183006c1158401013203f43b0805119e1026606c80310102006c04c8d33079a)) (q (ReplayFast.packedGroup 5 0x29bc772400d805a0eac24e400b800e375403483cd1912002c0088141029a08e424a80d902ce025c006401180d2001c00890fb03fe025c06c82530016053425d81410a62090442684e71a1e019c3b2876b0dd21b043d140119552025c06c8253001612ec22e814100d2047431c82410026343a005c00b1516001c61d8019003600846ea800700d20f2c094814501b233cc5f58d0d1a0e0df42938fb90eae00448878cda8023117430981230022120c6738401208d0086685801d9baa001a00dcde3000d0066003805b003201140a280d90632366200cc007025e3bfc293857d0d721afc3608e4b0dea1e6476a8de103fe08a400c854701ca075c308845d023e039c01d400b8016006c08b80688037001c11390fa801701a405683bf000e0f2c00584fb1bb6006c1bd837d1951006e0038069015a0f3400d8ccd0a4e0efc87d81ff015a3ee43c3801d216615dc88785470c26329200ed0fb03fe149c7dc87870c06335200dc069015a0364669400b80d202b41df83cd0796036400d8031216615dc005801d199e0404651401d800e43ec0ff85270a8a32e42288ccc8017001c0348e8f022643ec0ff837b078a0df400583c31952151465b8029193a08ac3c3878d047210046dc87630dda02842b884a108fd006e0038e8f022643ec0ff8cd300360df465b8285197d006e2938ccd1f721e1c04a40199f6a3bfa009c4e71099004622e837b0a4e0f247b7400d82be035a003c001161d0016000800c8007011411c87888003000c00083cd0009000e000803300060044202801b0026000c00380110002001405d80bf01461ae426786ad09a6006404d814b0195006e00980230006050400080050036106c7d08113010a1aac6dc8eff006d006e0098007028237dc05b4013800200141e980970022000c00080050026106c0ba8fa90c42006c49280dc8027011c003c00700b2000400980328037107c09a40138282006c00980268037006c0008005020a13640a08241027a081c05380ca803700dc028814080273fd47ff4011991e030c0a04001800201a2001c00700b1000606c8003000e02b4018800109b6007c1e68c2917ba30ac0708c22800305040008003000e42fc60d400180220f340038001184600040098d49077e38c402190550d5636e48c84013815a3332000c021000600c405680070026009400d8001003900965ee80f3197100860018031015a001c0278013003a42fc5ee401d829a3e3489180668027355466a802b003500460568007007e2f7401f83cd045610040038c230ec2306a001c01100ae0edc718800280230044001c00301b2001c6148df717d5004600e812b0006) (ReplayFast.packedGroup 4 0x45b435f86f500223194882823901d90046015800700260364648804d220a3152007cc49001b01a4015800d09c2001c2d083f1001e30ec09884d108924092007c00700d200ac7cb8c6100d200ac00684e1006216841f883a7001e00b424e8a8a801b001c6ea800d005e30ea006c013004200cc015806901b2025c0068239210a024c35f87990572136c1298024801b001c03480111d1e00cc0078a7f001a0f2c6204011804200bc0158069000e04ec1ba84db0021008601780d90042328c02f802f0026036466c802b000e4414653834901e90086017802b000e44141ba834b029a00bc0114011892a004c06c834b0022343c66d86390c1a13045118e13144100460a680130042004418f4033805e00ac034800709b63e5c0aa8d5501c232c2010c403004100be00391fb0057002c640402980260d1c014402780022c74009857d0472000484286bf0dea3aa4598402589322132007c00115f2003c6ea8bea801f003c01291fb17b9003e012800f068e44145f8400f804a009c06c8c291baa2fac882800f0026083c5e44029841e003e009857d1e62003c378402780022be2012c00b1835008e24a809702be203a010c013047228aa00dc00b00022d5a008d0850472004200cc00b008d004e02d80068023160435e87670d7e1e6431c84c1029a))) (q (q (ReplayFast.packedGroup 3 0x16003800d00d204946ea800480030004007800d1baa004409b8e8f14fd00460008dd5001e00160058d008003002c0008b57000a000452c801f0019003e000800f0022296406c80011626006c0068107077e3f540568495079600541bc802680230014007c00d0016003c00b8011003200848ff800c8043036406580290095004612d812b1875003e06c800b001e3644092800c801f0034092800d0252002c663800b0052443c629400d80d2125404b800d001e02b40af805f01b2324406c809704a6312411c880c801f001c01591fb000e00ac06c8c3b001e004454680291d290046003806900563e5c00980d90a6a) (ReplayFast.packedGroup 2 0x4c08780a501523b8c04f9105009a348a004c003001208e40098001220a348c2be8eff0d7e1bd475491fb00090026000806e8007007400180011a0d00160008ccc80070f3400e8036800300ac0068007024a001c00680d9001600046ee806a8003000400280130a4e15f4001863904b6125406c85350011)) (q (ReplayFast.packedGroup 1 0x364646800100064414691400380163e5c004800304b600040098005156a04ac1e58caf00e234b2002d1fb000a000c02680128017000c004825b0002) (ReplayFast.packedGroup 0 0x3483d1170600ac00381450002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27202 : (runProg 6 (evenMask 217) (s27202,get4 s27202 0) p27202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h72 h77 h82 h85 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4764 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1097 21),Z5659,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2117,Z7255,Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z4865 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1240,(R (R Z6768 u13 13) u77 77),Z1240,Z1240⟩,⟨(R Z2353 u38 38),(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3295⟩,⟨⟨Z602,Z5109,Z602,Z602⟩,⟨Z1515,(R (R Z6920 u13 13) u77 77),Z1515,Z1515⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z7674 u52 52) u116 116),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3575⟩,⟨⟨Z819,Z5361,Z819,Z819⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7062 u13 13) u77 77),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2868,(R (R Z7812 u52 52) u116 116),Z2868,Z2868⟩,Z3787⟩⟩,⟨⟨⟨Z35,(R (R Z4785 u8 8) u72 72),Z35,Z35⟩,⟨Z1137,Z5736,Z1137,Z1137⟩,⟨Z2161,Z7282,Z2161,Z2161⟩,Z3192⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4886 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u82 Z1351 82),Z6819,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2392,(R (R Z7430 u52 52) u116 116),Z2392,Z2392⟩,Z3341⟩,⟨⟨Z689,Z5153,Z689,Z689⟩,⟨(R u27 Z1554 27),Z6972,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7720,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3637⟩,⟨⟨(R u82 Z918 82),Z5417,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1791 u39 39),Z7132,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2905,(R (R Z7850 u52 52) u116 116),Z2905,Z2905⟩,Z3835⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4809 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1164 21),Z5834,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2260 108),(R (R Z7334 u13 13) u77 77),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3246⟩,⟨⟨Z485,Z5058,Z485,Z485⟩,⟨(R u27 Z1404 27),Z6853,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z7462,Z2445,Z2445⟩,Z3390⟩,⟨⟨(R Z721 u77 77),Z5175,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1598 91),Z7001,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,Z7754,Z2771,Z2771⟩,Z3696⟩,⟨⟨(R u27 Z945 27),Z5461,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1867 u116 116),(R (R Z7169 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2946,Z3874⟩⟩,⟨⟨⟨Z139,(R (R Z4838 u8 8) u72 72),Z139,Z139⟩,⟨Z1205,Z6725,Z1205,Z1205⟩,⟨(R u37 Z2284 37),(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3272⟩,⟨⟨(R u91 Z554 91),Z5086,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z6880 u52 52) u116 116),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2475,Z7644,Z2475,Z2475⟩,Z3512⟩,⟨⟨(R Z773 u77 77),Z5213,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1646,(R (R Z7031 u52 52) u116 116),Z1646,Z1646⟩,⟨Z2810,Z7784,Z2810,Z2810⟩,Z3749⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z5508,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z2011,Z7228,Z2011,Z2011⟩,(R u121 Z2979 121),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4768 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1104 21),Z5678,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2135,(R (R Z7261 u52 52) u116 116),Z2135,Z2135⟩,Z3166⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4870 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1249,(R (R Z6774 u13 13) u77 77),Z1249,Z1249⟩,⟨Z2371,(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),Z2371,Z2371⟩,Z3303⟩,⟨⟨Z608,Z5115,Z608,Z608⟩,⟨Z1527,(R (R Z6924 u13 13) u77 77),Z1527,Z1527⟩,⟨(R u82 Z2577 82),Z7680,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3589⟩,⟨⟨Z826,Z5385,Z826,Z826⟩,⟨(R Z1734 u38 38),Z7071,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2875,(R (R Z7833 u52 52) u116 116),Z2875,Z2875⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4792 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,Z5749,Z1141,Z1141⟩,⟨(R u108 Z2197 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3200⟩,⟨⟨(R u65 Z441 65),(R (R Z4892 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2403 u39 39),Z7444,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3359⟩,⟨⟨Z708,Z5158,Z708,Z708⟩,⟨(R u27 Z1570 27),Z6979,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2706 37),(R (R Z7729 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3644⟩,⟨⟨(R u82 Z926 82),Z5431,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1819,Z7139,Z1819,Z1819⟩,(R Z2911 u116 116),Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4815 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1182,Z5852,Z1182,Z1182⟩,⟨(R u108 Z2264 108),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z501,Z5069,Z501,Z501⟩,⟨(R u91 Z1425 91),Z6858,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7476,Z2455,Z2455⟩,Z3432⟩,⟨⟨Z729,Z5180,Z729,Z729⟩,⟨Z1621,Z7006,Z1621,Z1621⟩,⟨(R Z2778 u38 38),(R (R Z7759 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3713⟩,⟨⟨(R u91 Z973 91),Z5469,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7177 u13 13) u77 77),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u57 Z2950 57),Z3879⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4845 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1212,Z6736,Z1212,Z1212⟩,⟨Z2330,(R (R Z7364 u13 13) u77 77),Z2330,Z2330⟩,Z3276⟩,⟨⟨Z565,Z5090,Z565,Z565⟩,⟨Z1503,Z6892,Z1503,Z1503⟩,⟨(R u108 Z2479 108),Z7649,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3519⟩,⟨⟨Z778,Z5283,Z778,Z778⟩,⟨Z1650,Z7036,Z1650,Z1650⟩,⟨Z2821,Z7789,Z2821,Z2821⟩,Z3756⟩,⟨⟨Z1021,Z5556,Z1021,Z1021⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z7233,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,Z3052,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4776 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1111,Z5702,Z1111,Z1111⟩,⟨(R u108 Z2145 108),Z7267,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3175⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4876 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1253 u72 72),Z6782,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3310⟩,⟨⟨Z612,Z5128,Z612,Z612⟩,⟨Z1539,(R (R Z6929 u13 13) u77 77),Z1539,Z1539⟩,⟨(R u82 Z2587 82),Z7688,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3596⟩,⟨⟨Z830,Z5389,Z830,Z830⟩,⟨(R (R Z1759 u97 97) u102 102),Z7112,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2887,(R (R Z7838 u52 52) u116 116),Z2887,Z2887⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4800 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1150 21),Z5803,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2251 108),Z7292,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3207⟩,⟨⟨Z460,(R (R Z4899 u8 8) u72 72),Z460,Z460⟩,⟨(R u91 Z1388 91),Z6839,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R Z7449 u52 52) u116 116),Z2418,Z2418⟩,Z3376⟩,⟨⟨Z712,Z5163,Z712,Z712⟩,⟨(R u91 Z1584 91),(R (R Z6988 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7738,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3666⟩,⟨⟨(R u82 Z931 82),Z5441,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u108 Z1846 108),(R (R Z7148 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2926 57),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4823 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u85 85),Z5870,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2268 108),(R (R Z7344 u13 13) u77 77),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3264⟩,⟨⟨Z509,Z5073,Z509,Z509⟩,⟨(R u91 Z1429 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,(R (R Z7483 u52 52) u116 116),Z2464,Z2464⟩,Z3456⟩,⟨⟨Z744,Z5184,Z744,Z744⟩,⟨Z1629,(R (R Z7012 u52 52) u116 116),Z1629,Z1629⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7763 u52 52) u116 116),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3721⟩,⟨⟨(R u91 Z982 91),Z5479,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u57 Z2954 57),Z3883⟩⟩,⟨⟨⟨Z175,(R (R Z4852 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1224 u8 8),Z6749,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2336,(R (R Z7369 u13 13) u77 77),Z2336,Z2336⟩,Z3280⟩,⟨⟨Z582,Z5095,Z582,Z582⟩,⟨Z1507,Z6900,Z1507,Z1507⟩,⟨(R u57 Z2493 57),Z7655,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3545⟩,⟨⟨Z790,Z5312,Z790,Z790⟩,⟨Z1654,Z7045,Z1654,Z1654⟩,⟨(R Z2830 u39 39),(R (R Z7793 u52 52) u116 116),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3763⟩,⟨⟨Z1032,Z5586,Z1032,Z1032⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z7244 u52 52) u116 116),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4781 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1133 82),Z5706,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u108 Z2155 108),Z7271,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3182⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4882 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z6789 u52 52) u116 116),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2385,(R (R Z7397 u13 13) u77 77),Z2385,Z2385⟩,Z3322⟩,⟨⟨Z685,Z5134,Z685,Z685⟩,⟨Z1548,Z6940,Z1548,Z1548⟩,⟨(R (R Z2616 u52 52) u59 59),Z7699,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3620⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5412,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7122,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2895,(R (R Z7844 u52 52) u116 116),Z2895,Z2895⟩,Z3824⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4804 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1158,Z5813,Z1158,Z1158⟩,⟨(R u108 Z2256 108),(R (R Z7302 u13 13) u77 77),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3219⟩,⟨⟨Z472,(R (R Z4903 u8 8) u72 72),Z472,Z472⟩,⟨(R u27 Z1398 27),Z6846,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R (R Z7457 u52 52) u116 116),Z2438,Z2438⟩,Z3384⟩,⟨⟨Z716,Z5170,Z716,Z716⟩,⟨(R u91 Z1591 91),Z6996,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2757,Z7743,Z2757,Z2757⟩,Z3690⟩,⟨⟨(R u82 Z935 82),Z5452,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u108 Z1855 108),Z7160,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2939 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4828 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),(R (R Z6715 u13 13) u77 77),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2274 108),(R (R Z7353 u13 13) u77 77),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3268⟩,⟨⟨(R u27 Z518 27),Z5081,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z6876,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2468 108),Z7488,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3472⟩,⟨⟨Z759,Z5189,Z759,Z759⟩,⟨Z1641,Z7024,Z1641,Z1641⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7772 u52 52) u116 116),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3743⟩,⟨⟨Z1006,Z5493,Z1006,Z1006⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7192,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,(R u121 Z2974 121),Z3891⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4858 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,(R (R Z6760 u52 52) u116 116),Z1232,Z1232⟩,⟨Z2345,(R (R Z7374 u13 13) u77 77),Z2345,Z2345⟩,Z3284⟩,⟨⟨Z593,Z5099,Z593,Z593⟩,⟨Z1511,(R (R Z6913 u52 52) u116 116),Z1511,Z1511⟩,⟨(R (R Z2537 u97 97) u117 117),Z7662,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3568⟩,⟨⟨Z806,Z5338,Z806,Z806⟩,⟨Z1658,(R (R Z7057 u13 13) u77 77),Z1658,Z1658⟩,⟨Z2861,Z7805,Z2861,Z2861⟩,Z3780⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5604,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z7249,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57),(R (R Z4760 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4765 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1098 21),Z5670,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2122,Z7256,Z2122,Z2122⟩,(R u121 Z3144 121)⟩,⟨⟨Z247,(R (R Z4866 u8 8) u72 72),Z247,Z247⟩,⟨Z1242,(R (R Z6769 u13 13) u77 77),Z1242,Z1242⟩,⟨(R Z2354 u38 38),(R (R Z7385 u13 13) u77 77),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3299⟩,⟨⟨Z603,Z5112,Z603,Z603⟩,⟨Z1517,(R (R Z6921 u13 13) u77 77),Z1517,Z1517⟩,⟨(R (R Z2565 u18 18) u52 52),Z7675,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3577⟩,⟨⟨Z822,Z5366,Z822,Z822⟩,⟨Z1712,(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),Z1712,Z1712⟩,⟨Z2869,(R (R Z7813 u52 52) u116 116),Z2869,Z2869⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4788 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1138 82),Z5737,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2162,(R (R Z7283 u52 52) u116 116),Z2162,Z2162⟩,Z3193⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4887 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u82 Z1353 82),Z6820,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2395,Z7432,Z2395,Z2395⟩,Z3351⟩,⟨⟨Z690,Z5154,Z690,Z690⟩,⟨(R u27 Z1560 27),Z6973,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7723 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3639⟩,⟨⟨(R u82 Z922 82),Z5421,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u103 Z1808 103),(R (R Z7133 u52 52) u116 116),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2906 u116 116),(R (R Z7851 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨Z88,(R (R Z4810 u8 8) u72 72),Z88,Z88⟩,⟨Z1167,Z5847,Z1167,Z1167⟩,⟨(R u108 Z2261 108),(R (R Z7335 u13 13) u77 77),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3247⟩,⟨⟨Z488,Z5065,Z488,Z488⟩,⟨(R u91 Z1421 91),Z6854,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z7463,Z2449,Z2449⟩,Z3413⟩,⟨⟨(R Z722 u77 77),Z5176,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,Z7003,Z1606,Z1606⟩,⟨(R Z2774 u38 38),(R (R Z7755 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3707⟩,⟨⟨(R u27 Z954 27),Z5462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1882 37),Z7171,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2947 57),Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4839 u8 8) u72 72),Z141,Z141⟩,⟨Z1206,(R (R Z6727 u52 52) u116 116),Z1206,Z1206⟩,⟨(R u37 Z2290 37),(R (R Z7359 u13 13) u77 77),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3273⟩,⟨⟨(R u91 Z555 91),Z5087,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z6883,Z1500,Z1500⟩,⟨Z2476,Z7646,Z2476,Z2476⟩,Z3514⟩,⟨⟨(R Z774 u77 77),Z5233,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1647,(R (R Z7032 u52 52) u116 116),Z1647,Z1647⟩,⟨Z2811,Z7785,Z2811,Z2811⟩,Z3750⟩,⟨⟨(R Z1014 u52 52),Z5528,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2028,Z7229,Z2028,Z2028⟩,(R u121 Z2980 121),(R (R Z4741 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4769 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1105 21),Z5679,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2138 u44 44),Z7262,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3172⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4872 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1250 u72 72),(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7389 u13 13) u77 77),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3306⟩,⟨⟨(R u108 Z609 108),Z5116,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1530,(R (R Z6926 u13 13) u77 77),Z1530,Z1530⟩,⟨Z2584,(R (R Z7682 u52 52) u116 116),Z2584,Z2584⟩,Z3591⟩,⟨⟨(R Z827 u72 72),Z5386,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1735 u38 38),Z7076,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2879,Z7834,Z2879,Z2879⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4795 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u85 85),Z5751,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z2198 108),(R (R Z7289 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3201⟩,⟨⟨(R u65 Z447 65),(R (R Z4894 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z6829,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2406 u39 39),Z7445,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3372⟩,⟨⟨Z709,Z5159,Z709,Z709⟩,⟨(R u27 Z1571 27),Z6980,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7735,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3645⟩,⟨⟨(R u82 Z927 82),Z5432,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1822,(R (R Z7141 u52 52) u116 116),Z1822,Z1822⟩,(R u57 Z2915 57),Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4816 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1183,Z5866,Z1183,Z1183⟩,⟨(R u108 Z2265 108),(R (R Z7340 u13 13) u77 77),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3260 u123 123)⟩,⟨⟨Z506,Z5070,Z506,Z506⟩,⟨(R u91 Z1426 91),(R (R Z6859 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2458 u44 44),Z7477,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3433⟩,⟨⟨Z732,Z5181,Z732,Z732⟩,⟨Z1622,Z7008,Z1622,Z1622⟩,⟨(R Z2779 u38 38),Z7760,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3716⟩,⟨⟨(R u91 Z977 91),Z5473,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7178 u13 13) u77 77),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u57 Z2951 57),Z3880⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4846 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1214,Z6738,Z1214,Z1214⟩,⟨Z2332,(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),Z2332,Z2332⟩,Z3277⟩,⟨⟨Z570,Z5091,Z570,Z570⟩,⟨Z1504,Z6893,Z1504,Z1504⟩,⟨(R u108 Z2480 108),Z7650,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3521⟩,⟨⟨Z781,Z5305,Z781,Z781⟩,⟨Z1651,(R (R Z7037 u13 13) u77 77),Z1651,Z1651⟩,⟨Z2824,Z7790,Z2824,Z2824⟩,Z3757⟩,⟨⟨(R u82 Z1026 82),Z5557,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z7234 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4777 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,Z5703,Z1115,Z1115⟩,⟨(R u108 Z2147 108),(R (R Z7268 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3178⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4879 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1307,Z6783,Z1307,Z1307⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3314⟩,⟨⟨Z671,Z5129,Z671,Z671⟩,⟨Z1541,(R (R Z6930 u13 13) u77 77),Z1541,Z1541⟩,⟨(R Z2588 u116 116),(R (R Z7693 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3613⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5399,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7114 u52 52) u116 116),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2889,(R (R Z7839 u52 52) u116 116),Z2889,Z2889⟩,Z3818⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4801 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1151 21),Z5808,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2252 108),(R (R Z7296 u13 13) u77 77),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3208⟩,⟨⟨Z463,(R (R Z4900 u8 8) u72 72),Z463,Z463⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6842,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2431 u109 109),Z7451,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3378⟩,⟨⟨Z713,Z5165,Z713,Z713⟩,⟨(R u91 Z1585 91),Z6992,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7739,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3668⟩,⟨⟨(R u82 Z932 82),Z5442,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1848,Z7150,Z1848,Z1848⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4825 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u85 85),Z5871,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2269 108),(R (R Z7347 u13 13) u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3265⟩,⟨⟨Z510,Z5074,Z510,Z510⟩,⟨(R u91 Z1430 91),Z6872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,(R (R Z7484 u52 52) u116 116),Z2465,Z2465⟩,Z3462⟩,⟨⟨(R Z747 u13 13),Z5185,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1634,Z7014,Z1634,Z1634⟩,⟨(R Z2801 u117 117),(R (R Z7764 u52 52) u116 116),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3722⟩,⟨⟨Z985,Z5480,Z985,Z985⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7185 u13 13) u77 77),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u57 Z2955 57),Z3884⟩⟩,⟨⟨⟨Z182,(R (R Z4855 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1225 u8 8),Z6752,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2339,(R (R Z7371 u13 13) u77 77),Z2339,Z2339⟩,Z3281⟩,⟨⟨(R Z588 u44 44),Z5096,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,(R (R Z6901 u13 13) u77 77),Z1508,Z1508⟩,⟨(R u57 Z2499 57),(R (R Z7656 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3546⟩,⟨⟨Z796,Z5318,Z796,Z796⟩,⟨Z1655,Z7047,Z1655,Z1655⟩,⟨(R Z2831 u39 39),Z7794,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3775⟩,⟨⟨(R Z1040 u116 116),Z5587,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),Z7245,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3100 u116 116) u123 123),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4782 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1134 82),Z5707,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u108 Z2156 108),(R (R Z7279 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3183⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4883 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u82 Z1344 82),Z6790,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2386,Z7424,Z2386,Z2386⟩,Z3326⟩,⟨⟨Z686,Z5135,Z686,Z686⟩,⟨Z1550,Z6941,Z1550,Z1550⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7701 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3632⟩,⟨⟨(R u82 Z911 82),Z5414,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1765,(R (R Z7124 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2899,(R (R Z7845 u52 52) u116 116),Z2899,Z2899⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4805 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1160 21),Z5814,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2257 108),(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z475,Z4956,Z475,Z475⟩,⟨(R u27 Z1399 27),Z6850,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,Z7458,Z2439,Z2439⟩,Z3385⟩,⟨⟨Z717,Z5171,Z717,Z717⟩,⟨(R u91 Z1592 91),(R (R Z6997 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,(R (R Z7744 u52 52) u116 116),Z2764,Z2764⟩,Z3691⟩,⟨⟨Z936,Z5454,Z936,Z936⟩,⟨Z1857,(R (R Z7163 u52 52) u116 116),Z1857,Z1857⟩,(R u121 Z2940 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4831 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z6716,Z1201,Z1201⟩,⟨(R u108 Z2275 108),(R (R Z7354 u13 13) u77 77),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3269⟩,⟨⟨(R u27 Z522 27),Z5083,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6877,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2472 108),(R (R Z7639 u52 52) u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3475⟩,⟨⟨Z760,Z5190,Z760,Z760⟩,⟨Z1642,Z7025,Z1642,Z1642⟩,⟨Z2806,Z7774,Z2806,Z2806⟩,Z3745⟩,⟨⟨(R Z1010 u18 18),Z5503,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7194,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u121 Z2975 121),(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4861 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,Z6763,Z1234,Z1234⟩,⟨Z2348,(R (R Z7375 u13 13) u77 77),Z2348,Z2348⟩,Z3288⟩,⟨⟨Z596,Z5100,Z596,Z596⟩,⟨Z1512,Z6915,Z1512,Z1512⟩,⟨Z2541,(R (R Z7663 u52 52) u116 116),Z2541,Z2541⟩,Z3570⟩,⟨⟨Z809,Z5354,Z809,Z809⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7058 u13 13) u77 77),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2862,Z7806,Z2862,Z2862⟩,Z3783⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5634,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z7251,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3117 57),(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4766 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1099 21),Z5676,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2126,Z7257,Z2126,Z2126⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4867 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1245,(R (R Z6770 u13 13) u77 77),Z1245,Z1245⟩,⟨(R Z2355 u38 38),(R (R Z7386 u13 13) u77 77),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩,⟨⟨(R u108 Z604 108),Z5113,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1518,(R (R Z6922 u13 13) u77 77),Z1518,Z1518⟩,⟨Z2573,Z7676,Z2573,Z2573⟩,Z3578⟩,⟨⟨(R Z824 u72 72),Z5370,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1726,(R (R Z7065 u13 13) u77 77),Z1726,Z1726⟩,⟨Z2873,(R (R Z7814 u52 52) u116 116),Z2873,Z2873⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4789 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1139 82),Z5747,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2170,Z7285,Z2170,Z2170⟩,Z3198⟩,⟨⟨Z406,(R (R Z4888 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1356 u89 89),Z6821,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2398,(R (R Z7440 u52 52) u116 116),Z2398,Z2398⟩,Z3352⟩,⟨⟨Z691,Z5155,Z691,Z691⟩,⟨(R u27 Z1565 27),Z6976,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7727 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3641⟩,⟨⟨(R u82 Z924 82),Z5422,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1815 u97 97),Z7134,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2908 u116 116),Z3839⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4811 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,Z5849,Z1180,Z1180⟩,⟨(R u108 Z2262 108),(R (R Z7337 u13 13) u77 77),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3257⟩,⟨⟨Z497,Z5066,Z497,Z497⟩,⟨(R u91 Z1423 91),Z6855,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,(R (R Z7464 u52 52) u116 116),Z2450,Z2450⟩,Z3415⟩,⟨⟨Z723,Z5177,Z723,Z723⟩,⟨Z1614,Z7004,Z1614,Z1614⟩,⟨(R Z2776 u38 38),Z7756,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3708⟩,⟨⟨(R u91 Z967 91),Z5464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1883 37),Z7172,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2948 57),Z3876⟩⟩,⟨⟨⟨Z161,(R (R Z4842 u8 8) u72 72),Z161,Z161⟩,⟨Z1208,Z6729,Z1208,Z1208⟩,⟨(R Z2299 u13 13),(R (R Z7360 u13 13) u77 77),(R Z2299 u13 13),(R Z2299 u13 13)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z5088,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z6889,Z1501,Z1501⟩,⟨Z2477,Z7647,Z2477,Z2477⟩,Z3515⟩,⟨⟨(R Z776 u77 77),Z5281,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1648,(R (R Z7033 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2813,Z7786,Z2813,Z2813⟩,Z3752⟩,⟨⟨(R u82 Z1016 82),Z5530,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7230,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u121 Z2981 121),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4770 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,Z5699,Z1109,Z1109⟩,⟨(R Z2140 u44 44),Z7264,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3173⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4873 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z6777 u13 13) u77 77),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7390 u13 13) u77 77),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3308⟩,⟨⟨(R u108 Z610 108),Z5117,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1537,(R (R Z6927 u13 13) u77 77),Z1537,Z1537⟩,⟨(R u82 Z2585 82),(R (R Z7683 u52 52) u116 116),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3593⟩,⟨⟨(R Z828 u72 72),Z5387,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1737 u38 38),(R (R Z7078 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2881 u52 52),Z7835,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4797 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5752,Z1148,Z1148⟩,⟨Z2207,Z7290,Z2207,Z2207⟩,Z3204⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4896 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1381 91),(R (R Z6835 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2407 u39 39),Z7447,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3373⟩,⟨⟨Z710,Z5161,Z710,Z710⟩,⟨(R u27 Z1572 27),Z6982,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2712 37),Z7736,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3661⟩,⟨⟨(R u82 Z929 82),Z5433,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1825,Z7143,Z1825,Z1825⟩,(R u57 Z2923 57),Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4819 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,Z5868,Z1184,Z1184⟩,⟨(R u108 Z2266 108),(R (R Z7341 u13 13) u77 77),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3262 u123 123)⟩,⟨⟨Z507,Z5071,Z507,Z507⟩,⟨(R u91 Z1427 91),Z6860,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2461 u44 44),(R (R Z7479 u52 52) u116 116),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3437⟩,⟨⟨Z733,Z5182,Z733,Z733⟩,⟨Z1623,Z7010,Z1623,Z1623⟩,⟨Z2790,Z7761,Z2790,Z2790⟩,Z3718⟩,⟨⟨(R u91 Z979 91),Z5474,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7180 u13 13) u77 77),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u57 Z2952 57),Z3881⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4847 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1216,(R (R Z6744 u52 52) u116 116),Z1216,Z1216⟩,⟨Z2333,(R (R Z7367 u13 13) u77 77),Z2333,Z2333⟩,Z3278⟩,⟨⟨Z576,Z5092,Z576,Z576⟩,⟨Z1505,Z6895,Z1505,Z1505⟩,⟨Z2481,Z7652,Z2481,Z2481⟩,Z3524⟩,⟨⟨Z783,Z5307,Z783,Z783⟩,⟨Z1652,Z7041,Z1652,Z1652⟩,⟨(R Z2827 u39 39),(R (R Z7791 u52 52) u116 116),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3760⟩,⟨⟨(R u82 Z1027 82),Z5568,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7235,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3074 u52 52) u59 59),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4778 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1121 u18 18),Z5704,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2150,Z7269,Z2150,Z2150⟩,Z3180⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4880 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1329 u18 18) u25 25),Z6784,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2382,(R (R Z7395 u13 13) u77 77),Z2382,Z2382⟩,Z3317⟩,⟨⟨Z682,Z5131,Z682,Z682⟩,⟨Z1545,Z6934,Z1545,Z1545⟩,⟨Z2594,Z7694,Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5401,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7115,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2893,Z7842,Z2893,Z2893⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4802 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1152 21),Z5811,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2253 108),(R (R Z7299 u13 13) u77 77),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3210⟩,⟨⟨Z466,(R (R Z4901 u8 8) u72 72),Z466,Z466⟩,⟨(R u27 Z1395 27),Z6843,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7455,Z2435,Z2435⟩,Z3380⟩,⟨⟨Z714,Z5168,Z714,Z714⟩,⟨(R u91 Z1586 91),Z6993,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2753,Z7740,Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u82 Z933 82),Z5443,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1851,Z7151,Z1851,Z1851⟩,(R u121 Z2931 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4826 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u85 85),Z5872,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2270 108),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3266⟩,⟨⟨Z511,Z5076,Z511,Z511⟩,⟨Z1447,Z6873,Z1447,Z1447⟩,⟨(R u108 Z2466 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3463⟩,⟨⟨Z755,Z5187,Z755,Z755⟩,⟨Z1636,Z7015,Z1636,Z1636⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7765 u52 52) u116 116),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3733⟩,⟨⟨Z989,Z5490,Z989,Z989⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7186 u13 13) u77 77),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u57 Z2956 57),Z3885⟩⟩,⟨⟨⟨Z187,(R (R Z4856 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1227 u8 8),Z6753,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2341,(R (R Z7372 u13 13) u77 77),Z2341,Z2341⟩,Z3282⟩,⟨⟨(R Z589 u44 44),Z5097,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1509,Z6905,Z1509,Z1509⟩,⟨(R u121 Z2516 121),Z7658,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3550⟩,⟨⟨(R Z799 u8 8),Z5331,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1656,(R (R Z7049 u52 52) u116 116),Z1656,Z1656⟩,⟨(R Z2854 u117 117),Z7796,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3776⟩,⟨⟨(R u21 Z1043 21),Z5594,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u57 Z2070 57),Z7246,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3106 57),(R (R Z4758 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4783 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z5734,Z1135,Z1135⟩,⟨(R u108 Z2157 108),Z7280,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3184⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4884 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u82 Z1347 82),Z6791,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2388,Z7425,Z2388,Z2388⟩,Z3337⟩,⟨⟨Z687,Z5136,Z687,Z687⟩,⟨Z1552,(R (R Z6942 u52 52) u116 116),Z1552,Z1552⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7708 u52 52) u116 116),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3633⟩,⟨⟨(R u82 Z913 82),Z5415,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1787 u39 39),Z7128,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2900,Z7848,Z2900,Z2900⟩,Z3829⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4806 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1161 21),Z5815,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 Z2258 108),(R (R Z7304 u13 13) u77 77),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3234 u59 59)⟩,⟨⟨Z481,Z4965,Z481,Z481⟩,⟨(R u27 Z1402 27),Z6851,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,Z7459,Z2443,Z2443⟩,Z3386⟩,⟨⟨(R Z718 u77 77),Z5172,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1596 91),Z6998,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2766,Z7746,Z2766,Z2766⟩,Z3692⟩,⟨⟨(R u27 Z938 27),Z5457,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u108 Z1859 108),(R (R Z7167 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2942 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4834 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z6719,Z1202,Z1202⟩,⟨(R u37 Z2278 37),(R (R Z7356 u13 13) u77 77),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3270⟩,⟨⟨(R u27 Z531 27),Z5084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z6878 u52 52) u116 116),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u108 Z2473 108),Z7640,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3508⟩,⟨⟨(R Z771 u77 77),Z5191,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1643,(R (R Z7027 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2807,Z7782,Z2807,Z2807⟩,Z3746⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5505,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7198 u52 52) u116 116),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u121 Z2976 121),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z4863 u8 8) u72 72),Z191,Z191⟩,⟨Z1236,(R (R Z6764 u13 13) u77 77),Z1236,Z1236⟩,⟨(R Z2350 u38 38),(R (R Z7376 u13 13) u77 77),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3291⟩,⟨⟨(R u108 Z598 108),Z5101,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1513,Z6916,Z1513,Z1513⟩,⟨Z2547,Z7665,Z2547,Z2547⟩,Z3572⟩,⟨⟨Z813,Z5359,Z813,Z813⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7059 u13 13) u77 77),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2863,Z7807,Z2863,Z2863⟩,Z3784⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5636,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2106 121),Z7252,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3118 57),(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4767 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1103 21),Z5677,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2134,Z7259,Z2134,Z2134⟩,Z3158⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4869 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1248 u72 72),(R (R Z6773 u13 13) u77 77),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2367,(R (R Z7387 u13 13) u77 77),Z2367,Z2367⟩,Z3301⟩,⟨⟨(R u108 Z606 108),Z5114,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1520,(R (R Z6923 u13 13) u77 77),Z1520,Z1520⟩,⟨(R u82 Z2574 82),(R (R Z7678 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3579⟩,⟨⟨(R Z825 u72 72),Z5372,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1733 u38 38),(R (R Z7067 u13 13) u77 77),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2874,Z7817,Z2874,Z2874⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4791 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1140 82),Z5748,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7287 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3199⟩,⟨⟨(R u65 Z434 65),(R (R Z4891 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6823,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2401,Z7442,Z2401,Z2401⟩,Z3353⟩,⟨⟨(R Z694 u13 13),Z5156,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u27 Z1566 27),(R (R Z6978 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),(R (R Z7728 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨(R u82 Z925 82),Z5425,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1818,Z7135,Z1818,Z1818⟩,(R Z2910 u116 116),Z3840⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4812 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z5851,Z1181,Z1181⟩,⟨(R u108 Z2263 108),(R (R Z7338 u13 13) u77 77),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3258 u123 123)⟩,⟨⟨Z499,Z5067,Z499,Z499⟩,⟨(R u91 Z1424 91),Z6857,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,(R (R Z7475 u52 52) u116 116),Z2451,Z2451⟩,Z3417⟩,⟨⟨Z724,Z5179,Z724,Z724⟩,⟨Z1620,(R (R Z7005 u52 52) u116 116),Z1620,Z1620⟩,⟨(R Z2777 u38 38),Z7757,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3712⟩,⟨⟨(R u91 Z971 91),Z5466,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R (R Z7176 u13 13) u77 77),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2949 57),Z3877⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4843 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1210,(R (R Z6732 u13 13) u77 77),Z1210,Z1210⟩,⟨Z2329,(R (R Z7361 u13 13) u77 77),Z2329,Z2329⟩,Z3275⟩,⟨⟨(R u91 Z558 91),Z5089,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z6891,Z1502,Z1502⟩,⟨(R u108 Z2478 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3517⟩,⟨⟨Z777,Z5282,Z777,Z777⟩,⟨Z1649,Z7035,Z1649,Z1649⟩,⟨Z2815,(R (R Z7787 u52 52) u116 116),Z2815,Z2815⟩,Z3754⟩,⟨⟨(R u82 Z1018 82),Z5535,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7232,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u121 Z2982 121),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4773 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z5700,Z1110,Z1110⟩,⟨(R u108 Z2144 108),Z7266,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3174⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4874 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1252 u72 72),Z6781,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2378 u109 109),(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3309⟩,⟨⟨(R u108 Z611 108),Z5127,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1538,(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),Z1538,Z1538⟩,⟨(R u82 Z2586 82),(R (R Z7684 u52 52) u116 116),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3595⟩,⟨⟨(R Z829 u72 72),Z5388,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1752,Z7108,Z1752,Z1752⟩,⟨(R Z2884 u52 52),(R (R Z7837 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4799 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1149 21),Z5785,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2222 u123 123),Z7291,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3205⟩,⟨⟨Z459,(R (R Z4898 u8 8) u72 72),Z459,Z459⟩,⟨(R u91 Z1387 91),Z6837,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u103 Z2416 103),Z7448,(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3375⟩,⟨⟨Z711,Z5162,Z711,Z711⟩,⟨(R u91 Z1580 91),Z6983,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2714 37),(R (R Z7737 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3663⟩,⟨⟨(R u82 Z930 82),Z5436,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1831,Z7146,Z1831,Z1831⟩,(R u57 Z2924 57),Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4822 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),Z5869,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2267 108),(R (R Z7343 u13 13) u77 77),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3263 u123 123)⟩,⟨⟨Z508,Z5072,Z508,Z508⟩,⟨(R u91 Z1428 91),Z6869,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2462 108),Z7481,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3439⟩,⟨⟨Z742,Z5183,Z742,Z742⟩,⟨Z1626,Z7011,Z1626,Z1626⟩,⟨Z2797,Z7762,Z2797,Z2797⟩,Z3719⟩,⟨⟨(R u91 Z980 91),Z5478,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7183 u13 13) u77 77),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u57 Z2953 57),Z3882⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4849 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1219,(R (R Z6748 u13 13) u77 77),Z1219,Z1219⟩,⟨Z2335,(R (R Z7368 u13 13) u77 77),Z2335,Z2335⟩,Z3279⟩,⟨⟨Z579,Z5093,Z579,Z579⟩,⟨Z1506,(R (R Z6897 u52 52) u116 116),Z1506,Z1506⟩,⟨(R u57 Z2490 57),Z7654,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3531⟩,⟨⟨Z784,Z5308,Z784,Z784⟩,⟨Z1653,Z7043,Z1653,Z1653⟩,⟨(R Z2829 u39 39),(R (R Z7792 u52 52) u116 116),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3762⟩,⟨⟨(R u82 Z1029 82),Z5584,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2054,Z7236,Z2054,Z2054⟩,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4780 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1132 82),Z5705,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z2154 108),Z7270,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3181⟩,⟨⟨Z300,(R (R Z4881 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1330 u25 25),Z6787,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2383,(R (R Z7396 u13 13) u77 77),Z2383,Z2383⟩,Z3319⟩,⟨⟨Z684,Z5132,Z684,Z684⟩,⟨Z1547,Z6936,Z1547,Z1547⟩,⟨Z2606,Z7695,Z2606,Z2606⟩,Z3619⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5402,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1762 u97 97),Z7118,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2894,(R (R Z7843 u52 52) u116 116),Z2894,Z2894⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4803 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1154,Z5812,Z1154,Z1154⟩,⟨(R u108 Z2254 108),(R (R Z7301 u13 13) u77 77),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3211⟩,⟨⟨Z471,(R (R Z4902 u8 8) u72 72),Z471,Z471⟩,⟨(R u27 Z1397 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2437,Z7456,Z2437,Z2437⟩,Z3382⟩,⟨⟨Z715,Z5169,Z715,Z715⟩,⟨(R u91 Z1590 91),Z6995,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2754,Z7742,Z2754,Z2754⟩,Z3689⟩,⟨⟨(R u82 Z934 82),Z5445,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u108 Z1853 108),(R (R Z7159 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2933 121),Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4827 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z6714,Z1199,Z1199⟩,⟨(R u108 Z2271 108),(R (R Z7351 u13 13) u77 77),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3267⟩,⟨⟨(R u27 Z515 27),Z5079,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z6874 u52 52) u116 116),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u108 Z2467 108),Z7486,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3470⟩,⟨⟨Z758,Z5188,Z758,Z758⟩,⟨Z1640,(R (R Z7023 u52 52) u116 116),Z1640,Z1640⟩,⟨(R (R Z2803 u102 102) u117 117),Z7768,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3742⟩,⟨⟨Z995,Z5492,Z995,Z995⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7190,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R u121 Z2973 121),Z3886⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4857 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1229,Z6758,Z1229,Z1229⟩,⟨Z2342,(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),Z2342,Z2342⟩,Z3283⟩,⟨⟨Z592,Z5098,Z592,Z592⟩,⟨Z1510,Z6907,Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z7661,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3564⟩,⟨⟨(R Z803 u8 8),Z5333,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1657,(R (R Z7056 u13 13) u77 77),Z1657,Z1657⟩,⟨Z2859,(R (R Z7804 u52 52) u116 116),Z2859,Z2859⟩,Z3778⟩,⟨⟨(R u21 Z1044 21),Z5601,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2076 57),Z7248,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3111 57),(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4784 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1136,Z5735,Z1136,Z1136⟩,⟨(R u108 Z2158 108),Z7281,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3186⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4885 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u82 Z1350 82),Z6792,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2389,Z7428,Z2389,Z2389⟩,Z3339⟩,⟨⟨Z688,Z5137,Z688,Z688⟩,⟨Z1553,Z6945,Z1553,Z1553⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7719 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3635⟩,⟨⟨(R u82 Z914 82),Z5416,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1788 u39 39),Z7131,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2901,(R (R Z7849 u52 52) u116 116),Z2901,Z2901⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4807 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1162 21),Z5816,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2259 108),(R (R Z7333 u13 13) u77 77),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3245⟩,⟨⟨Z484,Z5053,Z484,Z484⟩,⟨(R u27 Z1403 27),(R (R Z6852 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,Z7460,Z2444,Z2444⟩,Z3388⟩,⟨⟨(R Z720 u77 77),Z5174,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1597 91),Z6999,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2768,Z7747,Z2768,Z2768⟩,Z3694⟩,⟨⟨(R u27 Z941 27),Z5460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1862 108),(R (R Z7168 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z6721,Z1203,Z1203⟩,⟨(R u37 Z2281 37),(R (R Z7357 u13 13) u77 77),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3271⟩,⟨⟨(R u91 Z544 91),Z5085,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z6879 u52 52) u116 116),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2474 108),Z7643,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3509⟩,⟨⟨(R Z772 u77 77),Z5192,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1644,Z7030,Z1644,Z1644⟩,⟨Z2808,(R (R Z7783 u52 52) u116 116),Z2808,Z2808⟩,Z3747⟩,⟨⟨(R (R Z1012 u18 18) u52 52),Z5507,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u103 Z2009 103),Z7199,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z2977 121),Z4659⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4864 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1238,(R (R Z6767 u13 13) u77 77),Z1238,Z1238⟩,⟨(R Z2351 u38 38),(R (R Z7383 u13 13) u77 77),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3294⟩,⟨⟨(R u108 Z600 108),Z5103,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1514,(R (R Z6917 u13 13) u77 77),Z1514,Z1514⟩,⟨Z2558,Z7673,Z2558,Z2558⟩,Z3574⟩,⟨⟨Z815,Z5360,Z815,Z815⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7060 u13 13) u77 77),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2867,(R (R Z7808 u52 52) u116 116),Z2867,Z2867⟩,Z3786⟩,⟨⟨Z1095,Z5647,Z1095,Z1095⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7253 u52 52) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 Z3132 121),(R (R Z4763 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27202 ok27202)
