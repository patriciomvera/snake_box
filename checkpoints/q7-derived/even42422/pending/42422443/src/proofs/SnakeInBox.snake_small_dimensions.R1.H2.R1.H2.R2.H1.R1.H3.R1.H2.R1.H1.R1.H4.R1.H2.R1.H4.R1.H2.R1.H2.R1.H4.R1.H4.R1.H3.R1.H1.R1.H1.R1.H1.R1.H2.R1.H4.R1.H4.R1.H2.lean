import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s38028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1044957166320730180) (lf 57349)) (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 7084401006900703232156) (lf 135798813392904) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430971973) (lf 84671790792716) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9740205152082650513412) (lf 3391803) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160357) (lf 954870336271843392) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 10335182874) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129196200) (lf 7674584203072756809742) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362444841) (lf 7379454319987958022172) (lf 4362444841) (lf 4362444841)) (node (lf 15101206733) (lf 999913478498795600) (lf 15101206733) (lf 15101206733)) (node (lf 1007715) (lf 1044916484390289428) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 878304192388087836) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 8486529186987256873000) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 7674584199774221926408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 891802890871013412) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3195149) (lf 8560280150977884684358) (lf 1597575)) (node (lf 95119098552483) (lf 1135014320024813612) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 1112492471449255948) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 8707709956493916209164) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1206988891270258692) (lf 3293509) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 368677) (lf 1117002668079775816) (lf 368677) (lf 368677)) (node (lf 876635) (lf 990882084149420068) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 1071934784022282254) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910023) (lf 3219847) (lf 1677910023) (lf 1677910023)) (node (lf 64324987297813) (lf 9150395794262824747036) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 15839158380) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 8560289130689348747284) (lf 1859763) (lf 1859763))) (node (node (lf 10537312397) (lf 1135014318951071772) (lf 10537312397) (lf 10537312397)) (node (lf 855787295844221082) (lf 9298023798844391161900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 1044909887320522760) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020088509751603462204) (lf 120957285662756) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 122060555403356) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 1035935128356700206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1112470481350590478) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 122055186694156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026924173) (lf 3359063) (lf 14026924173) (lf 14026924173)) (node (lf 33538124849165) (lf 1117010368419266646) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226382986) (lf 114354578554931) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298226494919463764140) (lf 130851414065166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 756688309610414104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516153) (lf 9150611967044938924060) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 8559919828922833928200) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114389) (lf 891797393312874522) (lf 16712114389) (lf 16712114389))) (node (node (lf 52231030431771) (lf 1026907585788018718) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738221977645) (lf 8265006135112823734324) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 130851011411976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 8560181066288524214332) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 1135014320561684532) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 135799618699284) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032745) (lf 7674512145478718750734) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 4228243471) (lf 1144039662764933220) (lf 4228243471) (lf 4228243471)) (node (lf 7449731087) (lf 936857586157355078) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 6936714443421567451156) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 32437539397651) (lf 1026927927625547800) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023591) (lf 7379481348182792060968) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 81372987424776) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 127553684439066) (lf 2023639) (lf 2023639))) (node (node (lf 12953313437) (lf 900827139132686376) (lf 12953313437) (lf 12953313437)) (node (lf 106115557187741) (lf 9298113886230101524552) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 8559928838321111941132) (lf 15101305041) (lf 15101305041)) (node (lf 17114833145) (lf 1044943972181000260) (lf 17114833145) (lf 17114833145))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 1071986461069115460) (lf 286727)) (node (lf 15235080355) (lf 954870334929666092) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 9127223304) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 8781343810401557757964) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13490004101) (lf 3309885) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279962468516) (lf 1026926277485690944) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 990876586591281178) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742819) (lf 846754799835119630) (lf 7315742819) (lf 7315742819))) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369129474180087848) (lf 9150341751067296202780) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6107619411) (lf 1062963873282097232) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 108861583835156) (lf 2023669) (lf 2023669))) (node (node (lf 51129237020685) (lf 900827138327379996) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622809) (lf 6862972516317008347180) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 8707601867903835865096) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 999889283538518052) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3326221) (lf 8781695123058330501190) (lf 1335443)) (node (lf 125905692565667) (lf 878300895061114926) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819226783) (lf 936847138179645452) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 990868890010025996) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7527046286980775231620) (lf 3227975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094009381) (lf 963886881576763476) (lf 4094009381) (lf 4094009381)) (node (lf 1794253) (lf 891816092325429308) (lf 1794253) (lf 1794253)) (node (lf 7315693613) (lf 8191246159524894654478) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 9297996768450533867548) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 15972884590) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389599349) (lf 738675005847797786) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345229) (lf 878294296917508126) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372998078618) (lf 7896161321232462676012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 108860778528776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180253) (lf 130852890460196) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 127558247841886) (lf 10000343173)) (node (lf 8412526040113757855876) (lf 1144021519413788718) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 936847138313863182) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 8191345237617185357836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026907785) (lf 3178845) (lf 14026907785) (lf 14026907785)) (node (lf 130303739076749) (lf 1026943873429831776) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 1466436) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 8560289127390813863950) (lf 8523735147) (lf 8523735147))) (node (node (lf 1261038683667218440) (lf 783709907374686232) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515699) (lf 6862945487022662680606) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 5682236760618164142088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 1044919782925172762) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579279) (lf 1144001176099864606) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311901) (lf 9298059832039456702516) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 8781641045777941495816) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14093884496544902398014) (lf 120958896275516) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 2751782921) (lf 900827140340645946) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489772093634) (lf 12013699092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659625) (lf 8559955861018387841038) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (node (lf 104465350049934) (lf 1135043458626453624) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448463) (lf 16577511494) (lf 14027448463) (lf 14027448463)) (node (lf 7449976913) (lf 8707601874500905631764) (lf 7449976913) (lf 7449976913))) (node (node (lf 10404369013426501156891) (lf 711654512359882780) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 9297969753449839362088) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 8707529810309797806088) (lf 14967070875) (lf 14967070875)) (node (lf 1693419988264484920) (lf 8560280126788628873242) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1286297) (lf 1026913083346157608) (lf 1286297) (lf 1286297)) (node (lf 139100906021045) (lf 9150620998433449492552) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 6936642381429482881036) (lf 6913040483) (lf 6913040483)) (node (lf 17114800321) (lf 999913472794427460) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8560226107782356140102) (lf 1106053)) (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 990890333439754248) (lf 8523358271) (lf 8523358271)) (node (lf 107598678058756990325784612) (lf 90169349013516) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3959808045) (lf 1135012668542779456) (lf 3959808045) (lf 3959808045)) (node (lf 127557309112518) (lf 98417297096740) (lf 127557309112518) (lf 127557309112518)) (node (lf 8255299691) (lf 8560136005003482988558) (lf 8255299691) (lf 8255299691))) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417827) (lf 7084324429206577840156) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 14764925020) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 8560226080294565445652) (lf 2007219) (lf 2007219))) (node (node (lf 10537361549) (lf 1008892087766876188) (lf 10537361549) (lf 10537361549)) (node (lf 4094124059) (lf 7379508371979579588652) (lf 4094124059) (lf 4094124059)) (node (lf 8265136760400524181660) (lf 8117414143935113560072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727732019293) (lf 108862657576996) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1089541) (lf 3260687) (lf 127557308317776) (lf 1089541)) (node (lf 125905692598437) (lf 900815592314437678) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 16577036300) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 8117459182130410602508) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1216014783430647814) (lf 3342667) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315365933) (lf 1117009268907638868) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 12617441340) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 8191291195521168441358) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 8265042150715703230492) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960574963860) (lf 1071977664975962163) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566565) (lf 8191093043734633545754) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730837) (lf 837756401438113822) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 6862999539014284247086) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 114358336749576) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980549853) (lf 8781713118765142343716) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 130857453863016) (lf 11074183301)) (node (lf 6912548903) (lf 900827139937992756) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 16577052686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 8707863078881247084556) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 129753983254668) (lf 1144037459983581280) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 135804450734148) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 8781713106670514438158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893321) (lf 878304192119652376) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 9371720695450234617886) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 78074452492296) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 108861986488346) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579351) (lf 783718703467708456) (lf 14966579351) (lf 14966579351)) (node (lf 68723570745373) (lf 9298023806540972556346) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556818512) (lf 8707908112678497615880) (lf 193520556818512) (lf 193520556818512)) (node (lf 17114816703) (lf 130854501072956) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 1026922978950807610) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 999897533499818004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 7305604285601620901902) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071961176664227982) (lf 7379409283991684235292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 1044943977214443590) (lf 16040845519) (lf 16040845519)) (node (lf 909393) (lf 8117414150532183326740) (lf 909393) (lf 909393))) (node (node (lf 8043492070650799079562) (lf 878294296783290396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 7379562412976084877352) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 84671522357256) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 8707863086577828479002) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581209) (lf 1135014319756378152) (lf 1581209) (lf 1581209)) (node (lf 106115557138605) (lf 135802302988339) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 8117234002149041668108) (lf 15504023779) (lf 15504023779)) (node (lf 16980385985) (lf 14898937924) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 122059079008326) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1035935128222482476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 806225706555179020) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 7305757406889440149516) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 1342130966160048162) (lf 963880284506996808) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127557309112456) (lf 936847139790258212) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 990869989521653774) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 14899142750) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 129752305074196) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186389) (lf 1035935127148740636) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 7379535393577343860780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 936823494653018120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 114360215797796) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 8707854109065387671632) (lf 4630585349)) (node (lf 125906229502117) (lf 963865987097739310) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 1044933529236733964) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777095) (lf 114358605185036) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13892837519) (lf 3260753) (lf 13892837519) (lf 13892837519)) (node (lf 7315234853) (lf 1008923973604081750) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 1044938474622779443) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598604) (lf 120955809267726) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7895918115861830975622) (lf 105562444947520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 9371846795140289593372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134155184283796) (lf 1062971569863491678) (lf 134155184283796) (lf 134155184283796)) (node (lf 7852564533) (lf 103364428267546) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 954870333990141982) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 120955406614536) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980353213) (lf 1044938474622844988) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 8707908158857985982556) (lf 2617319431)) (node (lf 15503532199) (lf 1026919680415924276) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 846758097833058324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258185) (lf 6051198666989325418510) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (node (lf 385039) (lf 1117018065000661092) (lf 385039) (lf 385039)) (node (lf 7449731143) (lf 129754385449028) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 84672327663636) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 12416393353) (lf 12416393353)) (node (lf 1564839) (lf 7084324435803647606824) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 5682263782215928414216) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 8117504225823265783834) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 837761898996252712) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714816837451367415836) (lf 8265096213702441074752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321437) (lf 7305550241306580729868) (lf 15101321437) (lf 15101321437)) (node (lf 140204578824415) (lf 936857579513495620) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 22541666164743) (lf 3424567) (lf 22541666164743) (lf 22541666164743)) (node (lf 92919941079177) (lf 1135009370007896122) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 806234503587856410) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 8559982882616152113166) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (node (lf 385069) (lf 6346436651858344083484) (lf 385069) (lf 385069)) (node (lf 6510223439) (lf 13959618640) (lf 6510223439) (lf 6510223439)) (node (lf 860241) (lf 891794094777991188) (lf 860241) (lf 860241))) (node (node (lf 1286173) (lf 878297595318222876) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8486403086197690269736) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 8707556831907562078216) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 7305757420083579682852) (lf 8523833403) (lf 8523833403))) (node (node (lf 1335331) (lf 878300894926897196) (lf 1335331) (lf 1335331)) (node (lf 103915996946589) (lf 693629112828510216) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 6936669403027247153164) (lf 1876069) (lf 1876069)) (node (lf 1144052860462039232) (lf 999920069864292420) (lf 1144052860462039232) (lf 1144052860462039232)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 1062971565098647620) (lf 155653)) (node (lf 811043) (lf 900814492802809900) (lf 811043) (lf 811043)) (node (lf 9298023808194401697964) (lf 891811141637423112) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 57731139018789) (lf 8117261023746805940236) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9740205152083657170950) (lf 3440955) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 963877535526600768) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 12013748250) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020815994978472) (lf 90169483231246) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (node (lf 368681) (lf 8264898035527627112476) (lf 368681) (lf 368681)) (node (lf 15101206729) (lf 999913474472263760) (lf 15101206729) (lf 15101206729)) (node (lf 1007699) (lf 1062930883168206868) (lf 1007699) (lf 1007699))) (node (node (lf 51129237069837) (lf 864776899690758172) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 9150611973642008690728) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 90169080578056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 936838887815807012) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3244301) (lf 8560289158177139441734) (lf 1204363)) (node (lf 99517145063587) (lf 1144008872681259052) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 98415686483980) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 891789696731480076) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10537246853) (lf 3342661) (lf 10537246853) (lf 10537246853)) (node (lf 499757) (lf 1117002671837872200) (lf 499757) (lf 499757)) (node (lf 1486246157188972610) (lf 1044933530847346724) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1126030764565946594) (lf 7674737325460087685134) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 16577822828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 8707863083279293595668) (lf 1728691) (lf 1728691))) (node (node (lf 12684861589) (lf 1144000076588236828) (lf 12684861589) (lf 12684861589)) (node (lf 1126004373065261234) (lf 7822320301741961707564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 1062924286098440200) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599021) (lf 122056797306916) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 127558113624156) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1116999921649516590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1112473779885522958) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394310) (lf 127552744914956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171593) (lf 3408215) (lf 1171593) (lf 1171593)) (node (lf 59926403915789) (lf 1135024766928781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771277) (lf 114361222430788) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413527748780) (lf 8560280120191559106574) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1261021641035644936) (lf 878294296514854936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 466967) (lf 9150620974244193681436) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 8707493781512778776584) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 936833390257668122) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613777399830) (lf 1026927928028200990) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977629) (lf 8412580087702768582708) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 8191345235418162102280) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 8707755018878469062716) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 1144021519816441908) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 891811142442729492) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047028777) (lf 81373390077966) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 7449468943) (lf 1117019164512288870) (lf 7449468943) (lf 7449468943)) (node (lf 14027448519) (lf 1112503470458011718) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712428351662) (lf 738671707312914452) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 32437673615379) (lf 1035935126880305176) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361316282518) (lf 6862999535715749363752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8117233999950018412552) (lf 14832853147) (lf 14832853147)) (node (lf 1693419988264583272) (lf 129752707727386) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302681) (lf 954870334661230632) (lf 1302681) (lf 1302681)) (node (lf 139101174472891) (lf 9298167929425630068808) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 8707502790911056789516) (lf 15101305041) (lf 15101305041)) (node (lf 17114833121) (lf 1071965570347876420) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 114362497499206) (lf 286739)) (node (lf 1017911383462019235) (lf 963864887586111532) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808193998979228) (lf 12013600776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304280644) (lf 6936714439023520940044) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 1044928033423917192) (lf 1026927930309902400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 1044919782925033498) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255283307) (lf 7305757407988951777294) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1071971067906097203) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 8560181044298291658772) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569877) (lf 954848892238331932) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150449853405299277976) (lf 7379481350381815316524) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 8781388844198808289288) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 1062939679261229092) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3162383) (lf 8781713137456840015942) (lf 1597587)) (node (lf 125906229436579) (lf 837765197531136046) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 9395658764) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 1044912086343778316) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 3020201997) (lf 1008922877850550356) (lf 3020201997) (lf 3020201997)) (node (lf 1925325) (lf 1112497972228702268) (lf 1925325) (lf 1925325)) (node (lf 8389500973) (lf 8560181040999756775438) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447573) (lf 7379562406379015110684) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 16577839214) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 7305649328194964455450) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607389) (lf 774706006654812190) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 8191246156226359771144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 8191345250811324891172) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3244315) (lf 129757271130206) (lf 11074084997)) (node (lf 1368103) (lf 837768496066019380) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266882) (lf 9529876494) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 8560280119092047478796) (lf 1908841) (lf 1908841))) (node (node (lf 1712269) (lf 3195229) (lf 1712269) (lf 1712269)) (node (lf 130304812884109) (lf 1035951072684589152) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 974916) (lf 15906480269) (lf 15906480269)) (node (lf 8523735143) (lf 8707863079980758712334) (lf 8523735143) (lf 8523735143))) (node (node (lf 1261038683667202056) (lf 878297595049787416) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564857) (lf 7084306415907579953182) (lf 1564857) (lf 1564857)) (node (lf 1108007568553853078) (lf 6936615357632695353352) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 1062934181703090202) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095707) (lf 1144021518340046878) (lf 12819095707) (lf 12819095707)) (node (lf 33538661785629) (lf 9298167918430513791028) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 8560289124092278980616) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 122058407919676) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (node (lf 3825541157) (lf 954870335869190202) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 990873288056397844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 8707529813608332689422) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130854635823270) (lf 1144052856904466556) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966972615) (lf 990900781685899334) (lf 14966972615) (lf 14966972615)) (node (lf 909421) (lf 846758098370002964) (lf 909421) (lf 909421))) (node (node (lf 10404369013426366930962) (lf 878288799225069596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 7084387486198430908456) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 8781316786604770230280) (lf 14698569883) (lf 14698569883)) (node (lf 16712114409) (lf 8707854079378573721626) (lf 16712114409) (lf 16712114409))) (node (node (lf 12953297049) (lf 1026927928699289640) (lf 12953297049) (lf 12953297049)) (node (lf 103916399599773) (lf 9150621006130030886998) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181475939) (lf 666609715228344332) (lf 7181475939) (lf 7181475939)) (node (lf 17114603713) (lf 1044949469739221060) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707800060372300988486) (lf 1138821)) (node (lf 55528357437477) (lf 1026915282369413164) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 990866692798906376) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304034852) (lf 8117306059743079727116) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155211) (lf 3506497) (lf 1155211) (lf 1155211)) (node (lf 7181131821) (lf 1135014321366990912) (lf 7181131821) (lf 7181131821)) (node (lf 114362699792520) (lf 135800692441124) (lf 114362699792520) (lf 114362699792520)) (node (lf 909419) (lf 891790796243107854) (lf 909419) (lf 909419))) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417811) (lf 7379472334386467536924) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 16577691740) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 120956211920916) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 1008913529384468508) (lf 12684861595) (lf 12684861595)) (node (lf 4228341787) (lf 8264952087519248678956) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811344028) (lf 8560136001704948105224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732019261) (lf 8117459195324550135844) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 872488965) (lf 3293455) (lf 129756331606096) (lf 872488965)) (node (lf 125906229469349) (lf 900827139535339566) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592317) (lf 990890333708189708) (lf 4362592317) (lf 4362592317)) (node (lf 108203214782563847118569510) (lf 8191246158425383026700) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1216014783430770703) (lf 3178833) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315234829) (lf 1135023663659057236) (lf 7315234829) (lf 7315234829)) (node (lf 1925327) (lf 16577429564) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 8560226076996030562318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 8412616103305648078876) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 1071977669606621276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 8707601877799440515098) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730829) (lf 864777999202385950) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 9297969756748374245422) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 8191291192222633558024) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549821) (lf 891816085010546748) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1105927) (lf 3490079) (lf 130857722298476) (lf 1105927)) (node (lf 6912598055) (lf 954870335466537012) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 1071955127135223822) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 8781650055176219508748) (lf 7047274569) (lf 7047274569))) (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (node (lf 129754989961356) (lf 1144037463741677664) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449747535) (lf 135804584968260) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 6936669407425293664276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876937) (lf 864774700667502616) (lf 10268876937) (lf 10268876937)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 8117206978352254140424) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 8560181047596826542106) (lf 991351) (lf 991351))) (node (node (lf 12819095695) (lf 878297596123529256) (lf 12819095695) (lf 12819095695)) (node (lf 95507501207548606221221916) (lf 9298059835337991585850) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556802128) (lf 8781695088973470040072) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114718431) (lf 8560280145480326545468) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 1026927929907249210) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1044933529773604884) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 7674539167076483022862) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 1112516664597741638) (lf 14966972559) (lf 14966972559)) (node (lf 7315726417) (lf 8560136008302017871892) (lf 7315726417) (lf 7315726417))) (node (node (lf 8043618172539944263818) (lf 774704907143184412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 9298023796645367906344) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 8117261021547782684680) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 8707908122574102265882) (lf 2056315) (lf 2056315))) (node (node (lf 1843353) (lf 1144021519011135528) (lf 1843353) (lf 1843353)) (node (lf 106115557138589) (lf 806221308240166920) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (node (lf 16711950529) (lf 15570108484) (lf 16711950529) (lf 16711950529))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 127556637229126) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1116987274916986924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 1112470481216372748) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 103363488743436) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 147336437276676) (lf 3195205) (lf 147336437276676) (lf 147336437276676)) (node (lf 1342130966965370924) (lf 1008916280780783688) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 647235) (lf 11006271524) (lf 647235) (lf 647235)) (node (lf 15906726115) (lf 999877188910612494) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466515) (lf 6862999529118679597084) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 16577708126) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230805) (lf 1116978478823964700) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 8264979109117012951084) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 9127362568) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 8117504231320823922724) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 8560289163674697580624) (lf 1409392645)) (node (lf 125905692565637) (lf 1008901983371526190) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581245) (lf 1112516660705427468) (lf 1581245) (lf 1581245)) (node (lf 131407277777063) (lf 8117504218126684389388) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574514024582) (lf 3342673) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094009357) (lf 1008923977362178134) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 1044938479656304700) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 122055320911886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 702645114081869848) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1112519964743286878) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8117414153830718210074) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915351) (lf 963877533244899358) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064438813) (lf 7379535397975390371892) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612375) (lf 122054918258696) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527069) (lf 1071960072789721148) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 8781713149551467921500) (lf 4764803079)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 846775146168942612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258153) (lf 6936642382528994508814) (lf 7047258153) (lf 7047258153))) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (node (lf 909359) (lf 1135032459752079460) (lf 909359) (lf 909359)) (node (lf 5302181903) (lf 135805524607044) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983758) (lf 8117261028144852451348) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 828746454143238280) (lf 1008889888743620632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564823) (lf 7379472340983537303592) (lf 1564823) (lf 1564823)) (node (lf 6107586587) (lf 6051198663690790535176) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 8707800036183045177370) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592719) (lf 878304193193394216) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 9298167925027583557696) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321425) (lf 7674485122781442850828) (lf 15101321425) (lf 15101321425)) (node (lf 140204578824383) (lf 13288128580) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 1135014320964337722) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 846761396367941658) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 8707556835206096961550) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362461225) (lf 6420223628153316507676) (lf 4362461225) (lf 4362461225)) (node (lf 6510223433) (lf 16577593424) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 936830091722784788) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 15944730714125) (lf 810733704162213916) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 9150485872852442087464) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 8781343808202534502408) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266875) (lf 103365099356196) (lf 8255266875) (lf 8255266875))) (node (node (lf 2617548835) (lf 837764098019508268) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 1112473779482869768) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162520133) (lf 693631312992616460) (lf 59930162520133) (lf 59930162520133)) (node (lf 139654889996480) (lf 1044956066809086020) (lf 139654889996480) (lf 139654889996480)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 1062977062656868420) (lf 286725)) (node (lf 11208532131) (lf 900827139401121836) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 936847137911209992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328745918533) (lf 8191048000041778364428) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152083657170948) (lf 3178813) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 1008911878976176192) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 10335739930) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8117306060842591354894) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (node (lf 532525) (lf 8412471988117571960860) (lf 532525) (lf 532525)) (node (lf 1008921229322191048) (lf 1044949474772582480) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 1071938082557165588) (lf 811091) (lf 811091))) (node (node (lf 51131384569883) (lf 878307490923020316) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 9150620980841263448104) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 8117306057544056471560) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 11006410788) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335435) (lf 3260685) (lf 8707863110767084290118) (lf 1335435)) (node (lf 125905424130211) (lf 1144021519279570988) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 891811141905858572) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 936825693676273676) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11611119757) (lf 3162439) (lf 11611119757) (lf 11611119757)) (node (lf 368653) (lf 1135017070347386952) (lf 368653) (lf 368653)) (node (lf 1695949) (lf 1071955128611618852) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 15972810803) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056518695862450) (lf 8781713109969049321492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345237) (lf 1144021518205829148) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150620029082) (lf 8486403088396713525292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938719) (lf 1071931485487398920) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599005) (lf 127554355527716) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 129757136912476) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 1135002772938129454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1112479277443743758) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 129751768203276) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1712271) (lf 3424599) (lf 1712271) (lf 1712271)) (node (lf 103915460010125) (lf 1144031966183538774) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513101) (lf 114357195898948) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 8707854072781503954958) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683667218452) (lf 774702708119928856) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 516119) (lf 9298275991627431346204) (lf 516119) (lf 516119)) (node (lf 1108007568553951430) (lf 8781280757807751200776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 10335322138) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 8560280116893024223240) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 8781541995173441486908) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 864793392365174842) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 936847138716516372) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 8117234003248553295886) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 1135033563021803622) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 13289021510) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 7674584206371291693076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404224882845128286226) (lf 1116999920173121560) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 8191020976244990836744) (lf 14967070931) (lf 14967070931)) (node (lf 1693419988264583224) (lf 130852219371546) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1581215) (lf 963877533915988008) (lf 1581215) (lf 1581215)) (node (lf 103916399665325) (lf 8486529204579442917448) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843421) (lf 8781289767206029213708) (lf 1843421) (lf 1843421)) (node (lf 17114833089) (lf 13959299140) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 8117504250012521594950) (lf 548899)) (node (lf 1351717) (lf 963877534184423468) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 16577003528) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 738667309266403340) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13490135177) (lf 3375425) (lf 13490135177) (lf 13490135177)) (node (lf 1044936279962468488) (lf 1035935129564659776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1071941381091909658) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 103363622961166) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 6641602571436743295004) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 14764703795) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 114359142055956) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569869) (lf 954870333855924252) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 6862999537914772619308) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 846751501300236296) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 1071946878650187812) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597603) (lf 3211535) (lf 120960238452816) (lf 1597603)) (node (lf 99517413531813) (lf 864786795295408174) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455))) (node (node (lf 1215997190170861574) (lf 3162443) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315234853) (lf 1026937276360065108) (lf 7315234853) (lf 7315234853)) (node (lf 1679499) (lf 12616958003) (lf 1679499) (lf 1679499)) (node (lf 13429788191944845590572) (lf 114358739402766) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 9298023790048298139676) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 1044956071842349148) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 7674584209669826576410) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386137229) (lf 878296495940796446) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 9371909854331165917228) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 8560181037701221892104) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 8707854084876131860516) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 130856782774366) (lf 10000375941)) (node (lf 3154452519) (lf 878304193998700596) (lf 3154452519) (lf 3154452519)) (node (lf 11953868501719538221060) (lf 12013649934) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274597) (lf 8707854071681992327180) (lf 7047274597) (lf 7047274597))) (node (node (lf 1712265) (lf 3244381) (lf 1712265) (lf 1712265)) (node (lf 103365704188044) (lf 1117015865977405536) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 2023492) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8707908115977032499214) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 10268893333) (lf 10268893333)) (node (lf 1515687) (lf 7895981169550786134046) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 639585918440816648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1071941381092048922) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966579355) (lf 774711504212951080) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 8265006138411358617658) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 8707863076682223829000) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816751) (lf 127555966140476) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 2751766537) (lf 1008908580441292858) (lf 2751766537) (lf 2751766537)) (node (lf 8486430125394151096454) (lf 990890334245060628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 8781316789903305113614) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 130853629116558) (lf 6346382606463792283672) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040714439) (lf 1112510067527876678) (lf 16040714439) (lf 16040714439)) (node (lf 7449944145) (lf 7305757411287486660628) (lf 7449944145) (lf 7449944145))) (node (node (lf 10404369013426501148690) (lf 756690508633669660) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543145) (lf 7379535391378320605224) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 693629113969360904) (lf 16846119067) (lf 16846119067)) (node (lf 136905641238713) (lf 8781641055673546145818) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581213) (lf 1035935127954047016) (lf 1581213) (lf 1581213)) (node (lf 139100906021037) (lf 9150621013826612281444) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806307) (lf 7674512144379207122956) (lf 6778806307) (lf 6778806307)) (node (lf 16980582625) (lf 1071971067906097220) (lf 16980582625) (lf 16980582625))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8781587036667273412678) (lf 1204357)) (node (lf 55528894308389) (lf 1026927928967725100) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 1062924286098300936) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 8707601870102859120652) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1171595) (lf 3522881) (lf 1171595) (lf 1171595)) (node (lf 7181131811) (lf 1144021520621748288) (lf 7181131811) (lf 7181131811)) (node (lf 1044949476249747592) (lf 891811143516471332) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 876643) (lf 936826793187901454) (lf 876643) (lf 876643))) (node (node (lf 7822230220957885309074) (lf 3424633) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 14898937907) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 122055723565076) (lf 2023635) (lf 2023635))) (node (node (lf 14832345243) (lf 1026906486276390940) (lf 14832345243) (lf 14832345243)) (node (lf 8254906427) (lf 9297969755648862617644) (lf 8254906427) (lf 8254906427)) (node (lf 9298167940976811278492) (lf 8781496930589865377800) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366077) (lf 8191246171619522560036) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 130855843250256) (lf 1409359877)) (node (lf 125905424130181) (lf 954858787842981934) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702584) (lf 1112510063635562508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 131407277777123) (lf 8560181039900245147660) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11745222791) (lf 3211601) (lf 11745222791) (lf 11745222791)) (node (lf 4094009381) (lf 1135023667417153620) (lf 4094009381) (lf 4094009381)) (node (lf 1695883) (lf 990895278289027123) (lf 1695883) (lf 1695883)) (node (lf 130307497500845) (lf 8707800029585975410702) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 134702322458773) (lf 9150485866255372320796) (lf 134702322458773) (lf 134702322458773)) (node (lf 134154714497172) (lf 1044957166320730163) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566517) (lf 846761396904886298) (lf 8389566517) (lf 8389566517))) (node (node (lf 8117414155484147122316) (lf 878307491057238046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 8560226073697495678984) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980484317) (lf 12617023548) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 8560289170271767347292) (lf 1006706695)) (node (lf 11342766243) (lf 963877534721294388) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 806229005626982420) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274537) (lf 8707908114877520871436) (lf 7047274537) (lf 7047274537))) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (node (lf 1062952877763625100) (lf 1035953271707844708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 127555362160708) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452495) (lf 693635711039127572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416393365) (lf 878307490654584856) (lf 12416393365) (lf 12416393365)) (node (lf 1466535) (lf 6641602578033813061672) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 8559928836122088685576) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8707755000186771390490) (lf 1040503) (lf 1040503))) (node (node (lf 14966579343) (lf 810740296400142376) (lf 14966579343) (lf 14966579343)) (node (lf 95509714830349899919687724) (lf 9298167921729048674362) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025212113) (lf 8781713103371979554824) (lf 123710025212113) (lf 123710025212113)) (node (lf 17114718399) (lf 8707854098070271393852) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 1035935129162006586) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453701) (lf 1071938082557026324) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 84671925010446) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154485289) (lf 8264852999531353325596) (lf 3154485289) (lf 3154485289)) (node (lf 16040714383) (lf 13959299123) (lf 16040714383) (lf 16040714383)) (node (lf 893033) (lf 8707709960891962720276) (lf 893033) (lf 893033))) (node (node (lf 8043618171440365453450) (lf 878296495806578716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 7822320299542938452008) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 8191047997842755108872) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 8781713113267584204826) (lf 8523849851) (lf 8523849851))) (node (node (lf 1843393) (lf 783720902490964012) (lf 1843393) (lf 1843393)) (node (lf 139101174472885) (lf 806225706286743560) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772442787) (lf 8559955859918876213260) (lf 15772442787) (lf 15772442787)) (node (lf 139654890193120) (lf 15838576708) (lf 139654890193120) (lf 139654890193120))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 129755660517446) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1116999921515298860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 806234502648332300) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 8117414146134136815628) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 147337511018500) (lf 3227973) (lf 147337511018500) (lf 147337511018500)) (node (lf 1342130966965354530) (lf 1026930679290298440) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745551) (lf 12013830180) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 1044913185855406094) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 15570722920) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 8560280123490093989908) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 9297996777246626889772) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034775) (lf 990866690986770440) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675216444) (lf 8191291207615796346916) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 8781650092559614853200) (lf 2483134469)) (node (lf 125906229436549) (lf 1026916381881040942) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581241) (lf 1071955127001006092) (lf 1581241) (lf 1581241)) (node (lf 128108608413863) (lf 8560226075896518934540) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722761) (lf 3391829) (lf 9597722761) (lf 9597722761)) (node (lf 7315365933) (lf 1026938375871692886) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 1071960072789655603) (lf 1794187) (lf 1794187)) (node (lf 1067481769849749676) (lf 127552879132686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13745439023113) (lf 878287699444989976) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 9371909845535072895004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 7674476113383164837896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 8560136011600552755226) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870927) (lf 1008893187278503966) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 8264979113515059462196) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 127552476479496) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 108864268189756) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 8707908159957497610334) (lf 1543626759)) (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 1112492471986126868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 666610814739972110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468943) (lf 1135032463510175844) (lf 7449468943) (lf 7449468943)) (node (lf 7449862223) (lf 130853897093188) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 8559982885914686996500) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 7822194198753371848744) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 666607516205088776) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 120956614574106) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 864783496760524840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 8265096218100487585864) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321425) (lf 78074720927756) (lf 15101321425) (lf 15101321425)) (node (lf 140203773386943) (lf 990900775847247940) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740061028098481635332) (lf 3522871) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 1144021520219095098) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 936833390257528858) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 8781343811501069385742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 385065) (lf 6862945485923151052828) (lf 385065) (lf 385065)) (node (lf 1513262256791076936) (lf 990906279244038224) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 9932668948) (lf 1007733) (lf 1007733))) (node (node (lf 33537051025429) (lf 878300893853155356) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 9298059825442386935848) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 738665110243147784) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 8117414159328276348964) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 878304193461829676) (lf 303139) (lf 303139)) (node (lf 139100905971869) (lf 738665109102297096) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520101) (lf 7305604284502109274124) (lf 59930162520101) (lf 59930162520101)) (node (lf 139654621561024) (lf 1062970465587003460) (lf 139654621561024) (lf 139654621561024)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 1071984262045827140) (lf 155655)) (node (lf 15235063971) (lf 954857688331354156) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 1112503466297262088) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162274341) (lf 8559982881516640485388) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13490004103) (lf 3277117) (lf 13490004103) (lf 13490004103)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 16577151002) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 8707601871202370748430) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (node (lf 532521) (lf 8486258964412544385052) (lf 532521) (lf 532521)) (node (lf 5839167571) (lf 1112516665268830288) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 7674737328758622568468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537050976269) (lf 900805696709787676) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622825) (lf 6641611587432091074604) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8191093033839028895752) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 990882084149559332) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597579) (lf 3293453) (lf 8781650087062056714310) (lf 1597579)) (node (lf 99517413499043) (lf 810743599766863918) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 1112497969007476748) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 9395798028) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13758734477) (lf 3211591) (lf 13758734477) (lf 13758734477)) (node (lf 892973) (lf 1144024269602144328) (lf 892973) (lf 892973)) (node (lf 1679555) (lf 103366106054716) (lf 1679555) (lf 1679555)) (node (lf 8389501029) (lf 8117459183229922230286) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 7379535384781250838556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 15973376110) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 6936714446720102334490) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 756691608145297438) (lf 12684861581) (lf 12684861581)) (node (lf 1126003273486450842) (lf 9150485875051465343020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 7674737322161552801800) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598973) (lf 129753378816036) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 130856648556636) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1135014320159031342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 891811142040076302) (lf 1859779) (lf 1859779)) (node (lf 9076843046387410583718) (lf 130851279847436) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155209) (lf 3473751) (lf 1155209) (lf 1155209)) (node (lf 130304812884133) (lf 1026943869671735392) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 135803645329476) (lf 15906611405) (lf 15906611405)) (node (lf 7449960551) (lf 8781641049076476379150) (lf 7449960551) (lf 7449960551))) (node (node (lf 10330428896601853558792) (lf 878296495538143256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123072213014) (lf 6420223629252828135454) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 5460875831733246869512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 990876586591420442) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671579287) (lf 1135014319085289502) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311917) (lf 7822320306140008218676) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 8707854069482969071624) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14093884496544902529086) (lf 114361826410556) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 878307492936286266) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 9932529684) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659657) (lf 8191020979543525720078) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 1144040762276560998) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 13288529990) (lf 16040730831) (lf 16040730831)) (node (lf 7449976937) (lf 90169885884436) (lf 7449976937) (lf 7449976937))) (node (node (lf 10404368998033204142098) (lf 1135014318682636312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 7379508369780556333096) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 8559955857719852957704) (lf 16846151899) (lf 16846151899)) (node (lf 13872496543863466164280) (lf 8191345245313766752282) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1843359) (lf 1008913530189774888) (lf 1843359) (lf 1843359)) (node (lf 103916399665309) (lf 9150611991234194735176) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843409) (lf 5682263784414951669772) (lf 1843409) (lf 1843409)) (node (lf 17114800353) (lf 990906273405468740) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 8191291226307494019142) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 1008900883859898412) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 990866690986631176) (lf 4362592287) (lf 4362592287)) (node (lf 107598382910851810972958756) (lf 7674584201973245181964) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13490266249) (lf 3408193) (lf 13490266249) (lf 13490266249)) (node (lf 1044936279962452104) (lf 1116999922857476160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035209) (lf 846775147242684452) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960547) (lf 8117414147233648443406) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 6862963500321660567580) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 14765416540) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 8117504222524730900500) (lf 2007251) (lf 2007251))) (node (node (lf 10537361557) (lf 963877533110681628) (lf 10537361557) (lf 10537361557)) (node (lf 67624193466427) (lf 7084360466799689891884) (lf 67624193466427) (lf 67624193466427)) (node (lf 9298167940976811344076) (lf 103363220307976) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072701) (lf 7674737337554715590692) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 122059750096976) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 878307492130979886) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588751483038) (lf 9396215820) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029942616135) (lf 108861046964236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1216014782356905990) (lf 3195211) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094009357) (lf 1035944475614822484) (lf 4094009357) (lf 4094009357)) (node (lf 1695939) (lf 12617932860) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 8117504219226196017166) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025317) (lf 7822320292945868685340) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184283858) (lf 1044956067815817308) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572181645) (lf 783713205909569566) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 9371954890327439704108) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658223678075989245982) (lf 8707754990291166740488) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16980549869) (lf 8781641061171104284708) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074117765) (lf 3326235) (lf 129757942218856) (lf 11074117765)) (node (lf 2751782919) (lf 878307492533633076) (lf 2751782919) (lf 2751782919)) (node (lf 11953940559313576148996) (lf 9530433550) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498665) (lf 8560289126291302236172) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 114358739894408) (lf 3277149) (lf 114358739894408) (lf 114358739894408)) (node (lf 129754989961380) (lf 1135030264486920288) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436465223) (lf 120958292295748) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 8781695092272004923406) (lf 8523735087) (lf 8523735087))) (node (node (lf 84122774184073) (lf 837753102903230488) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 8264916051025648255006) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 7674485120582419595272) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 7674737332057157451802) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546511) (lf 878296496611885096) (lf 10671546511) (lf 10671546511)) (node (lf 68723570810909) (lf 8412580091001303466042) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556818524) (lf 8781650052977196253192) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114816735) (lf 129754989428796) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 13355835527) (lf 13355835527)) (node (lf 7046766629) (lf 1008913531397734458) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1112510064172433428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 6936669404126758780942) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (node (lf 130854635823246) (lf 6346391615862070296604) (lf 130854635823246) (lf 130854635823246)) (node (lf 13893165199) (lf 1112511167039520838) (lf 13893165199) (lf 13893165199)) (node (lf 909417) (lf 103364025614356) (lf 909417) (lf 909417))) (node (node (lf 6862900449933387776138) (lf 756690503801831452) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 9297996775047603634216) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 7674539163777948139528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 8560289133987883630618) (lf 16712016057) (lf 16712016057))) (node (node (lf 1843357) (lf 1116999921246863400) (lf 1843357) (lf 1843357)) (node (lf 139100906021021) (lf 135800021213210) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181492323) (lf 81373255860236) (lf 7181492323) (lf 7181492323)) (node (lf 16980582593) (lf 14764703812) (lf 16980582593) (lf 16980582593))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 120959567364166) (lf 1335429)) (node (lf 55528894341157) (lf 1035922481624170540) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 1062924286836965384) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425509) (lf 846753700323491852) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1269899) (lf 3547567) (lf 1269899) (lf 1269899)) (node (lf 1342104577880981538) (lf 954873085252239432) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127556839325832) (lf 1112497970618089508) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 9530015758) (lf 1007723) (lf 1007723))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 14899634270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 127553281785876) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 1026927927893983260) (lf 86322065875085) (lf 86322065875085)) (node (lf 8254873627) (lf 7084387488397454164012) (lf 8254873627) (lf 8254873627)) (node (lf 9298154428528259072156) (lf 891787497708224520) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 8707755005684329529380) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3490067) (lf 8560280156475442823248) (lf 2483101701)) (node (lf 99517413499013) (lf 954870335063883822) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 1112511163147206668) (lf 1581247) (lf 1581247)) (node (lf 128108608643271) (lf 8707754992490189996044) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11745353871) (lf 3244369) (lf 11745353871) (lf 11745353871)) (node (lf 3020201997) (lf 1144030866671910996) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 1112510066856788028) (lf 1794243) (lf 1794243)) (node (lf 139104127393965) (lf 8781587005880947834894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 94567328669740) (lf 14429642887) (lf 14429642887)) (node (lf 6936804533563976614036) (lf 9298059818845317169180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 1044957167327445086) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 7305757414586021543962) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 9298023799943902789678) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862863) (lf 8707800026287440527368) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980484285) (lf 990895278289092668) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 8707863122861712195676) (lf 1543577607)) (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 806234503185203220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032805) (lf 8781695091172493295628) (lf 8121032805) (lf 8121032805))) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 1117018061242564708) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 135805256138820) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 7674539170375017906196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466519) (lf 6862963506918730334248) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 8707502788712033533960) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 114359544709146) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 878300894658461736) (lf 14966841503) (lf 14966841503)) (node (lf 95509714830349899919622172) (lf 7822320312737077985344) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 6936615359831718608908) (lf 15101321437) (lf 15101321437)) (node (lf 17114587327) (lf 8781641074365243818044) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 1116999922454822970) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 738675004706947098) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 8117261024846317568014) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3539303) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362461229) (lf 9371657643955939688476) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 13960110160) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 8781496937186935144468) (lf 893009) (lf 893009))) (node (node (lf 8043618172539877081226) (lf 783712106397941788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 8412616109902717845544) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 8559982879317617229832) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 846766894463025188) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880251736216) (lf 878297596391964716) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115557073053) (lf 666607519627640840) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 8781316788803793485836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 139654890193088) (lf 15972810820) (lf 139654890193088) (lf 139654890193088))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 130855172161606) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1135001673426501676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 846775145632071692) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 8560136003903971360780) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 147337511141389) (lf 3260741) (lf 147337511141389) (lf 147337511141389)) (node (lf 1417261) (lf 1035937878545055816) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 11006828580) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 1062927584633323534) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 33538661720085) (lf 7379508363183486566428) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 16577790056) (lf 64327672045637) (lf 64327672045637)) (node (lf 1859795) (lf 8707854076080038838292) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730843) (lf 1134992877333479452) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528610971) (lf 7379562415175108132908) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701911) (lf 999873890375729160) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050138345532) (lf 8781587017975575740452) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 8781695128555888640080) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 1026927929101942830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1112519959240359948) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 120955675049996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171597) (lf 3490133) (lf 1171597) (lf 1171597)) (node (lf 7315234829) (lf 1035945575126450262) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 135802974158916) (lf 1925259) (lf 1925259)) (node (lf 1135037413930401964) (lf 129751902421006) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31337759285257) (lf 711652313336627224) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 9371954881531346681884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 76974940848136) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 8781496940485470027802) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1008913529518686238) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 9297996781644673400884) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 129751499767816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 8117459208518689669180) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 11745419399) (lf 1116999922052169780) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 98416223354900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 7305577264003856629774) (lf 8121032777) (lf 8121032777))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 3154436111) (lf 1144039659006836836) (lf 3154436111) (lf 3154436111)) (node (lf 6375989263) (lf 135805658841156) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 8707556838504631844884) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 32437673631771) (lf 1026904287253135384) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 6862972514117985091624) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 7674512142180183867400) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 122056126218266) (lf 2023655) (lf 2023655))) (node (node (lf 1302685) (lf 878307491728326696) (lf 1302685) (lf 1302685)) (node (lf 106115557187757) (lf 9150539933640156676168) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843423) (lf 8117206980551277395980) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 999907975236206660) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205143286557491204) (lf 3359035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 900827140743299136) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 936847139119169562) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 7305649321597894688782) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532527) (lf 7084306414808068325404) (lf 532527) (lf 532527)) (node (lf 14027448521) (lf 999913472794427443) (lf 14027448521) (lf 14027448521)) (node (lf 958563) (lf 990873288056537108) (lf 958563) (lf 958563))) (node (node (lf 51129237069845) (lf 837755301926486044) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 8265096200508301541416) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 7305649318299359805448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019))) (node (node (lf 6644080675) (lf 864785695783780396) (lf 6644080675) (lf 6644080675)) (node (lf 139100905906333) (lf 98415418048520) (lf 139100905906333) (lf 139100905906333)) (node (lf 55531981545509) (lf 7674539165976971395084) (lf 55531981545509) (lf 55531981545509)) (node (lf 138555109933248) (lf 1071977664975962180) (lf 138555109933248) (lf 138555109933248)))))))
set_option maxRecDepth 524288 in
private def p38028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46fc71d8185031637fc8bd8deca37f05e40c08187031a46fa8e4c16b00160a728e3c50b0e49471613b90c8920b241438351c3809a065c0708118a3830e446b751bf9eb245ec78751bd803e090a8ddc31d023124ce499885391c6214a8dcc4d7205d46de01f8601216d021628c8596810702140008082a36b1d4439251358ec244d22a4c761026a15228d9c0ff1073243c41c51b181aa05aa423c847123e2262462c917118946be12b82ea87470c5c1d151ad87120d8a8a6c55d229946ae350869f0e4946a60ea916ea34f404c3cb900ca34b459c1b1876f0ffd468e122832d06c54686813901509ba403a813c4d309a2409a8c7c2bd231e032c809519f805613028cec13b022545be2ef916ea3371f4c370519992d607944c251978e7a1f0a8cac7830745464e223872490bb0e448c483d710ba247c4425191863a087a8c4c49f2311221e47e8886a31f0af415d8e369053222c414518d8302027a465c9211195462e3b08548a3130e4414d51878aba17128c1c55d0fa6460a8c2c55d2307175c2e2518185460a9c7e1517f812e45f607090e2a2f703842b48170a2f300cc04e51778ec21d742df517586aa1c8432251738136207c410891f1242211c40c8167000e02023b6c76d0e4945c60198080909b23f4426516f8fa617128b6c7a70f661c928b5c2e90dc945a625584a50c721b6a8b3c437087a0d8a8b2c4a7095a458e18d8319005d45861368218a2bf074c838486991b221a2899c1d50b8111be01f913284ab110c83b836308da11bc12a84b509d600bc2898546a2bb0a140ab809083a7073c0e9836291f7094483145c791b223ea2e1c5c70962170a8adc4b3097617028acc1310a8d455e1c3828c8a6706ac0d18532a2ab07f483e515380fe20ae415891f102d454633a86b8a29f0d3c1a581dca29b17642ca48b19162128a8a5c89b1169452601f9147813a451627e8829111622ea8a1c09510d5444e04e88230102206e487881a925b444c49650d1804e0094009801b096a04b48684399861e057c1cc49c9861e0e624d8c40d082226c443989c8a2832234497c92f125944fe2ac81bf02cd44f606a8166a27720b444dc921113544e60b39137a106207a899d133013544d609a850b0a9144ce22691319052222c451512f9152243c417512d91a6247c4594895912a225c495486d922e21b2895c0f7064921fe497887ea25310a4174512783063b52892c09707d24382891c2590c8d21ae20f911c901f203c4358324a2431854392511fa20e0c9288ec25705d10bce12b82f2a23710ac36f51198ea61cb483c87671183444c460453983860d1c29c8850a21f06347794e038316380a439c427221d204e4098872864b0c3419248bd924e22f288bd10b028d445618a83f506f21d2419d5113925e2442888c5b91085443e04b83170f0e0ea2886c24505992ae64488915922e24524dec123023e2ae487789bca217204448d433f862a0cfa1d0c097062e0e82884c31506f20cea883d0f9122543be21690eea20b3b4c0c18ef0a207204c44a50f5a1ea0522420c91710810e8620e83a0a1df025c04a813521dd23d6463890111e9240e41e8144902b20544818706a2030bbc41e50ffa1f220fa87ec5f10c8d43ee44790f9924e21aa43ac81510ea0d1a477c92f11dd43de0a29097868e425c41e50f59082245c44848ff920223fa38ec71d06c543ce3a6833ca1e311d4601484382720d8a319c7590d9a115431948119022210a877c5bd03b941d618b9074a1db0c5c3ae87870e490ce618a8338867b0c5419e50eb81260094009824504860fec16950758f0e41d2177c92f11810bb6176835905dd43a6096815aa1cf0814132483b91fa20ea872c50b0a69438e2b18170866f0c5419b50e1862e1e0c1d350df86e20dac5b250dd8eb61cfc86950db862e0e82866c75b21b518ae3ad90cc8c4b1894386862aa1b70e1c3a08770a1b31d2c31150d7870a0a3286ac7d50ff923e647c889d921e227229cc91710f111b6221846c8a6314c43878538851f1c2c38d852e82530e1418d812920ed0a2e145834d051d434e1c38770a1a304ac09485c1097a00ba867c10d0a6943361c48770a19720844908866a19311fc85250c7923e2172862c43f0c0200e422750c3904a430647e88cea17f10fc3038045089d42f601b8273010120364068860a1771a6426050b982a6044285bc44f1013202444e50b59142216e46c885aa167159439250b18d321af2857c0b120fe0a6242fc92110bd42b616e80b0a15702c483fd07f10bd42a62b484c0a0fb00f483e809c9007429c26d8817100620ac16c9092a14f01141368479214b016c04050a3903e200c42e90a18d260b6c14c509f870e0a1a84ec53d0e0e230c84dc9271209202640488230139229648f88a4a133215c4908818a12f24bc43a509590ba247c40f509380c202c2848c82d0161423e058908d893e0a62845c0b12113207c843c91f105542160a88362a107247c4235081909241fe490882ca0fb086c4118859921e21621a2c343068a10d283dc89311c3238c47050798a0e14f283bc75f04b20d8a83ac427075141ce2138787074941c627a80baa0df089411a802ea0db1d7436b906b84c21922834c64d0cb62e12833c0a505a941961b2830d042e0f041914beb8eae1d645f550638bd218c2830c221045e00ba3b1c7530ec5) (ReplayFast.packedGroup 6 0x49668439232a4af148407e525588ee4922929c821014149463d78724a49f131c926c7b50d712bbe413881f101a421c577524b801202c2924c603089d491e290844ca48b48cc921c82d1042027a920c5110b76151a91fc78f0d7148f640f80a0a477422405052398ffe1ff43be87dea46f077c05d5235884e1e1c3ef51218c36448243cc60d11da21e2919c2d921254236846916ea463129425986bca45f142c2a351f589c247d2916c5f90d7948ae13b8485010248a68be844ca10b155c0b5415982b24212913c54302714896414809aa447180c242844ea44300fc23c8b17243f084c227521d914a205a904d2092425486e3e99168a43324243e991f2a42f203414c52158fa616fa909c0d502fe059a908c2d7053104ce0978133005d483e84380aea41b213441880aea417072c0ba83a311d61c6c38585350b2d482642391cca40f07f414c52058c7211a2901c8990aae21da854c4f121514806034802ea3ff12ec484509185b2424442f868d05b2128c0068298a3fb45f422751fb86fa0ce2855c2d9215644e28fcc479089947de14c8863116147d602a90aca3e712ec36d5175840e45d28f8c8e911e147be32c865b010147b60c791a8a3d70b8c14c51e9912210d28f3c81f013d117e37285c30c5a14ec22f51e58aa222c28f1c205005d05a62ab8168a3c3062401d80a0a3bf063c8ae51db8ad224228e6c52108a146e63e987faa30301448c051b78aae46c28d4c0e102e1469e019809aa34313b431c86dea3371564490519780aa02ba8cac2bf22f1463e0a6815506c5460e276846aa2eb185c31a85f6a2df0154058515f89de01bc05d515d81c2044a89cc68d22670b6414d50cf8506024285bc787084e0e8a845c2dd212541e60df913f000e02ba831c0290221409e31c846ca04b01548454aef8162002414c4927812a457a492c03f216d248601d9138923f10fc8db46338ca618ca48bc43f2049243e27a91cc921b01248ae490b89e2466a484c4f122dd241e27a91a891f71d5c47d49058e9e433a3e4c75720c518c63ab8630889b10fc2264451887e1142225c43f0895113e21f844e8a7b1d6429e47658eb241e23a9c7530ec91da63a987688ecf1d4c3b347558eaa1f223e5c7550f951f1e3aa87c688bf110422f44578882115a22ec44108b9116e220845a86470c341914327861a0c9a22cc44108b124060c7913291d70c5c8ca48e395de133c813489789e2460a42ac89710a9211644b884490f7245c43d4837922e20da445c91711d5218e4458862909f222c4274835911620d2251c9210945003e490800e90af248442b40dd91c6037245fc8e3117d23b648088ec91d3249c48248d9924e2492469c92711d122064938880911323644444807921e201a454c90f115121de48f88769003247c40048af923e234a383c90d0e0d22b6485870690f7241c383487992121c1a251c8af094521de45684a2868f21ec1a3483790f20d1a402c877068d037641b80dc801f2014007480b9016003a403c807001d2006400800ea127136c84951238ebe448a8acc51322b143f63af90fca1c7025c87150df86ea437a869c75b21a505ce04b817282df025c0b74175812e05d20bbc09702ed431624290c488e3110c2384469888611a2838c09520e102ee04a80ba87530c5c1d443a7862e0e9a3efc75d0fbd05c604b81708a2f111428b40a9812602a23b8c75b0ee103ae18d80ea86770c5419d46478ebe191a835c75f20d519263af86488c871d7c32150658e724192322c75f0c8911ae221846a8bef111c2fb420b8632082a2a2c7610a8915363b0854c8a8f1d842a3454b8ec2152a38bc71722e926c620789b0a1bb19cc86e4beb8ea62faa47ec5190b21235e47e88d6a27305ec06a9139014146061b18155065a04428bec89b103145ee27684c095db15845765133812a45f284dc4a50962164281ec4f30aba1764899502b80a2090a812c03f0586181c85b406780ca019a7e1c62d0cf9019e0338362903b222c40e4b1780b645c2269c4d3162e3f1a5cdc3470e0e426c43b4b17899e1bdc7e1424985020d8a120c249002e09023e1c7450f852bb62af872489a7134c57691b909a62bb48054aefa342135c26c903c95db133c26886f7204924ce8d586da90fb0a141b14861868e225c43e44d3817e0754815859b0156025426685df173645ec26984d923b61f4c8b782a3097615a42b382d3239a436c42e81ed03e22bbc58b8aed161e047c20a8755126521763fd91970ff9134e04a81d522f613348c784d31c5a469c3e9916f013e15a442e88271e9e0bfc46c886123112e6e2ef80bf03aa133426786f709f24604269916f097615a416991cd21b62e6a424c9211091477634186810be219225b7c2fd16dd217626684bb0ad21b847a782d710b940ae266855d235240aa8edc4d9206947663b587fea3af124c33e51d580960a0c1244b9b9eaa0e445cd502b89a61364267903489a7475480984d32055475637586f72029474e40c8821924220828e8c2310515473e22284c0a0e700cc8e24f67862e41ca24dc043093a126c2908583089a233e46788fd113d39262ae859092671f2c49981c49c0b3d9c72481851c093d9e0c0818d1ecd45f60e4917ca2e700cc8b951cd8faa0b9c37051cb939e280417d89f6874b0c5c1d251bf8e4a46ac22384c091e7245c479517b82f2)) (q (ReplayFast.packedGroup 6 0x197c3318b84a80300fc404844ca7ff12ec25893fd8ebe1d7436d53fb88f611dc7f253f9806e4fde02a8080a7eb01c423653f380a204429f8c0df022148ae01c922a924b10fc4924075896e12f41ab807522c54fbe89d9092a7db11f46de53eb8cd61dc29f4c0d502fa4f929f3d08721254f9695b913fa10244fa998c051022a044c18a9330a7c7120423d8fdaa7c3197c331865917054f7e0338090a7bb4f7432d866117cd4f765bd865716ed4f6e40f809ca7b3139c282520fa41e207a9ebc1b70b814f560d193d3887607da9e8c1830aae059a9e7c18927624f36861857ea797226c92353c98aa2134425153c79046208444e88b5089a13f428c85cb0b251666030845a8b27164c2548598a78b43042c253c3832a438a9e0c06108b14efe2b481cd0b814ef68db80ff0772160a909c55724254eee4678582a417482c0b853b980aa45bc17a9170a76f22cc27e53b5854a0a5a419c8271066027400080aea7671a3414e53b18076062404d53af80b611629d6c183275700fc04d53a98cee434a361c72b0ec51aee35d84ab0d854e9e23a84791b614e961308644a7470d7c32353a18292174442288e4a73f15a40b9425b805e458c12d8362a73b047c0a4477f8efe1e04260441988321f1a9cdc2db05354e662468069204d4e5e23a84fca72b13240d48590a7271ff43fd873d21a54e463bc89c8874b10741d2538f8e6615ec3ce538d8eea1f1a9c5c73306de0f1489553898e5a05148858752a70f104421a5385881e10d29c1c7090e2a14d29c0c11f26ff03dc0a2512da25a16a255cc3710ea62ae421a537d8d321afa9bdc4c50a094cd60df8559266a02ba9bcc55d09e21302161c2c301394dde21687dea63747c431848c591e6231431887050a7946a602d85512635109621291a8a6eb12ec35e5373832a4dc62b18590a6df12ec2c8536d8bae48529b5c04d035e02a29b4c569032e46a29b3d35109f94d962b18174a42b13c490a5363a41e205a9b0c18f039a46a29afc75b0cf54a8e2b492a2a6bb201c411535b8f6a17942ca84bb0d714d6679c817b1ddd4d5e84491f4a6ab07f40075353a41e22ca45dc83511754d4640e88baa69f1f4c2e150c9a192116a9a3c4cf268d45561559154823705e408d534d84e60aac83e534b8f6a163a10dc1fd04354d2645488b6a68f016c04d881f1046229440d845b0caa2c5a9a2c55709454d0e01d809ca193193c8644865a10e21929a0c63d06c54cfe843931ca67b0074048533b854e136c85553399136113299bc6990dc14cd641a88b0817312c405c91a8a6331d3498c533384fe09e4830933181be0d8a997c44f1142228c42d881d04364cb60048080a64b11e401c9324a6571e0c1d25329a16a086a948c4d925214c9e40e8080a64b429c30391fca64717c4392532190c2247298fc0450c0e114298ec06109b602ba8cec039089a467403f531b8aaa154c01c847908b201fc091931aa33b14648ce531b889a113c22c845b0a3e17a484e531984720ce298bc7d30db54c5616c8296a6271a3414c52d582ea4b540b8531185060912856c4e121594c3e1b58766a61b16542c887470efe1c92985c8e1115945f68be9246884b10940ba52478086491a984c8d90f354c1e09a854a90fb09f443e530589ba21da981c37d06754c0695580a0a5ff15b421183a2a5fb112454552fb85ca0b9c1b152f98a76115a97bc51323154bd60cd92f381c205d23c4c4c102ea1e241d152f1903220848d352ef81c614fc28b52ed845600ba975c55902cd4ba622d845d09ae14f2973c06b00da0d8a45fc8bf1159230e283853d0a4a22f446152e5803e0912971c68d05660a7484a809ea5c341fc05952df8a82145a961c443258545760cd915ca5bb053c1b152db80e60d8a5d3cb5b0cc22e9a96cc0af2112026a96bc6992153025c85452d5884a23aa969c27321914b46159891ea59f015403f52cda556026a813c4ed204d4b2e16c81fd211d4b261c98397173503be0fe82a1043203bc40352c78c7219f2962c4cb0592013c05452c38d3245ea960d13123994afe04d883b10494af615b809ca57305d40f392b8a577438c0ba92b98b2a072c47552b789be06fc05952b5812e03840888223005d4ace088874f02254ac62f28594a55f00fc15b8603255b0274955d131089d4aa634e869b0e494a9e08881130e9e0ce2952c6bf09821e3c2a78582a54707340b852a181aa05ec89f529f847e090c310833aa53b116c16b862d0dbd4a6e15591eb8d2607f48f551918a3211248c88114a5330a943499179105222c294bc2a522f14a5657687250d3a1302949c09509ea4a0e34c861d25054a4634984a2a51f137c8b7528d84ce0202945c6992341497626f925ca513081c31b85f6a50f038c28b52858052090a931c2b704da498c58b502ba0560cea897c45b225e424a08dc31d022b046c00a8114a50745d48e75281856e09b493fd17923a645c293ec00920f949ee0e480baa4f315ac3925277a3a6027293ac05b0066207c41188a51036227422d8b17089e1134939c5e904a218c439b927191e2234c30651cf898e1ae43d4c7bb0f522bb48e78724a4df07248f6526d80a2090c0148112a4d709b48895269884623aa933d26320e544f60bd913ca4cb0adc8539263a3a645e2930c1890a4211ba92fc89b103648869109178a4bb06fc057525b903e) (q (ReplayFast.packedGroup 6 0x9b401b8219213201f293bc0970126386c1c8818512fe25dc868c42321b52ace09d89af02a612f4083810d095a07cc2c88a3903e212d41528a3b1b7200cc02a927700fe11cc2824a3b86fa060c4c8898329862acc3a483fb067208b4183896c9473025c049801b012a39d47008d710066015416c947f103e208c843881b212642b403e807f1ea23d9413b8473204e3d824d7c37d012e0254a6292bf1cea078c06681f321d2056c868835b06be3d7c16c82e9147226bc2d08a3aa57f530409d831d012a4afca62837d299a0d6ca6954cda98a0df4a6694d2a9af05ec0c18f12a99b07a4a6094c5012a0d7c17494d5025605ec0c18f1305b253344d781bf1e294afe95f8e62a9ab0b644bb54cd8baa4342a60d4cd0126025c7008def298a12f425694c102f205fc71f85e3298d534e066815aa983024c04b94c0a99b024c04b8e011bde0df4a6954c586fa025c04994c51bde3804a6694d38676386c385839102fa0e9c0f4897ea99b024c04b94c51c0237bc25e84ad299a05e40bf8e3f29a607cc2ca54d3812653146f780971c0253340bf87b91c7d53360498097298a53067008def01aa0c7409d94c105b24f9472081e9097a02544bb81e312120bb2a62c31d0276530404b94c51db23d5c01d84d5299a026c40f8823210e20e407d94d1800e5242a67c7c10d7d533604b81790312061c7ae8f3903e612f425694c78f721652a62c31d0276530495f8f0d09aa5314a6394cb904e207c4069087054a0b64a64d491016600240af8296a98f51fc01f8efca98b5314152809ea98b0c7409d94c1257e207c83c8f15210e209c4068f0d09aa12f415282d9292202cc00481b72142242478d54c383d225caa60c097012602547318ddd1cea4afe01d80d502f64afc07d54bf854a4912a5ec17f1c012acea5e85770af22acaa5ec98b0aea267aa5dc443088a50faa5cc7410c5552de13082f0a96b1f5c0eb85c491b7236c2d554b3836652aaa58c1fd214152be01e92bc8f7f1efc39240d981b2047c0b3545180ae5142a56c5950b2213043df87ad0a56464aa17c4df285d52ae02794aaa3571c948d5844726f152ae16280a8a7371a4c9cd4385870a0a1aa54c7a50e494d8e9b1807ea1c703848f6856b21c6529e959852f022546f600891bca5a700dc96954a589b251c2a51c06908d952862f8864291b7236c41a80aea93f203414e549d872206140b5549b81ca071c0b85499866208faa4bc06f204d52560d1843b0815524e13c8205047d524616c80b0a91f188430c8724a91b079c05d537589524dd2a45c36b064d522624c84e3092d521e187841510c11f2e20d87caa90b13d4037863f08d9432601c88b5116622dc44d88a510364324227519f812e15b41ce919ea8e7136ca395483891214142d99204a90313143e085e303561b042ca86210c322bb2a3fc2a501391a46343869110f151f630e84cb28f70b24858529d80c2421c452929d016151e618e838d0f1e1022a3bc03909061132a3ac03f089947c62f486010d1647c43e45473914a421c03093c1015e14ec9eb547180b6116aa37c2bf013923f60bc88fc810b1e3c042546d919e15f2a35c61d0d7548962c0922511a151a60748516a8cf13142ed8504a8cb1edc35d534b8aba175c9a5537fa79a027a294c36926fd0d0e0938764829715d439985288287052c1a18142a8c70dac3a952db80e24b6a9b8c19d26e151861518fcea8bf41e440f545da3ea414aa2dc31f056a2c32a2cc55d09d616faa2bc48300aa135440f8823210e206c05880af0102507408f8417049a0dcc87b5455830241e29b3c05509aa4d9c03f545380b611e403f545180b221d2a27c029002e045aa26c4732599512e05282d2a893141c2925447874605d2a22c8b909f945168a2809aa88340cca208ff4a2f7110c8bd544380de13bc235520589da4812a20c4831b7d50fe096918a91a7234c489519fa33e05d2a1ec48309f950ee00892e4a873441c193543780a2045ca1ac02904894c862069320a867136c9e0543189aa13f2a17c1bf232d50b60c3809aa8573f3c3038fb4a85306c408a4b8f8e5a1d4a5c6cb8d171e2c341d68b10971f2e341d883b7171d500ea018b7b0ca22de28ecc05526c60202710c2b31de9213606a803b109a05aa5cbc6390dbe0ba4037854708e12e365878b8d07862e5a70ace211c292e8680e8ff508ea40ca5cec7b123b12e56a148ba1172a0eb45ce5429a8522e5c1dc8b8ea8530ecc1e28b8ca84f509480584831fb5509623c847d1fc9508e7fa901d08f236fa683cd0708ea33caa10ceab037e3d4aa0fd14b09f95076241803900fd506e01f809ca2a713540584d9780aa454c058447f9b2e11fc6cc541983561ee42c94e21857e388283cd083210e137c83c421f84de0c7c10f541786ee03dc9c450b5889e42d410f541584de09b46b352538c2a2bb2001d2b727ca20b40019252a59b00fc9665413826200ba7bfc63f08e12136426882501411b963af875d0dc9388615d82b71efd3856a048e21056a3852a08c7b10e96164a409c05501591c1e4098706a81f24bc46e540d89aa02ca23fc48508fe3f626cbc48108f6121c6cb4bd3879e0edc5e953e1808611329eed3e127b9502e13b826f1b11502615f82b9057a382aa03c4bb09521ae2987c72f261d5016409892a924721fc49154038cc219545f44b858ca6) (ReplayFast.packedGroup 6 0x409a090c4bd012a24241768fd1087628b206dc0d30402080c06980a1103e421c84180090016036c0de848b06de04840db9079062212f4a4884e1053220dc448816285330a6468c48838e861e52245c0a1103e421c8418009001605ac24e9490853324246944163872210d206dd4c502cd034e0508823103e421c413880d040626bc06d8299128a24dc4b9848b07561e4c1f983e7143e27fc206877706de034c090816300aa27fc1b782df82922044449843482c70f9c49b8203100e058c16c80ac81a70c3c1d58203012e32144e48f2f11060cc476c8c9f100e034c41b82df211d327e02e805f106d048684190870241326e1708393052d122e14c8973135e2514050881f2106421c10181ed03de077c4ff8a0f135626c41b7811f0916326c83c8ab902924e84422881109aa239444985cf086a155ca68949c99371e3c1b7881f210e209c40684ad012e320479c855b076647d49d98f6526fa3d8a245c9af128a047c1b78937103e421c4118203063a025c50f912513f60c3c245855b15730b64548c81f210e209c406908c8ab732146b88149019a20f47ab887509aa017ca48448b861e047c87581631962201c02a8cca853326bc10180a105320fc4a61848a8533156c06d80a1103e420c8438827101a080c4d78097157224ec4c1836f15220f94163897f1e5e327c64d839305b20a6424f84a1292245bc06c8cca9523530c4d782030142122e2458a909573028410189af07f2530c55c8a909997052402f90969737222425f84ad247e0f6a55cc3f92986080c4d7848b903e421c413880d0026006c16c9245052e0a641c8849f1f7a45bc6c78091091a122c7e386f91f992a4640f9087104e203404b801300360b6492282991ea2127c8b78d71012212342458f610df23d5a50bc827101a0e4498a455b8126156c169488f86fe0cea3cac37f0ee1048609094cc8ab7024c1f883f905a208b44b683071305036e050882710b60c74049820d043a17e42ad879301b60b4425f84ad0d71036e18e80a1104e216c10e855b12e61e4c50f83f313fe0f9c20683ab142e286c18e80a1104e216c10c821d0ab625cc3c98a1f135e25141b9879507e627fc1f3840d126e0eac106881f2106421c406882304060dfc19e80ed01b617f6447843481b71ddc1878731110223644e4879b0c0e4c4c2fe8ccb05be036a50bc73115711e561f989ff07ce103439883ab0e862ae450d455b8142209c42d831d043a17e410c820d040626bc25f84ad012e1e544a28373100a156c50b8a910e161d241d386c113f60e44a154a918bf20834256809706720d2c86d89fb072250ac8588fd0942f080c0508827101a4a6a2adc827101a207c8f5855a900b0dfc3a183388ab7025c7b285f904ce286c395865d0ece3d8448888ef11f6156c50b4795841a024c166455b897e025c25a86830c7211cc7a8839789b64a7206dc0db00aa017484b814681b7201ca6680db1735093e2c3811284070c7404b80951cea0a941018e8303fa00f41278e8d03020e44050882710b620344448219052e0bec1e9424f812a080c741803d03fa0a9404b8e75135e0c74009801b0046093c0bc817b1cc6044c28c8e9728020274239882710b60864133809104da3542127c09504063a0c01e81fd054a26bc18e80a10f26209c40f882310b6420c10c821d049e398c1cb8519021e24ec2ad94011d2d156e133801300360254239807b012235421cbc5f9135e12fc25680130046025408983f91d2e1b043038ebe849f20e404a81fd189e025c73a8c4b063a035407f80fb0a321cdc1b9855b07260e5c74b843f0a3a17fc40388e90242093c4024203812a025c73a82031d1a0cc4731817b063a0354a6982a50142208c41c80ff0a321e5475c85211d2d1e563c984bd095a06ac2cb479387fa0fec4b9455b812a025c73a84bd095a46dc75c83e712e60fec2cb43e787f20f9c4fd4203854a025462780971cea312c18e84b503020e445488ebf231a4b8c40f80050016080c84190eb02d605943c987970f2a15642ad81b71d723aec43d85d7230a237c43985cf14d92a4604a80971cea0a9418e8a910f1e43ac01f8e969523025404b8e7503022a4425f84ad29b21b02548ca91135e004c00d80950bf208cc048944d1d2d536625f84ad29b52a4625f84ad152253643c786bf29b708e435c54d9952202546a88033054a025c73a831d21d63a3419882c71cc6287c0bd83fd12e543ae0c08391110f02841ec888710492a4604a8093019e354401982a5095a009400984b51d7e027434688271046171c40d94d90d5a17e437a8ebd0bce141423984891d4a2c5c1338307048643ac16983f11521536604a8d5100660a9404e88231072024c06780971cea0c74a6c8e6302f6035407f85e70a321e3c25e84ad012a163c75c87970aea3a3450783f91321536604a83311d1a1e3c25e84ad012a1e5c75c81a52561534e01d803d1cc60cc474154cd823e0364a62c49d015d530e049822d059953063a7810f221128e61ee83a0935f28e40498095135e054c06752bf85560abc79783311e712ace01e82ab228d28ee1558fa0947326bc0a98107021a04ec25e84ad012602540f881f30b2228e45598ddd1d720a9451d5277903601f2559c13b135e054c25e8107021a12b40f9859114720c7404982d9156634fc71f805524ee0cc470881fd0542)))) (q (q (ReplayFast.packedGroup 6 0x2546ee89af08761fec0fb82d9036e10b43e280930006025c700817f1bde061470d83311c22155c0a180951bba09ac72387d31c82077426f92b706be20c446b85ad0af20ba4522426b89c24b848f541438006024c0a182a71c89050e0a1829f097e12b43db86be8287024c00182a31c35048601f82c322624c7a001c00302f20c5425e84ad012e050c2f285950e921ee43da87a5024209ac9ac8181030e3b62135c4bd02f212b42c885190b2a1e3c25f8097096a14ac1358181190e3d8c7a287250d1a00fca00809d08e6209c41185c7113a1ab498f86591e5e14147b08f5722ea1ba47b2426b897e12b401284b519663f3c7da87250d1a00fca00809d08e6209c41185c7113a1ab498f86590bf23dec2828fcd0bee3f1c8ba863708ea1ba480f420385560acc7d341438006080c0a1826b0302060ca6b8fc920820cc426f8a3b1f4200f4a65809c84d7050c2458003040626bc18e809719023d747af8189031a137c76c8f39257e10ec19888331e5e216c01e81fd043202741b6881f210e02bc059805500ba0b8417d855b12a5050e0018179040626bc25e80970026008c2ef81431eba06240c68ed91e724acc08992bf06623cbc01e809d104e20348f58f65242a0586285852e828712d42ef84bd296a166c0018179040626bc18a817b0302060ca6b8fc91a263434688843b06560cc40fb8a3b1f42074401e81fd06c61e5442983e504d6254c49c8a8514ca173c0b088df1082050c02a935d013909ae12583410b9e29b44ad839306de09ac448888d106e24bc4de80db15a10d0646f88e51082440c1a2826b068210340a2894e84d710d41b7826b05b2252412b894090a7025c50789ff080e173c43983a911ba288c3b9892f08221d523cad12507f6283c4a289ff13f6173c1b7840d20f610d2245c00302f2080c4d781b7091606040c181bf0f2a41047e485df27a51e5625e84ad096a17940fb859508761f948c28fca8917025c0db800302f2080c4d784bd096a025416c848b1ebe177c48481f70b8a0bb451c843b0fca28ac79c83bf1489122e04b82a50406000c0db8179135e12f4256809309be122c79c818d1eba17940fb85950f6a1f941698a230b46283a245c097054a000c0bc89af063a024c009801b012a10ec0fb85cb0bce17940678f571eba062476c83311e5e00f40fe92bd104e208442d88b5043213f4133847301210b7e4b686611335048615787b505663f3a06dc7790ea9034e1e386ab1f9d000e090800305be122c4b681ed13ba077c4d889af12820dbc4d3811f053e080c06981491022224c21a879501b6001450b809e8f2b025c64092430ab5034e09082df0006122c4b681df03da27744d889a7135e250414f80d2891712fc2568093045a530c16883fb07f2261c04791510515000e16f87950916000c1bd874d04660ce40d18987011e19d41454795824227344b681ed060a2772245d0970007122c16f8121040626bc04b8093012a0afc501894512e6027c04781ef03da077c41180cf141e27fc4d5881b09ee0bfc1b7811f00064e8401993f68917423c4d784bf095a07b40ef8795054a251466589ab13fe1af40698dbe87fb00cc02a92f101010b7e49b908f10a624dc16f809703da068c1fe8d711ac200ec4b443fd90a6068c0d583fd03da24dc24581210406025c0198055190a3d7476c93b1103e208c843881b23ea01f47b2908d1ec60acc66589ab01a627fa846c4ad26f932160198969854a25a2429c937211e24dc16f848b03de07b44294969935e251406d89fe90a70a944ff89ab135e251410184bd012e12d44d8896901a635c40df83911b7627ec43985c481a70dbc08f8203012e00cc02a80a101a6036c40f831104023214843834710a6070c26f949092d3025c6c7908d1e7124de16f8121126e530c4b681ef12d1423601980da92d311cc2568093096a025428280ce926f0b7c090820307f225b41bd822d050e095ca6a42df891611cc4d78013003601dc048879529860eac1f283f107f225fc4c1893b12d210341b7811f05bd1e563ca81ef211d1e561bd8077135e42340f682a5128a332c4ff89ab141e0dbc9ce883d108a2044497891d112610d41d5893713f60ecc50f874906760ce40878283140e1e545c78a1a926f025c43983a714461dcc49b509786f61d34119833ca11b26bc0fb89731472450c4bf829112ed122e09081df091625b4846909700ee423c4d7893b06de0a7ca6183ab0f260f944cf897f0eee10d4448888d108221fc0a189c90076036a84bc12103be25b40f38473012612d404a9097045a0b449bd80cea12f077c847c2a512e542364d8840d0822077c4d1887312fd332e4b981ed03be26c44ff436d86e60db44a94b9b8bf24b3249bc5a30ea904861338203135e024c009801b012a0c0c18382fd05320bb409080cf012211cc49b809f103e421c5cd84d50162002400080d2973711cc80593991fca40c432d92cc926f12fc25a84db253a479a090c30709160c0c10192450241122e0ef81e51305048604b820306060bf40668003012a0c1c14c82ed0d8a12f425684b50242122c6b88f511ebe09dc2ee85c529063d82001c00309be35c4019923b22dd122e18e80930756122c4ff82cd05a608e45cd88272319122e51c81ed072225fa14cca2d03da25da090c01b019a04848268dbb203209dc82481638912) (ReplayFast.packedGroup 6 0xf963ba83e7270d0e863bb879c868f1cc43bb86a70f350c8e39c8324864316841a142f78e561974161c3750ecd0a6e1bb8b8e853304d40ee41b9823e0dbc87a93848287156c0a18a71053221cc56f82c315b6024c16982d107560f7c1f2820d1512296420883650e6a06e214cc14314e2284c14d83a105320bdc544429b94260c1421d8a888287000c0a18a890ab6024c14d843b05a50a6e0a18a890ab600940098a13048e024c21d8e148287000c01280130536091c50983af08620e342ad809701260c8c4e0814303d22654200815f1bf20aac79341438ab60e34218829b14260ebc00183231382103452c8365086a22444208915004a004c123895f023e080c0a28a59068e0c840a1946315ad0d1e0128013048e024c708432394b2284c04980130046078c0ef895f132a100408880f31c4237a217bc2f714790a6e2ad809305a6156c14d83470bfa2244436838d06451bce39486610ecd0c8e049832305a117f6206838d01260094009809505a60b4437985fd07f2091417f8a3d08564472379c09305a60fec52c836508690c8e106832307f61f8452c8ad706ca0f52191c20d15b617f41fc8a5906ca1cd419145fd88621014183822d13d116b639a832485372b7c14d8935220624c444084310bfa26540f78ac70ff60ffc2d645fd881a0ec42fe455b897e12b404b86b90f6e4384538855b15ae1fbc3f087ed15122b7c563840d0b5a26541d8829b126224d444091030bfb4e4421a815f06de27040f1895e85371de4206809505361f1c51e86c505d916b604b90e114e21de420681e903be257c4e0836f0b461d5449a9103068e10d22adc097097e12b435c87b721c229c43da86bd0126156c54483710b5a26540f481df036a257c4e080ed023e000c0a28a59107e0eb4397880e8b5b10341b8809701260ec421a8891111a21b448a887f0b5a3cec6fc89c903121bf4192876714b21984a6189e88b5b024c70d81831f91156e04b84bf095a1ae43db90e114e21fc43f28adf158e12f404b84b503da07944ca89c10b8a057c2d18f5e89170dc439483b30eee10d41f3c8950f350f56397832287270de41b6c74906710d1e1d6800314b10b86397946285371b3c3bc84188533025c86841bd88460ea20dcc29b0645017e21186e080bb000c25e84ad012e024c00980231c8e3d9402e817902f606040c18f1b1fa2411c08881f3298d017604a8ec105c206e46e081bd0126391c00080a1104e025c7b2881f019a40d426a8009101a326c843805f00ba34a4692800305da0b645138977053207a4059836512920d1c408939c837b06e46e082e10126391c8f39087012a3b04a4884d5019a40d20dcc2e11a52349404b8f65012a3b040498e47000600cc02a80a1104e207c406908705da0b64a488a2710262a448c481bd0372080414c8365106e47a2170c093054a391a161c09707da4382127c2ad1c21050e04980971c0202546ee8003097e12d416c81431c36093c17087fb05860bb436d826105d2108c1a2c1ef08090d068a0938485c3024c00180971c0202546ee82d90286386c12782c305da10ac3e982e91c820d7c12b81bf03ba26cc18389a68587024c04a8ddd05b212fc2568a2d148a0c1c4e890dd0d7228f43538e44853743e42fe424f81261edc3f687e11c8a12fc2568093096a1bdc37586f51c72391c72193d90cd61b6a0a1c4bf012e12d404a83ab0722050c87087ed0fc228ac53282ed060e1b6c4ec866d2725050e1d5809701b6436c2118a2d144e0f1452240db94ca292c1e28a78800712fc25680970126025418e80031bba38040a180db02f2093c1d5839105b209ac44283d307b210c43c7829b0ffe0dfc3a18771100a0cec0d28e3f0f2e391430e86b8853707bc06d426ba18e420c14d82970942002c0b5424f935e050c06d80930006386c1fc894507e627fc1b783e7081a05e43c98a1f086a223449780971c02068c6f780d5012a377416c89f505da1b149c68a230fa64f9472040db81b6050c4b98093000602546ee80971c0226bc49d824f133e09ac70d83f113060f944bf840d06de10d4446892f05b225dc17686c5271a268c183842b223a25b2135c09707560e444bf90db08465352127c0db0286024c04b80031c0244943c9897f0722386a06dc1430126025c0018e01012a377418e826b0f1e036c21883f51c360e441ea8885210e431c16c91892991036e127826b0126025c0018e0101b60eac0c283911c7e44940a189fb01261ed416940dba24a050c0498097000638044d78e1b07f6251450789ff13f60dbc0af840d086a26ac3dc8891111a38fc420892f02fe15dc0a28a07023a048c50590ef0a16288c2a3859b01b5093e13582c305c209ac0498097000638044d78013004605f40c28def049e38fa170d1250286024c00189af1c360fec4a289ff13f60dbc20684350f6e1fb42f388911c8a286c71c89150de61da2161c26b0126025c0018e01135e004c01183f5222a386c08981850b0e38fa135c26b0126025c0018e01012a37744d782c305c217942ef8e3f1c8205fc0df834103ce24fa1a0c093012a000c6ee80971c02177c72081bf0bca38fc2ab85cb185630bc0f384df136626c41b784351122210464f81450246236a170c0930006025c70082c30876386a161c1850bca38fa135c0930006025c70084bd095a165471f81851c36)) (q (ReplayFast.packedGroup 6 0x9227ebc0e502ed3db631d90e69e7f03840cb81129a6303840cc93f29a17158c0b94cbda61a130265cc475203532d665a8477090a369a65ad01108f236d2650c1970bf928b62648a2c991b0c2c2418c8b890236f2644c56325e931f604a80630096458a63dc23d25d931de00a928498d70c5418c824698cf12a425d86be97fb1d7c3b0806f08e12fc60e4817297df2fbc0c0818d1ed92fbe79f81831fad296605091310899288e01f81810722288c0504a4ba48e211c9094a2b9a1e1484634497792ee491a4ffc1fd10e527363af84709383131c94a49b1898e1ae425d858e935f129452c49a389b24eba480c4cf00b643221ecc4d107a7156443b430d8276099c041430ba06212146d8416b8aa21a4c982412f862a0c5c204412b86360c5c0ba40b9825e04ac9f94085939a312c062830d19ea0f6414f803f013a207c8418827101a02e42638313061e02644e08a4b059a128437c83d3010a0c2c0c0816a86170c2c5f78c8d2526322a1e9c30b17e232f49498cb8810b00fc04e88231072209c44481950ac602144808c66861b02e40d587c107b20b1c14f8313061e0c4401f843f013a209c40f880d2106200402989c1052e292c24f84a10d0a0b5c18683d306260c3c6858c7d20e206dc0b643d3807e02749e3848317fa00fc04e882710b60bf44d7430d87b20a7c01f809d104622743e084c71346146422885f90d7102e64d8803f06220f6414f809d104e2224406830f061a31dc4ff80b918d631ec1e982ff052d02e601f843f06220c4c04e881f1002014c413880d061e072414b8a2b05ae063c05c4c77807e10fc188831307b20a7c04e881f1002014c8418827101a0c3c4e090a1052e128469882d720e206dc0e4816d191126c61ec829f058e26c401f843f06220c4c04e881f1002014c413880d061e07240c9829714560b5c05cc0b901750216189830f061a061c04243d9939a0f646254c758e9614d21ecc0c507b131ae63589ff031a31ea635ccb5030232221ecc3d919e930262b6927897fb030c5fe43d987b2120c0618c0887b30f6462cc5f917f300fc22788a3105251fa515c313061e0c4401f843f054a51fc4e08827103e1a4c406880118ea0a5c02982d720e126c651589ff18ee0adca57882710b626c40618bf89457328415b94af104e216c4d880c3181d27061878311007e28aa443c4a909761b021ecd3750d761e3ca328c6b07b227fc4e0888718b249bc63d4887861e0c3401f82bb031a221a635c30f062200fc26386bd0d0a28ae1528a2a87b30c3c186803f196a0aec04e882711120f640c3818118d649bc6445125893211b288ec019005a08fa88dc74d0671441e0c983a8a1eb1c2c38c862698eb34c44e08c74a1df1d8409a8362a1d71d7c9af50e3898e1f040d5914ca1a31d1431350ab889e42668a58952942704c45094873808a21ca84bc18f21c542562719482843f010410f508f89be4cd2846c043241141ee15390aa8f270a843c9484d82f62132815c4c726b53dfe01993469e4f0ddc9c44e2186d24e0270ac0612675344e2789218936300dc4d8483389b620ca1eac36b07a934362ab949c9997177ca5a4c9f808650b223dc47b27d92e165c2940280eb0d5403a4c9b808a4952642c037244501c60389226990310fc93040dd862603725c7c2a722712b7e02191cc8c67094c3194adb8096524a2ccc4db0b312b5e397948a95a31394a334ac789da3dfa548c74127d52a262f29418950b07348ed48fb82fe46da327c64f11f529e6264936a94e31324a5943f587e653021c9c3f5072529b634f917494cb1d848ac4a5989661afa525c30f06221a4c14e4a45898e533a51ec801102e020251dd02b048128e622184c0945b158c8bd4a2b813a425414e4a23904e1a4ca4f4a1f8ac606542ca408587b2021407f49cd807e273484a947e94370a94a0045ab8aa216aa50bc807105d284e0968541294d283e959852e94171d343114a07809203840a9818f012204441bd92b5051127fe0c193ad226e27fa501c04902a6477a4ffc313061e42124fdc313062200fc9ae93aa93d3446c36d49dd8bb216424e0c03f06260c349d8852113812766028949893a300fc96093b0939b0c3c18882d9276927060c491b3104523f6a3a88fd275511be21f846e937b066c8bf49b38bc214124d8c311061a45824d7c311061a00f410c49ab80b650724d3c4cf08fa51c24d1c563033e165a1cdc1930736072c0b7499f839a15a40c98170932b15449e748d191a220a49d84977a26247824b6c2cd216125a627584c0886b5144446843492bf22644519087103a4ee24add1d301050406080802e92a713442e684fc929f1464a00494583fa180c9a64941888a464a49fc48504ee1ce4862493985921b0224ec49d09f924de1cb8816926b11042a884d710ed24c6087824091bb15a49b048db8c5a51c246bc5510b0522562bf84d121825112449c8991146421c40e80b105fa0202448c4c926e1220684c821890e74ca4227486d84da0a8402a80370f260202429d247028920ce23c93c09063137c057480f8a3251d23cac04d01511e4e40b90871032217c9654739a64e228a371c50b0a891b762a8930487db0fb493446d989d613c432146d38dc612cc36e43d587aa441c987465d899602a22fec0e102dd156e221807323c510060c481871b210f9e36986d90981) (q (ReplayFast.packedGroup 6 0x1a4c93450f7823e105c87b540382f22e6a724c5d51c914fb6070818f02214fae246846aa7a74ed4190523f8f461c92360c7c1098e1b0238ac7150a5d23d6316923e86431664a19931d2126094c3e488f506414f1621086e0a53b136c278929ca5eb0c6c97a53c18ebe1d6c3405269807e49a29dcc315063208fa9dad0930d9a16629d9c17501d21c928d1c0512326007c03591a2a04f0c548134f6d80da3db20b2c3912766002c0b253a1890211d42418daca1934324240847519e14e7623a8f08a72322949d7538d831a06047ac53898ade1302989c18f26254e06670847918094dc66dd847920314dae817847520314d8e81a84831b814d869d3935fa84e36a2898d1e122622b7a9aed35d26be11dc6d4535f9b7a4d76242847920354d6e2a28138a6b3137c43b534d92ee410a901d203248d4d1e2f184c30b29443e8878f1ca68301549b153398eba1b4a99ac5510af9005e014801702314b1e24492c6a62703848c052f18aba51ca970c18701414b268bc91d3259d4ab62fc92ac997332e495ad03108ee402a93cc75b0eba1ff293ac2b3283549ce81685211e1949a6270926185c62bbe577809ca49730240bb52439d5a11d4752523d813a209c40f880d210e492c989522791d642dc3fd519ba3361d1434151e983060ff28dbc5192671466e34186810be218a2135c391030209ac91e4da79042226c47e4d3185ae06dc0564a89898617849ec4927807e163c2ca851902f229620cfc563033e165248fc3311a611b7626189b28d2305ec04d45a58c064b32269d2b50a8d076e348903301861a440ed8db11f3246ec5448da683b74bc415f80c30d2200fc8f484f5151233ec67c8cf719ea36c48bc89252802247c41388230c0a17ec818880d103622742698f0d236e14742d2806f244e076c8178a6524e63d5c8cd8559036e06ec426915f05ae4c4c004820100fe04fc96441db80de13d40ea81db24ea4afa2d2cdb1057e45e4411889d151246dc786881b103e2294a00892519ea33e4362803f087e402c24991db00b609a403f926101ea1b7481784d707a64ebc43b8f570b4a07240ca8af08dbb0afc8bc8823113a49e48db44d3857e36c48bc8827101a2a2448f90312802146449285f919ee33ec27a809500a2134c221806f244e1b74532855b005e249c0fc811324d248da36ec06f03b6150c95f92fb04920cb40aa943689a703b415f91791046206ca008519124a17ec30285f9103e247c01f843f2016476c02d827504d201fc92184d30db949d617292e089a70cc426951e98d22369e375903492b709b44ad94ae951311cc6d34691a4ea2a24685869125e1479e0ea8d128d23479c37b803f1f4e52bc15b882710462084a00885b103622d428c93352096254c82280c31b7e47a404191710276002410c831d01ee1a4478c5335818607546898dbf0c72499480e4a89951249d637b80c328812a2668592f11512479e37886f720a52a2637b84f50d8a0834325803f087e030c6df933520961344a3f881f1046208493a889d116a4074a3a895300de18e428c9045244e2a245328fcf24e60aec7b191e703021a1436f82d726770e4413553358d8a192c0ea9279150a344c8228f630c724eb480e84cf24e94cb612b91569a171bdc8a548ad832a342a1f1c41d07c623aa36ec8a528e24ebc2838123028a20f441f88ef05de22f431887650dba149206ec0dd11594ca60d28592a4c3181402d8479114a127c25093af0a0e4982993c1950ac62fc28edc479162d40fe8ed807e87a7135c1e95015a02a40fa98ac447040e00ba982c3770ecd4bd618a8116a02b11dc80a525f8e8a18a2496c92d0f8d1d563aa940f0b9d240645a88b724be2402979c1ab0b251a460d281148d1f1a3c348502786f20d8a6d3cda700de409c185508d8aae4232978c0bf24114bb626e83d2a413482471c52e381c614ba970c63914da17642ae85430a7e17143ec876d8e4a187c3b652c187224e6a95fc4f303aa02ea95ec6d70cf5482605f9208a56b142c0895295a48e233c2ab852102fe15fa942c32d022927fe30182a113fd49e60ea8896a4131bdc722492782aa463c17389268edb0d8c124876d0cf526ae02d803901024ebc22d89ab02464822939c1c9278523e622788f90d591b7634386dca4e31d2c297485590aa2392934c2d7262546a621f88a5235221da930c43f114a21dc8f8845aa4ab00a49f952458d0e136443b51bb807242fc30382b904da228c439881d2659427628f851b2139034606891baa48701fc040813b04ce50da91fc2d70da546ae3d287b1235548ee9e2889ea44f11ac23886390931488e9a8943ca4331904238490180b6133c01c88b5116622dc480889b114a206ca3b844f28e249cc04052098eca23d432751e984da3e9a8f3d04b07b23d8a45fc507117e51228f1c7d90f19477e12280290231476e0788800a39b065c97948f18bd249c431848e991d223c432751b79e1a491c816515982ae45628d9c3c507a90396072802ea3270c5418c8244a31b1bc4829517fa48e41128bac049029e037c089516184fe09e41b14199833205d28acc32d27e545460a780df0271453634682ad240d417e37886f920bd452e37c904ea2871234486934108d94506014823ea2730cc4a1441db83b6439e173915e97fb13bc5fe50c999c211dc6824da7a84e4e9c6d3424984f6) (ReplayFast.packedGroup 6 0x1746058d2100ba1c842418c59054a45e4a0088230a32206c18691a914550c360288b89061a4bd2051c2c9258a028c123472198162d841a48355050e13dc390849917f2322a3d6c0550f264fda390c6f90de2120c39183570e421eb46528699240a13b431c93170a8d1eb601c848304da1eb42fc844f114620740408009054221ca3d6c4f70cfa18e464547218e421c441a48317062a189c3b88ca30f5a09b45b38b6d16ee2dec304836b0ece244c87c8323075a0edc5b881ed16012d861a48355050e13dc390871109262d84313877127ba34725b0cc5709060d241aa828716c2300c8538c9c980700e42418819102e226c452844f1f86269a5b0c34906aa0a1c1a98c03184a02fc1748c4705b22d8262bc03909060d241aa828728fe207c41188a5113a113c2fc867d0c5a269c67247ad84da0c545bb8b67042e0c7c5ad87ad19760b2c61c4c558f824bca60ec62d23cd2fe634c84ed29bd2e2e0ea915e97130c6418a8051048927fe13789fe970f0c6418a804f059208fa51ac2c729cd28c61529268944f148c47847ada80203dc4ad405d9a420174018804901863134a7587ad0902289c1528c4d24d2349a513cd1d273248024d8c19529b51eb6152809d104222d4411889d089e17e43d689b112ee254c63849b189aa45242e594010a321be4378940f136233ac69693991a651eb61528c6919021be4378940f0f5a349c9cc8d1c8f5b1eb467549498d32131c9bc405d80ba030c626408782a64bd202ec7110e460c5418d805d02a6044497a81a50a5d017669080c7010e30b44a480c7007e0a9404e8827101a289c5188c9d24022c949cc91eb00b928c61aa80ab06a60ba416c8b87091a28c45924a2792922e2c37c803f054a0274413880d194631cc16c920719021a14a724949818e0c6418a82c723aa539c12385f9146a2fe42408c7313a234b2043cd21018e021c5c48949146a289c37c8c72946b1be461c4a2785b2289c64f881f210e424c37c8cf0944f1be465d494997122e2c1aa80ab06a60ba426a80c705b22c94388834906321c8c18a8a31144e023c0468535253e09144a48a35053e17e435980f714564f1c60c4b8b890234725c4c319062a18749884b8799ca1be4a078c2c810f02ac063835506a60b341748b87012e2c945c48475010d2e261aa80ab06a60ba41668315192a32a46318c1f29dd2e1e1aa80ab06a60ba406382cd183e3074043847505b20c5c18a8b87171227d462a8b251951021e60f82d913ee27d40438b8a983b307c6478c5718f2307416c804304d553be16c831f170d53b61d68308a9d7031c6164c55863e0e4462a4079801201e285ec487217953a627b80cea9cf0c5c18a87c1035610224cac5cd1329314e16d8c52a78f00fc966809d02f24f1aa72c7210e2234b43db84c7148a1ae41638626a9bf0d541a9872306ae537aa71c5f904da086a432c8650611314e16c8c52a9c30154a4854df8c724c5c5cb4c1f854a0a8c60f51d5858e18748ea54b58d6618a25c6c2a31719453683f914c9807300c1368c94808f024c023421d83fa010410e4047808e2c9299fc2af24d14806a5a8cc8a2c74cfc40f50f1890643c28a2c4c725852cb601d9144964b0c6418d84432401022659683b91649021e043808922c55376165865ca9b7158c0954c8b99ee1bc46934a23807e0abc0508a23103e002c8418d0c9383186c4e046c789061b1a1cecc8b1b350666070839d033153668b692538ffe1fec3b787d706c5444e3a687248d8f121c7f94509806611f402d84d90882444c04e881f10462084452881b116a269c4d1807f09fa1b1c091837310ee0514284859d0a7b20f4177853ca0c7186c92949d980660cc4028805b162e01fc133813b20c62762a6bc47508fa366a7eacfd510454d0e019807f23a64d0a8ebc61d23ad26c63da89b08f7f131c3df54d58f6a1aea84ec8d90c161c043cc4125824a427206ec12501b9534e1d48406a64f0e3499354d18bf2086aa67c17b1ead533632d8218a9971964331821aa99327e410a8a14a56b04b42a5421d863e0872706d2b51bd6010470652b5807a00ec771416585620592814c475090240a2882c48108ee338a868c447094e12e435f90d10d793f5644e845099734ad42408cb89e7705ec79d4ef59dea06247ea4edba20a06040c68edaa98b00fc44d94028f5b157426385d70f59530e0bb817103260e8a3dfc7c1033d1eb63da89268e3b1eb43df47138e261c72a60d13118c952d623a8ce4a96714ac0718112a93b1d2c297871f0c4d0a76250829ca9330fe408b5493871a0a5a978c521208923f626192f10baa207c44c88fca917060c7b15403889e17e435d5397899e4e5a910c0e90a6903ee12d825f06c501e610c800700f203ea8d4c7b50bca26c2480c4c70d76319ca0185948d1f133ca1e84cf007e22d445988b71042226c40d92211202113c22691a90e6e146c3475489855639627eac1871fa93bd677a818d1e3d520e44d946781ea1132a31c18320f151263e99392a3f704648fd81129473522451c8496a88b0f1458f52f189ca1754978542da3ea413287bc37300aa45bc057824d21ed50ae0f48118a85301248ba811906360d8a4eec55d034a27724d5c4cf134e26ac36391a8a833124c3414fc38bf23f0aa07c03f013a208c44e844f104222d440f88a5210e50049e99430a4d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa59dccb51b412bde01992c895eb2bd457b86550cc62f9257bcaf516ee194c5c04af58c9a196c32c8b7895e72bcc57a8b3b0b4e2cfa57ac5a30b422cf2579caf515e6167c57b44599d1a3ef422c8d8e9fdb1bdc3758fec82171b34478410182160402988c257016e4c4289ec8231036207c8438033227954ce0c48f7eaa634d24a19552f8aa21734a9052b182a64ac2a96c6a109814f5e8438877015e153c9eb48fd8aba23f2955c039255645e2a95c4d51132227484388a5116e4c74a94d4330b4213f23cfc22d0f3d549e2c38530aa4b1cac32b8766a60f4c1c53285450a2205daa91c4c70aba1ed463185950a3205e4237416b887e05aaa90c521279d547e26286bea177025427a90baaa3b1f5c21485c4a6df12ac9b7551b8e5e4c3c984d30912255466a8c92a90f5e186c35d55198d7a1afc30d8615247d545e137826d1b892f6e1c88f4897972f2c1d68bda8b6b16d498353898e3e1c642b745f587061dc2105c02d04161c7c38c85f527112e0e32a8b82aa23110ca8855158cc2194432b8b80aa271de43e3551189c61302a87c66d224554369ae8ff288cf29940178467026e152a3cac1ad0f29542e86d83a301c215b43c4550986b20d2c1434865a9222194416885710be08641d68296aa0f06fc8ec493f807224faa81c46f259a20848389502aa0b4c7445d9396aa0722d49cb550183a2075c8b054f9818e124a840d2a1210250ba596c1891659511e25d8396a81317549d0c4e50a09447e3a390e4a0e3207c452908729f24f4a5dfc2e720e1143e287850d02e91e5626582cb0f2927269fb881911363212491c7770f36248c4e4479f86f60db2361c79f0dfa1e821e8c6570d850f2e18a837b06c50eee1dd83b5079a0f2c59443bb87762c6c1e88bbe87770ef41dd8b22975f0f341de8bb8975b13a42824bab9366033a5a8c72f169f447c9874b4d969a2eac5a785a7175d2d365d68b4d0b3e2d425d6c5a10b462eb294ec3af078e0f045df4cf1a8123f3a51ec44100b611f451e48ab9032020222cc459105e48ca22cc4591c3611f440d93f91ef61bc437b86f91fa23f3ca3e8fcc88b311f422c881f19e2511a22cc03308fa45e494e88ab08b14a7623e881b21730c0c58b445980b611f426784590a76269c316882f116e424c98e84fd05ae06dc36685cb0b423f447e5915b217133c629d847d099e207c4109087116a33c498e84fd1fa206dc2e585a11f96456c94e50a5806e09b4852523d84da09dc7d24f6d898e48f2363c36f27090e76363839c84f709ec7b643d388820f4a82fc6f720bd32d69d08cb4945b025c516448b881a122a7bfc4871efd4a462209290a6a717649a954b1854252c229cc6190a714bde06081da884b038421243278e760c9a043c049010d32962658ca4a5df1594977515180ca4542379c74102c10dd61ba86f2826304c497b4d0980ba34225cbc4ed172d52b60d894ac88bf13c422f51f18c0a47c23c4c0970f114646022919084ab4b6c12a5481858e5202986c4bb261942461539090a9ff113422794fd8a3e23c29f2c0d502fe4f9293bc26d006652bc83e8823001249daa7dc7cd0db54e4685b85c2a6a715749ca4321a10e229419051f389aa01549a9943ca25f01843e984f10dc21b6c16b862d225d44de3e9921509e247ca455c0551156207441a808105fa454a348c47d09ae15643489137103e16849c8514380d2450a922c441248953e640f8823114a22742cc864d089d53de9818090a9eb11d4a0749c1806e09b404048cf8c2a270234dc44f119e160229cc2070c7e1a6a126c41706e6093409e8538a7f309b49fc521f8072206c44e921f27ed53ce16486bca9e327a417454ef8bce4f62a75c479072d539e2398c80a9cb12249ec526185664982914d229259d537e46e8fcaa9b70d2c17445a98f8a16a2a23c8a528655086a109022a6970adc15f8faca6471c5462b9160a62310a417852e586ae1c8c2a34fd5807e3f5405052b18092425a432c2d910ca5242909c1bf2426420498e513da1ee4b3a43cc563033616420ccc56d033117ae2f58878a26f00ec89e91370d2148f63da92b0a07f00d481f51d580d217c423651c9871a4e6a8dcc2bf05b248f289ac1db019d42e627886de92d315a404b844312d134ce84390ac99e320b445393b499d707349e141d983b2171265dc5df237132a62b28567097613c43e9937d0d7a1b6c3d79322994b0b2c651c7b726f932562ed93d8991706c42ca4c798306469a495c92b0f3531c601980a098c7131c9a545f384ba17cc3234c5981e62b5a193c36901ee0c9a474c7570bd223a2086c53101c2456404b871518ae0a3c025806718b204340a7836322c20814122802f0e96250262cc53101c20a3c959891f0a5e1434a2347158e121c5262bc7230e2214ba623c0510662091a612ce1d1bd205fc6fc469b8d3617da601c67913d20e1c96d4bf9904251fa5c3c55d242a44d444b45b780964b9404845b18b6e16c42604b7b898e1ed49be4b718306026a431c513026203aa418c0551061213e427886323912d9e03784ef08d9059e42481668f5b09b43d640a386aa0d245c380a30c3a0a325b0c1a72589017602e8cc88e431c443918315063614bc08c4319800a4282186c04921710176690805d0e421be41868b610c3a30b4051c319062a028a5b0c35506920a345c38c38861b) (ReplayFast.packedGroup 6 0x320c64380c51ce9321eac494ce990756240bd8f5702f6061c79c817902f600ecac38f2f0986178c02a8c8719063d14a408f6328de0afc40f9087215a3d949ec84732b393cbe0bd8f2f2b0e05ec01d959b24d55676a0080f5268549ae02a82b724d5566e23980ab00ee0264acd8bab89862eaaacdc4e725363d92a40c7c1290212ec9a34cbd95da32f2accc7610ebe11a2acbc4e309124deaacac4df0161564ea379089a11242b2ac4d587030e562422c55918dee017293bc13b056e49daac4c17b2b1205ec07681792b1a3d14ac7c7c1098e179497985950a32157ca00829f18ea221aac6c17b2b171bdc7b1558989063d12ac3c17b03123d72ac2cf1303063b62ac1c4c50d7955fe35786b109815266a4c8112aaf3157c25e84b1119d06b60d694aaaaeb15aca475523858e311a5a8c36b16a1187e25c8447088a12bc30f866729f61c92a2bc7a30f5e2502a23c483265f00e499753bd8e920cea956c26d006e558a916c0d50aae14849238899113e420c41d90c1277923361ac834b05191a6e35f86bd0f1e17e434d48c9899202a23e4c03f0f82291435c829f25591b46301821a8afb094c36887c8893b227c44e90c1116e12742be457f8a4210fc2bf88c9119a21dc44e8685245a2b7aa07c03900b6020432a89a6912b17342a888949173430445c8952a80713c444c94472ae94bfe23a82a5281d498e034848d0121116622c8fb48f5b11f4931468f8b9a0a948a3445989061eb474694571c36500c7e484590d1e3204277806f1e723bbc93d81c9031e49bc97f85fca8071eb474694571c3655e401c95231f9655fc45a8821013a0a7c44d84830f6a500aac0c499290955fe2688483287a55f62e595558f6a24049e3c29f280255549e355238f5a3a34a2b8e1b2af2120c2ec9522aaf313dc0ed54578f5a02fc7464cb1916632b684394908f5b00e42418cad0dee1bc437c8fcf1fa23f34a3e87ac995b02ac03b94e88d1f00e42418cb1195a1a3c74695791c3631e46409456aaf3120c3478e8d0072224c9238eef034255e4abdc6f71f9d55e696287ad8f5a3dea449c05509aa00e42418892a9bf1f4c7e5468f89ee537a22cc07709ee11643478f3929bf55e40ed468f80ee11647de848309ee32c465681db0df21a94abd8e1b19021a3c77785cd29bd55ee03b80bf08b155e605f8fb5090632c46568e1b18f2060c966881f10462084237881b113a22d44a98fcb09e626ac7de86f11fa21a6437c8fcd0c724c5a4d5c48312a622944d545bb8a2216ec2b743998eee0e62abbc38104ae0a1a0b3d42f037e156406a8167105955d623a8899113a51cc45b85cb272d211e47d884715bd55ce39280e9249555c6071805103620cc42958118aadf13942b284c0aadb1444a47556b890a320290fc48300aa487c4179152a7b700fc9ed5569898a42c28fec03923f924fe02a893ea3fb47f49fb556780e6190423655658de223c44d353db872e4f6aab1c05527ee20ac856493780b624dc0404319854a0c64a3f55618f2e4892460c57508350d0e396834311821d4a8efc33100a2477a51dc37f0e8628ec402555f864e43fc29446fd8dfa1c0c292414982460522447c743111d0cf63a1837f0679504e3958766826f04dca09532b8246051a872c74121c90fbe1f7932aaabb17e4228555b8b1214ba2c3c5870a5d556623c9470aaaf1a4c26c88b0aaab14642fc91a8a63f44ec98f555380ba33da023cc29008e3382aa8c5510b9a4892aa7c7d310b950262619408a24b01bc2779124a30f13cc2ec81d5230d4a6e94d907fa0fe47d2812d02522f1474e01991d301391a8e3519510a3a7474c8ed554d8096464a699c0611a650c3618a831b0619552e83f915297f32fe440c554990be481a21ac3ad0869551e9728470a29b0b648a6923298930b64624513d80aa135404e913d24fd20264048b090cc62cd2404c6610cbe2c02228c03f10121142a5ec445094e165429b4e298f1a250265ac4a70d7e18a25f6c2a529792f8e3c290b297bb37ec714817f1bd52cee5ee8bec88ff2cec65a847e97c31354241934097bb2f742bd857717c52f765f0857917b94d2e1538f8a9c9b13ac24a4e13a696393415c8e12aa8b12f425b802e849f1a0c83b86788407080c1278e44aa8732e47f955418a423b62a5ec2a11c251dd66f794bd1c7d1d560b9886288371dd42d1841b0ea90e6620a8398aa7f0efc1d0553d932e050c017553b930e26240175539a4324e8220cc6cf08314ad62cd92b515e52d16396873316892e0e2b1858e96f32e0c5bc553789961ae2a9ac6a5059d545600491f6a5933f1c0c581851dad486625284a90b8938167028fca84d70abc1354f3b80e613b490c4edb91e618c2703ce071c3e06147254c25894e12dc2c84b819702309476d81891e7530965c08c24a4c306040c68f68a0d313843439260a04f3edc70b81891dd50d0e2d383429c070e746468fea9be31d6c3ae87f49bcf18743414bed965e2cdc2ba8b3097d30e445f44b3b996a2cec7f0847d1fd52fa61578b0e9687156c3224b07968619843288b0696872c2432a8b4297cf054c24c4be58eba10848134b838c9a196432b8be896ef17e432b8b7697032e045c18de7030a37c25c1c17d1c052e060c38eda96f32de4329865f17d92de65f3865117c92dde4f7865b15b12cfea8a906917062fb259ec57b0af2)) (q (ReplayFast.packedGroup 6 0x38ac71e8adf175a141444c8de109c6139c8438e352116395a232cbdf175a141426684e309ce11947fd8ec3204211e44af446588ca3c048038e9d1fc24ec4699881e88cb27442328e6912bf113c4af92aa97bf40dc78889d11fd52be632287b500a2012c0278031002a18742fc8af9133f390c5eb8bdf1fe6120c4e892cd0306443c4cf8edc97bf3fec7258f1d09064b340bc92a32b0d2be63c78bd7093a3fec7258f1d09064b340c387b71fa5127657c8df51c56393c2908adf0906173424e4af997be400457c8f0097bf120c4e8844f21323c825ebcdc51a8236844e88d66978f1d7c3ad8b8491a3004c35786b122f64ffc4684b5d890e503a57cc1892aa1234600986af0d622be48bd8781291d1c8e46885828db34eec56f46458f6a08f4028804b0c3a1abc35886b30e8a14c4322875b0ee21fbc1a783490f6e1e8ca4786f90db21a6c7e38723108f49cc7f2472397462f1c1e08bd68db3006400980150a0a55bc25884e30a96145a322c0510f6a14c402582350c3a1ac45c2862d0ebe1914423839d0e462d7477e86d91fdd2ea62b2948e8db31a9402e804b009e006401880130022186430e86af0d621e3c6cd8e27031254ccaa88fdb1fe21b6426090cd08d52d76025861d073a1ed4028804f003200c435786b10bf2113c451889d105222dc5ae8f131bde358463c86ed2a82254c78d90a91e292d76290804b0c3a0e742fc8031089e228c4148899114a1a9402e87b5009e1abc3588e3f1b721bb44d391a7193e411c80b81792b0e3f2457c84ed233e523a423c5310d363f948168f0d0a421c8e5ba866117bd1c5e1ce869b991a3f92322c50509c6139ca5044659ace11e4785430b8ebe012c02780150c3218742fc86a508ca145ca47805d19860c2c277446588ca4e8c2a544ef8d4a0174ab644e989fe033a24dc4e909de12521f3c61d0d661d142fc83e708e6126c3da804b0b621c8c5ff45b180a2012c027872317e62fd44e88c1089370f9c239877d0eba08f4028804b046a013c00c80310026186430e86af0d621acc3a285f9291e1c5c2d886450a9e43342b5850d0f1e1edc3da87e5036a2e047b38b8d1f960a4c7758f351f6e385c6c690812aa23a240628fc685272e0421f92cd1c3a37e46f4849b0d36211c901908d0a420a4c2d08ba88c8b13048bd84e7092916c63be875d00a2013c00a87e126ee1f7c91a87b70f6a1f949258645036a2e045c68b071f7216c470f47178eba2f8cab78e4d098116c63da87b70efa1d74028804f002a4ddc91a924b17024b321f3c77d0eba08f40288235009e005430c861d0d661d142fc85b10f6e1ed43f187e50fc20f9c91c9377246a0d4c322924b170a06d45c68b5c87cf1f8c025804f0c3a1ac42fc86a527b20f9c02e8c291986341460284851a590f9e3f186b127b216c43be875d047a012c11a86190c3a1abc3598745291e0f9c57c847e8b631f4c35786b1046a186430e87450e2e1f845c285b08e2f1d7400c80130e2e1b645f184c08b631f5c3f287b50f6e1abc3588019002616c43be8051009e18742fc8b5d244e08f4028804f002a1acc5c681b50ad20734a614b5d9f723f4c70f89d11de50f9e3be875d00a2013c00a820d07ce1f849bb87df246a1edc3da87e5249619140da8b81170a30ca1f3c0510096013c00c8013041a2d743db87b50faa1f943f083e70daa23ac260856b036a2e0459a8b8d163e20241ea43e7841a2e1460c83e70ad606d47b38b8118672cd45c683d5163d306636f84f5019d2efe5df80ce96bb139c3f1937a96b30d6432389e895f3004c00884ed08d61444961472380ee0d241aa80a3051a4ee40288af9187209dc39187b7183d1c8e6118c190e461bbc61e8b7b0a6e30cc2908b5c95f30d5403b8349051a0c5c18a8d2d18be3354152827716ae2d543db8ca7030e0eb457c81ed16b155b66028c29198634b615292aa98e734b46398c3919023352866c7610f0255b2550c883219a045a322c3590faa191232cc1430cb2195c55050ff80d2098c32347a189be154484846fd887e22c219bc91311b222f448c88ed0d4e195c3ff87a10f320de41d587010dfa1834076820d066d039607b90fe80cb025c03280e483b315a427981d8ab4f143429755a58e5a1d9a207c11f081e21d2085c2530215568e2ba86c28f871acc3e155a1814a0b423cfc3fb0f3d567e32b821707a956762ae8594ab3707b40f28af2ab0b4b6c23840238046004c08847758eea320cac252e7a5ce02ea87fc3690b59388649e919912fa26844c683691c4203dc87f85acab1f03e407a894cab1b25c44be8215132d442e987910b02892d3e39780f3169d56263af826106c5557636d82610dc146fe01e82c1013946e62f98647088e00ba296c6990db514ae295852d237d42be15d8fce8dff1e8c35c4613857e0b648dc80058d1a001400090ae8c1f183c37f8612a7cb0b649f246d1808a1b42a91c7772a352c361dc8b0ca99f1a6426384f527fa250457690baa92b1edc19882c72929531e16386ba990f0cc400b95229907320c0bd8c871ae13cf62f294c69e5f3cf47b64c87990e533c797958ca4d710ec65d4f3da0c640aa797c179030e05ecac38f451e5e49ac79e54818a325572935c0ed2b1e12047b04f3d8df23cf2797cf391e5e1bc47b24f2f898e4e6434c87c908ea3d42643c17b190603346b84c8382f6) (q (ReplayFast.packedGroup 6 0x294c07989589bf73b546418e1702fa37ea76aceeb1daa06046f553a3896e129c22285970e8214d260dc455159513be0bc84b7094e11142778c1b0b2d4dde3a3935b888a14ba505c44714153bce22284431de54bf63a68628a5c71d0429752a5860e27c2885c0f722154a8e25b8741297948ee0f88110a47307d42ca522d883e4f12907c6a7142945ae00c802103e2024288bc747023130ee2538019222d2dde5bb8c3a97bb0a9c7fa44ef89de2f72893c1110a69445e0f680a8a21f523406750cd9f8e0e447a14213a99208441098a5aa16b12e425384470d7e1ae41638df8a15300b400c861d048942361bb94128b0f1d1c2c3508b8972129c33986b8a0e30b6474c50278cd21ae27fcc4b9094e1afa7dbc05d19853bce2d985449dbb2b8c32b8ad49caf19544ef4e4d8eba1df44a04e2b83ca4d6a70fc575132538760d394dc8c5f110c65f862f19bd37e639f862685230a445214df5954619844f04de9899e451a6f0d4271b3534b61528d2c9b2f136c3094d419556140c54b4d339326140c4c44d2da4b6506a57cc4b715f1333e26d9490996f421c45293b498f300cc6cb4c738ca219544f74c6f84b21922636c31f2169317652783b914cd30f697e8a80987727ac3308ad8877b0ef41d783b314410ef650083bd152530e661c8a01076a293a61cc3af075a27e261ac75f06ba0d843ae916a98670c0c5004c2388ea00fc226940111320be49f34c2188ea00fca8193aa98371d3c29a4c1983fa30461368a3c97ff110c2484bf5952629841d68a7a97e71cb43b14be982fa010c9164be38e8a188a5efc019088a00ac0a994a697af00fc04f92cd20e250025d6c03f0576483c04e44f389e602542b3952c939309cc24289c880e3053c0384237844e08dc0174141823e05025aac12306ee445c3a94b2980d24faa044c089075a0f14594415b86ae0d240ad4b07812e158c8a24af9805605c41f5817692d314c428b495f83261b660e6939e8d5f1f343c645b18d32139c370457f8b1e043c2ca44ff822a4b8c08844e98c3a390a24ec039090642aa232c31b01d2523a1f3c34d06762b6a185c1c71fad0a4e2a38969231508d614981ed05261fbc1f3849d0f6e1ed40288235009e0c2c3af8c35183630840c58b06861717e43a286b30d5e18743da830b08e60f9c4af801300321ac423284ff09821edc028804f006215fc5c08e3f1c4e37bc70d922d1c010a4e2fc87450d661abc30e87b5061611cc1f3895f00260064358846509fe1304866854f0a061e8c3db823d00a2013c018878f24f2523c57c857f0a1a06d48708b8d1c2e0a4c7e5449b80aa48aa1f3c61d00960c2c1f380c509310f9e1f385b1093612743db830b08e61ed411e8051009608d402780190062004c35786b10d6613a436c818d0136208c412881b21824a9413b82bb07fa020c5aa80f71cb91b668138e89080309dc1fe43e78b621edc3da80510096357420087b7009636346008bff0616013c06784e90a062be41f38d9e8b63126c1858473190217e41858473259a17e418584730e8a1acc30e87b50b62126c3db8051009e00540bc818d170231742bf92d489371e8c3db830b08e61ed4028804f002a17e424d8c6f18da3bfca47899f2599126e3db830b0f6a0144025804f0032004c30e86af0d621acc36c8ccf19a23edc0c38bad093613042bf90e1036a2fa47a34bad8f6a1edc36c8fb7030e333c3d18cd1291e012c185804f0032004c35786b1019e13a4ab7850307ce3fe236cc30b08e617e496685f9061611cc3a286b30c3a1ed42d887a30f6e01440278015030e32dc4cf948e893b1edc18587b500a218742fc86d9093a3c747e981871759127636c87b706161ed4028861d0bf21274780910f2899127636c87b706160144025804f006218743c785f903122f5c5ef94e71b423ee4800849d1fd613fc2818cd507cf004c35780190d6213043d187b70f6a0f9c11e8051009e1acca47856b0a2243840da959b17192f7e0c4944d19ad2f5e36c830b08e61ed4028804f0c3a17e42328c7313a2335c57c46d98f461edc3da8051009e0064009861d0d5e1ac43c785f91872392c61d8df51c56387ca47852103161b642a88e4f2ade11925d6c473259a3fea57cc01900261abc3588bd69013137ca70457f8f0255d2277d587224e3bfa232c30b0096187424c430b88ca177c11a857f178e11943da80510096013c00a861d0bf20c2c3db87a30fda179c34d84ef291e267c0f78808933f05e45c0856b25a9257e02785b118452346aae90fd0db50c2e11a84650afe0044027804b00a21a9402e84f70f6a1e8c3f68b8511a2033ca46853109620c2a468c6190c3a4e9413088d121f919160f381708aff11942e587b500a2012c02780310c3a1ac4359878f0bf2257c4cf86450afe3fec6e290550906113c268941e8aff12746d08d671b9613442bf499f92be1ed4028804b009e005430e85f9133d257e2328051009e0064009861d0d5e1ac43c785f912be2be45d68c39187638f45ebd56f09ca1dfca474bad8b9617747888feb0312148491d8ade95f31ed430e904292bf11943da8051009e00c430e878f0bf2410c2e5864512be40047808551031248924afc9d11e2d19167258df51c56393c2a8852128da2b7a2bfc551031215fa232c7b500a2012c02780310c3a1ac42fc864515f22f5c2328e4b1bea) (ReplayFast.packedGroup 6 0x28cc11c86270d0246bc43f4a338e9a12e425384470d7e32d431182330d0126de836887f85fe291a3e5c74d06f21f2c1d58339263208cc510830313e11f2e17984a7095e1fac567850509f610ec7e347c383da26823b4c74b29791c061fc944a885729ac2248a72883326342248996875f02449b0439985e6110c65c43418e8a3932179c39914fe162c25c84af05e61fec55387fd08220c1c17f830513c228cc50293a50f860fb43cf86db14d229449888779075e0d944db83410f8d0bce20c87010732162c53f87ff154a49e425784a70a0a12e42238445060e0bfc4f08a33274a37e42158a9f153a1ae4353864d03b60bcc3e687250ed6413a380c3990b1629fc3ff8aa5095e129c28284b9060e27846fc8a9d0d721a9c684441988320e6453f858b24f212bc2538505088e1114726945722da1d245289387075a1b3eae48fce88330e6453f87e11546111c2218315062e0d241aa871114a229a418382ff060a0eb44f08a33140a194483683d5041a0a24a5a867887330e643f28399154e1fbc55184b9095e1da451986e10d9e0bf417c89e1140a1944637879f153e2944129930f122223bc49786310e0210623b4c3990b162a6c3f78aa30f861f2c32887688f971f0c1cc858b15361fbc6fa87688f87111c22186c50d9641ac54f4769954607c44ab81e506ee1da44db89110b4624bc3e54399954a1f0c3f48aa30e5210ec0f889572aae244443f84b7005a0064010802b03ca07b44db953b02e20e647b38a68a70f42dc53447c38b1612dc257956f0b7e2a643e18a9f154e2a6c2cf84b9095e1b6c365904c8f872a9c54d956f1532167c25b84af0b7e2a9425c84a70fea56ec3328a9d0d721a9c825458babb6577c55195e10afa0dc41bb8a7f03e2255a2bed5d515462a9c3288447088a10c43fb95d7122224744779103270e0eac1d78a69062e1e0c2be8a510e921c941ae88ea8afb0ebc534878307562a9c25c802d00320084257802b07860f04a9d8a050b160fb43e186e114662a74637857d153d0ebe1d683af14a21e7c50255e1abb6577c55186510fc61fac5528a7f0e520dc43b3891d220600b400c8021005607bc0f3953b136e0f249c24651888e110c325865122462a7aaefd5df0fce2a9aaefd5df0fda2a92aefc4af0972576c9d287c50db62a7c36584a70f1e37e454e86b90d4e414aaeec30714fd576eaea95d9860e2782aebc7670e5a161c54b555b888a1d2caad55d583ea29faae9cab11546112456c55d192ae11244b055cf8e8a1d2452d5587888e110cac355cd862a572e3a48724ab931bdc7e35513878227f2570cae12a2629caae3c6a914b529f652f83c114392836208840d14f926b650e8a25141226b4506837106855716541859f1529559eab389f2ab870064015898d02262e022c3c4450b0d56f63a395bcab831d1c72655bf88f236caadec4450b1a14da775ceeb132556ee22384432b62190aa81c6cf2a05559eab385a3135156e61b0835528ad559e2cd859f2ace2792adbc4450e9e14ba97ec23925f92aa62978aa8aa7b54f44d055b58972129c35c93190d7d504e353953d077e29ca8cfc4b9094e111435286b90c36504c36143df897212dc2538447088a12bc0158175233e0f7cad48724a60300fc980472f8e5e50e2a53d4a713e156ce63989ed0cc22b8a5facc5d17e90856ad982150d4e2982ad9c6a713e156c625c8019004e0084257802b088655748dc86daab5f111c22186a715b2296c1ea864b22463b72ad6c9f907aa2872a9ec02d0032008401586a72a794bf622392fca227111c2228315222555b64aa8a4f151e2a0cab68a80ab5742dc62e54e794020f144fc4c5da9ce3172ad4c75b0eba1fda8d9c20d241e08b435391b29dbb3b74ad2c64d0ca22b626fcc6731bf1563e27d86fa98df111c2218c6eab0f09643378646aaeb0d3c1af828caadf12dc22284af088615148c581350b8955b607b8b54a8730daca1c82e0aacf111422181350a99555e1bb8752aaa30ddc1b78a8eaa871cd43948a5eaa83110caa14549888a110c2a451b395ba2a2c56c91b314b554ce9fd8fd89bf312e425384471bf21cfc11886bf0c45483ea96920f144154b635586a915b9543e5518a6914a20ee45a84ac58b422b12a81c6cd15cd29063658a40a9cf0f141d98a4ca9930ecc53a54a793ae0f144ef54538caa2b526fcc4471bf138a62108e2880e3037c03846ff8072514a34ec69d0dfd4b0615192c09e7b06ac79e512b86d244aaa50c4412aad24e62658938975f0f1c5d75289807e113a30bc617251143a61bb95a487330efc1cc4389871243a2986c4e726f539262618e489e7f013479f427b85ca09ea929c4ed2acd216693c925281df2164077512f89b644ba03cc00100f147c634391f0995312a465451a380da468a4fdc43f13f54776255930ca0534f048ee4b878bae2e1a511c181144540568149014843f0ad410f53a5888e110ca874a77811a124a148ca7705222872109c21313d6275c10b89ce95574e94555546d888a1d0429b544d970225d2a0fc1f503da264aa09c5710a6d38a625c84b706ba1074714540f888a24129f5c455203d4f9e22a8abca7b32ad42248adc947f28fc17d89eaa5c72a9c5708449156d1626222858925c54f162219360a76b28fc2248a369387270c22489b8a74b11245644eeb94ae03e45554ed5ab1e)))) (q (q (ReplayFast.packedGroup 6 0xbcc06980e5049e574c1f088e127b21fac61e8923088e110c83687c2924712e425386b90cbe413c35384310eba111c22284af12461b7c3e6830713d646cc12b828906920dec8da49238972129c35c904f0dd64142470c3e101a6093c1798447088619e483687eb187a1f0e17f93b48d8f57444ac4525a1e24e021f0c0d301ca1d7422280210056110c1f089230cf21ffc3638c6f04b210841c081f10fa638ac1b1424f81a612e425380e50d720bcc257824f0a0a23cc3ae824f01ca1b1c223844507c2034c491867918de1f3439287270ffe07c417987c312ba2b644b08ac92aae13ec48d88e10a4a07b44cb495d8d4e1f0e06980e50eba093c3638447088a0f84491867918de1f34392874f0e4e1ffc0f88ae915ba259c5308607287203cc3e14923895e129c282839887c3034c25384af0a0a0bcc22186831971093e17980d3088e110c12783590faa192433c83e0923b247423c84751b6d24766d784832025093e1798443049e1b8e2f39360849f034c179824f08861b8c34183e08dc70bcc221828507c3179c65c424f85e6034c07283e10a3212e425386b9088e008401584430bce076c65c936124861a0c33c824f050609f404586490fa61b8c09c81b711e6247423a931d263e3e6248ec4430dee402a479c44317411f2e574943914c11da63cb95ae87c31c4422284430a5e48042f08cf681cb1f8c07280d30eba0bcc2538447088a12bc28283e10d8e57048b68aab09f63f1c1d690b708551b1e25784a70a0a174e17985498886480467b43e181ca1d743be83eb01a60bcc223844314b6112452995c121920bfc33c906d145103963ae877d07d60f8407287e5149d0fae22384452b990f863f28a8e81cb034c17980e52b821f9461e40e585e6197c06984a7088e12bc221831706aa1c443f187e5261e14145438a67187a2a2c48c8913219213ec07288ff21f219e4076864915ae1b1430386fa81a7034c1a084a7095e1f8c28282e1ab2233da072c4450a6e56f43dc8985076e3f1a069c447088a034c18e80e503ea0f8417083eb15621d2c876955b08090fae17083e107560bcc06984450cbe2d441f580ed18ea2ad21f5c2f301a603940fa83e107560b841f5930f07aa2d44489820d11b2174c17f85488ba70eac2fc84b9094e189435286bf05961b0c4e88e428a934c3c48e9103122623645a880ed07aa083422384430a9218a43a58a3720da1a0412b81f312b21b1c4dc80b72251152622384450d4a186c8cf8a4721da1ddc53543eb888e2a4c540865f0e964c3c1ea8b511226083407688d90c52467c31342e187c20eac17980d301ca07d439d85d30a922a3c32f82e116a2244c29080f911b20e84361898514ce1aac1f58a008a930bcc06980e507c2174c223844305fe0c1c1828769143a290c4f7906d04ae08c4571838512ca152487d938a870b022c1c245498a320eac00c802b088652644b280f70d8e27142a48ac108aa3c223b4c73b0756197c1708b511226148407b80f911b20e840f98947127a0fac4a845d387562ba432f8b5101ee07cc4b343e185e6034c07281f50bf2174c5748a9307c20eb485b8a7a8ba707d4223844508861da454783c50ba6176c2a28ac11f7a115417f8ae320da290a3c8c44524e1174e22185d28ed30c742fc95ab07c3110c1f08fc70bc2110c7de8fc908f211dc6c78b510192274470d46338bce174e7e383e188ea3ef21e6c31d079a539a1d2c2a72395039606982f3094e12bc28287ff01ca2b3c27d831d003200ac0f8896703da268408880f31e1903963ff84af094e141406982f3074a2b3432f836b261e244c87c83e10c6607c44ae80e5079e507a072c29f0e6a0c742fc84431f8e0c9407284750ba611440528e188c6712e425386bf14221aac1e68fce87c34c3c48990f906d61cd418e83ab064a174c1fb83e1142229bc35595228ba703b42098eea8af310ec3ff43a585e613ec3ff843b0749104e25b8768874b1ffc25784a70a0a034c7e383cf07720e940f68980874b12bc25385051f8e1ffc3ae82f3088e111422183170f0e43b41d2874b170632e481691210f2e2e82069c2f30f96034c3f584132a86295c52f84fb0cbe1d8c48d88e10a4a07b44be45258af2174a209c0d30fd610ec1bc874d095e129c28282f300320084221833904660ebe0f883ae81a71d7420980d30a4a293a069c4130c66297c209863305e6197c06946338eba1496223844322261d343e6863304724c6429286268c6726dc5194525869a0dec81440d38f96104c06995ab0c6608c485b8a4d0eee54d452340d38972129c35f80d313f1104e3e587ff0826293c1798a5f0cbe550c1b887671226236445e83ab088e111431988f30eee2934876874b14a61494361857b12fa0fac381c30513f114965298777149a1c0c355879113f214941f5897d03e63b52479c3ab088e291c35286ab13f208c4314874b14a64e3cad0897c8c670c1c4eb441387561d74179844722261d343b987870fa21f344db8a3307f24bf411c86a50c4e192c34091af082628bc5238a4288270bfc5478a67151a261439484130f36248c494815f11e626d431985491505291e394837126121d9a4dbc75d22261f346378443088e41b44db89d3945e0c1c4e949b78eba444c3e68c6f05fe0bf44ef47cb8eba111c2218a6122261f2c54987d10f9a26dc43fc74d088e) (q (ReplayFast.packedGroup 6 0x260220cc7e102a2192c3ae877d07d603cc223844508860eac8b687b907fe124c0468c57003200ac08c8a2b14a625644c68ab106d22d3a127c0f30886093c0478492849f1a9412795532b81104607983d18886124a1ccc44314ed093e079844314ee1a943ae877d07d600640158117049e0e641a086b300ba31941508a0913f203dc4a343998eba1a941cc805d28ad0e6612787b50eba1df41f582130056006408b828f2b1a3b546329456851f1d7425b802b07fe02940da81df02ee0c5ca2b424f8eba1df41f5815121521a94a2b805d193105465ff80f387320bcc221936101a60064010815101220e1c063873d0eb603cc4a0878305e612dc015877121ba1e9c3d2824f05064a9c14781750eea10620a8c0d305e612dc22284af08861fb40f1815107a103ce06982f3096e1114257844306ae149412780c3061a03cc3f681e307a317148c587f881e70d541a983150972006401084af01224e9436d82f118a6252c4bc8a292b2203cc632439981a61f840dc424f83de077c0dc80d305e612dc25784430fc21714ab787f88373034c1798019088a008420883d100ee031c12781e903be02441cc876b050619cc84588f3241e0b541d5853305e6270c61e81b90d8d093e1798443049e32e219ec4b7095e1f3c2df424f849e0f4406984b7094e0064010863301220a0c402833d1e7a2f7a319c0d308221d6c1278743088e111418a872507a20bcc25b84a7095e110c0a981e303e6022c48294bb067a223c2e083cd26d623cc3e390ed080e08e49ec86331879093e20883d1018e034c17984b7088e1114257802b0886093c0a981e303e632e4a5d93a302e21dac2e0936b0f8e43b42028b810d01093e17984431972006401083d10122034c0158111274651b417984430ce6106476a824e88230bcc25b84a7003200ac22181f503e207b42ca843b082204449b081ed01a607d495184b7005607940b884a70b2a0bcc8b580c71bf22e0420c4411887607b40f880d307060bcc00c802b0e860cec2088112925f24bc23a84831b5524beadf900e9223279c4f285a113511a769528a92879b187434e43c187822a4c1e68a4e8783244453083c1144124461e394e691c32a4c52783cf13091a064c789930b4225aa319c6a707c30c1c4f543d1a78a0bca1d7c625141644721a1cfc709022382142d1051a0d093e9ce8f0c81cb07943e340d381a6039412783af12220f4417980190042110c3a28285223a0f849b0834329ed174e1838c328b1b25c4183898487c312bc2e9434385e60064010844326c2054c04842858b1a093c34093c1075e0f4406984b9088e12bc221919b0d4a1ed43d189bf28ae444c1aa805d0c921b8417480b706ae1114221879123160a143f88343125e0c044d64285896e12bc2e484a70a0a1f1c680424f8b1a0ebc48883d101a60bcc25b8447095e26d44db82852236093c3a286290c661ff4ab783e08c6726fc3f884b70056110c0f781e70c6605c486d8b8c937f0d741a99456936f034c17980e5136e1ff422186e2937732bc659945693733ef415d8e2e936f0bcc25384af08861fc42829360936b16341d783d101a60bcc221861d050603944da86e30ff91c0e38183d5075a544a4dac4a7095e1fc42828c3b2269163606980e507a20bcc2538447095e110c3a28623136a515c2c690c8936b26d45e38d1e936b111c1e887450c4e0ebc48882f3094e12bc2218233136a1fc42828cb8936b347c22184770cbe32ac53e8a8e925f26e44f14343951e2a045418a95068626d21d7c0d3075e0f441278745088e1acc314823100320084497809103e61ff24aec95d136e26e64f789e513e626a41a1d0df068526de17e8307145d25764f18a8105f628da497c2f308864d8406983af0bce1ff21d7c3d1088e093c3a286b30c5208c425384af0fe2141417980190042110c1d7491181a62444072492383ea1fd21d0c981131a268429083a092370bf44fb491181a610ec3fe83d10e8a111c3db86230c52179c17980190042110c0f990cf26c10f862df81e50f8e0f8233fc44326b90f4625783d10ba7129c2c6c5e70a0910ae1098fa487a30bcc221936107320f4421585d30ebe19fc141808b06a200640159377270616343dc92a68ba7174c1e8842b0e8e111c22287250f4a4dda470cfc708ea3f023fcd36b0f8f168c5698ac51395168e2d189bf0b3e26ea2d1c5a30b4e2aea3e1caeb1586169c4e3442b81a60f4417984b7094e10ac3fc81ed0b2a10423bcc2032899104622184108857110c0f785e5082314c45ef936087c3110c9b580cd26e10f4606992e32ba60bcc25c84af0cbe093c1e88c3d06e210441f086c527fa1b843e184492a4a2444489892f21f21f1c3b9877907d610ac52983ed20ca28223e1c411155a2fcc488892f15c20fb41828a1487c3034c1e887fd0bce034c1f095bb05e64b8c22187c3202a112448d43d1849e034c97182f3094e12bc22187f10a0a238422483d107c256ec80a891b8d962aba1e8c2f32ba6093c06987f111c20f4448990f9123223fc2248aab0cbe1b14ad8958f0d061aa43038a0903e21e7c0f686c714a6316420c48e1aba6093c06982f30fe212bc25385050cbe110c5568bf3123620440f886c72ade509c1bb814915791f0e06982f308860f84add90150d962b521f0c68318de19e2127c0d301cb1fd40fa87f681a7) (ReplayFast.packedGroup 6 0x3cc065802b01821d243a38019051e045c10180f301a61ec43d9874508e603940168443019a04ac24b864b05a6091c17a82172aa20a4456c8aad157a048c88595ce8523110c303901d1b7e49947224217929a251c10b8960851f03cc06080e501960a3c3d982d2851f03cc07280c10e8e1d143a487b301961ec425b802d003200ac12381e303d205c408c8778818303cc10180d30a0604ac3fe8e4d01e6080c06980e5051e123c239878f0032302c69080392376327406085f90cea4ee414f868d11f1030610180d308e6039469080f3051e123c60591bb193a110c672805b007200648c98c6b04ce0a7c04091d3102e30b484380c1199e3132147c44306aa0064013802100560a3c8dc8edd1a3904ae079820301a6140c25b87e5095e55bc2df84730886032c06281ed03ca10ec09587c71ebe390480c8ebb1f960aec0c08bd71a650a3e2238be284071fbc3f0828f0e7a1d6c07280f30972129c2238019088a12bc3f6916d0a0a0d241a983550c464ea43b891930cd61b6c06580c505e20b4410191ca851f03cc25387ed095e14143f0873d096e55bc2df828f27520a441d28fcb0b1a571418395668b1b2a1c18389e6874b12dc01583ff02ea1cf425384af0a0a4ea42c683a51eba0604299c0cb1c7d0e960c2818d01963802148c73d01e6129c3f684af0a0a4ea4072862307fe00b4148870114750a46072802d003209142998644851f1cf407280f3094e1fb425785050c460ffc3ad80190f4a093c1f583490ee219dc8c9828f0a66084c3638c8e851f1cf407280f3094e1fb425785050c461e94127801906921dc433b91930eb60fac23983ff096e164428c80cb05a60a3c3638cf128010a3e0168019048a0b4c10986c71c15039607980e50a061fb40694151a3960a4418289de81cb03943be875d07d6111c22287e50f6a1ebca2b90ed26ee0524363815114560a3c2928a8082a30064015942b25e905263db89ba81cb1e8c3d780e5049e0d243b887a301ca1d6c1f580f3094e12bc28287b7097219dc33890a90d7a032c16640e5895e1edc3da84b70ffa55bc2df814928ae039468d4149a6ee03cc00c81f1019607b409587211456570a0a0c08f051903ce319814124f203cc352955328ad03ce0a081510c661ff40a480f307a2023c1d28019005a1cf431182430e020912311c4470ce2188a1d2c14102a218cc3fe83ff074a052440286cf20ce1b1a1ffc3170f06093a1d2c633028249e40a480f3088e11141ff87b722da0d4c1aa8d0903b619cc174808f0749191610986c71ef518ce0f681488b8b571c4fc4411841a18cc1c98212829303cc22194f902910f0e2ab9090829305240a08c250822030c3a3851908860f0c3d2894119d230c467d8c2318a10f0e222830d0a690bd67738fa1190238420a4c14102a212e425b84af0256052435287a30f6e1ebc17a87fd03e207942e283c328ae1d843af93fd0f8e381469d89a50d9626621e1c019062a1c849ad8b810c890bd600c824f00ba1c849ad8c6519fa2e04290898c825712dc015812b02ea05c43c181e5049e1ff20a4c0f302a2050489a814917be1dd20a4c08d011e01dc49e897106e6264c4d293772ade26344c7859f024605248808764828303cc25b80190056110c1cc81410e92161c3f683c307f61e7c0f7811306760d441f587830f4a05d424980c705ea2e0418389708b6b07bc08943ef9f8e452470d43c381e605040f7802b073200642c38113222a129c0548749096e0f0c19d835106f60fac3c187a502ea2e042c643c38282161c0a883c3062a111c222916d0ec2079c18289ac878705040f780f305eb00ac1cc80190b0e044c88a8749062a111c22284430fda2a3c17a8a830ec2462c8b6834f06750bd64aa8123130a2a0407a8f2685230c0417a8a2e828307bc0798399003200ac22181f507de044414887832a4e26344be8985127a1cec1e18365225603dc438881107a201dc0a0932b12d616d44c742918056006408895271daa0fbc148866f0f4e1e949648f0e8cdf00ac00c81112a4e3b541f782910dee1e9c3d187a51dbe3f3c0c28f1e87df006401583ef03e60444a9386451daa5644632464580560064088898d12fa24f4ac880f718c90fbe14881f502a203cc25c844700321114257802b07de4ff4ad886db128245b433787470f6204641e8858d018e2e021f7c24f01e6111c00c84450056110c322836106b22504a2b916d0e8e1d143d8811909260a4407981db011e031c20c8b81296e0fba322c24f03ea05440798447088a110c32481e70bbe17942a2849326ee106404780c30e8a25041ae82f112b9106622184910926023c33d43ef92e20bf44bc4291896e00ac322424f8eb61cf44a041518832093c0a8875d0efa0fac07984a7005a0064148808f0cea091c34091352a1202a40c88c3b07de1b3c363cc3914ce544c526468181e60a440478419049e19ce2538019226a069c054429185220eac20c875d0efa0fac127911d0c66084c0a8864b088e11143f0916d2b5a0a9c684429188321d743be83eb049e4474319821302a2192c22384430fc219ec83690b70ce63f3c3f28c3905221c0c53346738832110c223824f0fc205443ae877d07d64474319867b20da1f941d24633888e497a299c3ff2895106620c824f01e6110c24980c705a514961e1897d076229321e1c3c3075a))) (q (ReplayFast.packedGroup 6 0x1ae425b858f2089109e28c83c10182129c25c81bd0d7212dc2cb9044878f0d1406082650ed612dc25384450a5e14d408485950c8a17840dc43c1818204ac34e86a7037a04ac1f08a8a84cb0d140de80c10256111c22187f70cf641b41328a3f151509961e086a7068a06f433d862d01a6030409587ff0b9611cc1e3842707ea018413284a7097206f406086b90b6b076c75f44278182099425384b9037a1ae481943f5899e4e5c9a4845a878f030425384b9037a1ae4221901c850f0a1c326865b13d90d161a283bd87ea009c25c84b7094e18cc1794345837a03040958019088a0084221847301a606e410b87e70bb619fcadd8545012252e41a283a1860e30f21ccc1bd155e112456a41bd837a19bc25787910732099433886dc873306f43a584450f220ef429a80ed0cde0304095844303720e6424986750ce201dc3ff8ef307820f1c18389ef13ca0e844a143c7825619cc54743c18256030434e43bd8cde030409587fb0fee178433881b8868b12e425786db088627cc4f289ed0d964faa0dec66f037a099433885e7042d0b0e1838a8084cb030409580d30a061ffa0dec0c1025656a43378447088a06e433a86710cce1ffc3fb86451de606f43a6911321da1dcc132834505862a3c18389ee85874bf4352866f018206e433a864b02560b0c4ef89db0766291a161c72925fa1a9411c874d018206e4322866f0c96006401582c3122623643cd83ab0b6a0cfa1a2cbeb018204ac5498ab512ce27c45748ac315ca29ec1b8872d2aae048c128830f26410996060812b0cde06e433887f7037a111c222874d21da1ffc13281ef080d099622380c1025619bc0dc86710fee11140de874d21da0994ad491130f9e110c3e688e30ffe19142e584730bf200640158fc709fa22d444d844f008616d47774265825603041de8a6714f60f1c4fe41bd818206e4095866f0ce21ffc3fb8667068a06f439d90b6837b030409595a90cde06e433a86670ce21ffc3fb86451de60e2c1a28265088e1114876861b0056006408b85b9037a0f0438180c103721ccc7e341bd8f0e06f485b4265884e0c5c25c802d004212bc01586df04ca444491a473b884e1e1c25c84af0fbe1b7c0f380c1025606f40f7840a8e07111c060812b0cde06e433887f7088a0d148768727084e1e1c18b87ff0c8a19d41c58ef30cce56a401680210056110c2dc8493027201dc1b1956d04ca06f42e98305139d06f657c81bc868b00ac06081b9025619bc33887ff0c8a006408b872f0e061cec1a28fc68e771cbc060812b0cde06e433887ff068a1cce060812b0cde19c43ff85cb0fee11ccad485f91f9e1cec45a889b089e1ccc0218c5b0c3e1ba477b473b88861ba427e939709a2537c7e24733889e42fc0218ee08e071cbc01580c1037204ac33786710ffe191400c81170b961fdc33a84732b5217e422284430d4a42a43818fc700ba44843e787cd11c613f445a889b089e010c0228ee08e5f04ac0608bf48e07030433781b9025619c41a287fe8e0312e425386bf075d19ce3948a8316aa2552337c0190042110c33782f301a64d7439f862b21a60242337c3f5097212dc25380270c67033451c43f58182110c24881b887431ca45aa42038972111c1f88331196904ae06081f5025612dc25380190056080c0f68595247614c219bc3f72895085e06084a7095e085a147c445088616f42a24203896e129c1fa85952b6d04ae0fa8633051e192c10180c103da0a6c337812b156a2ac44c687290ec6244c46c953f14d60f7485b412b84060a3c31980c1096e129c2c781f1025607b414d866f1e26192c22384450a4619cc4d0899d17e6244c19b88d9132e1d34876910907560e82339c0f512ca2fcc4b3891311b2259422384450e660cdc4b0953f0e9a43b44a8466f83da080c0f880c10cde19ca340c681131919be1d5812b096e129c2c7802b03ca05c47b3866f0d023c4a367c6b90f9a4482340ced5127a03dc4be467383da07c409580c1096e129c2c7843108763bc476a8e2082570064015812a8cdf2ad44c683bf14d5191628183988c671fa4101442ba23a189421543d1811a125a1d2c2570dbd0a6e14d8ab5134215dc567429b967a387c4c6428f887607b425b802b03ca05c400c81f10226030425381f50b1e0e9410184310fd2034c1788b812b86507c8cc89a1127a26745a28575023e0a6c14783371416265a1d2c2030fd2129c25c80c1096e3fe435c81ed005607940b8801903e2044c0fa858f0862034c21d843d26320bc45c0919905eb24f408f828e85e3110c06580c70929080e0fa820285a34bc478c42918a060f42101c0c1094e12bc10182178a0a06e2101c2170732085c06084b7094e163c00c802b088607b4089820309250a3e4ce893d131a505c4be4203886212dc01580c7087607b40f281711702570ca0f820323310a1ea2989ea842f030425b84a70b1e11cc25b80190056032c0f8843b03da079408981711702570c4b58d330407269446089a0825707b408940f3888e110c76e912316ed039607b872e818303cc10180d30a0611cc22384450886030439387470e8a1d24072956f23161514a1f87e5023a0d3c1ad835f0b361f4c3248edd018a033417884970cf60a1c106812b12aa0bfc4a5412b89ee55440958a572abe3502095c5d111be24544209305028a2ac407b8a5e81cb) (q (ReplayFast.packedGroup 6 0x21fc54941358602556c06981bd128204d406087a50ee6085c222853501da04ac13285710972006401084af0122055c482814f068a0d1c71487eb06c655747f283658de23fda1a3c0c1088e11143fb90ed080a1a7462e8fb4868b030425c84af08861fcc3f394b90cca1b6c1b2834515862bac1a38ae4868b1cd41a243658182110c52e8a5514c60d1e22a86cb1fc50d161a28347078a23821a3c79d280a16b21a2c36506ce277a10bc301088a06f429a812b01a6099425b84a70032008417982170372250486e87a50122278408485950fe65772180c0d304ca030425c924f068a0bcc180434581a6099406084b9249e0d1209ac445095e110c2a2918b026a1f3c8c241bd81a6099406084b90e96493c0de834591e60a4637b8fe4837b1d043a7874b0e8e1c9c38482650ae203045528a9d037a29445518657261e246448988ed213904ae148874b0e8204aa148c0d304ca0a3c17980c109720a449278301837a3fd2148c0d304ca0a3c14882f3037225043d282170fd237e4aec8a7e8523034c132828f05e606e44a082912b76192c1808665042d0c060698265051e03043d28aa50ee60bcc2b884b9249e04ac54e81bd1b464e9439889e10f3224a4445826d0c1d0a460698265051e2a9c17980c1097212bc54f86db0d963694148924f037a4022148c6cb0182034c1798265037225043d282171bf2278432a90070522402430e826d1f190a460608fec842f0bcc06982650372250410b829085e7030425c84af0ebe1d749fe8a9f154e0b0e3658cde85232a8c2b887730f4a2a943948799125224541ba89e10ca21d9c987837714a2503c4ab428f8182110c6f042178e96034c13280c10372085c3d28ccd1281085e55184470d4a436432584450e9614d407680d3154a085c355955b140a262497e8a51079e2d420dcc0c10371085e07684b7094e111c2228aa50fea15fc876950e8257034c13280c1088604ac10b80f308fe335c0de4265894e12bc4d942178256034c06084af088619e436e875f1bc206f60608a9d0d4e2a943a387a5128206e6ac88cc28257034c06084b9249e3fd2069c0c10972129c22293770f2214bc29895b70d721d040698ff50256483c0dc820d01da1c9c06087cb0ed23fba0dcc4a709721ae400c802b051619e412c83852b424aca095c4a709721ae4060802d0032110c12293dd0d063e94a869005042a2a72069c4450a5e1d043c880c101a64f743418ff281a711142978741094e12e49bb87910d7214c406080190056022c95980d30ffe0cdc9078ff481a714c4222852f003200ac04581ef2565030613280d3011e030410b85e70371034e13284a7097206f406086b9088a12bc221812b05e6034c0dc82170cfe4e943f385db0bc21dac36d94230a8a14bc1cc93d925c61b2c35393e7203d04ae1488265018204ac10b87ff08e619dc1de4265868e0d141478217091e030409582650ed61fec16183c1094e12e40de86b92b5212dc221901d1a4236fc4a0830100b61f3c3e6858f2096414c82284d70aa20e840628ebe8743110c80e80af252220b21a3c12b01820a3c3fd82c307820d14132876b094e12e40de86b92b5212dc22181db1a1225043e783010b1e4074822904b1d7e40cc187c5cd2a090c0622380c102560d14132876b088a0a3c3fd90ed0782129c25c81bd0d7256a425b8027095e14bc29a857f295a1cbc7e7428f851e0f1c180428f82560a3c0de83010c8a0e8417943018782030425384b9037a1ae400c802108860c04179809128450c0622184a7097206f406086b9078240742e582c30a06076c81995051d7d0a3e1e083450182099425384b9037a1ae425789eb051e1f9c4f9830113c61124179866b0db627b43659052860303040958265051e1f9c4f989f1037a27ac39889df07820f1c2c4894312e20dbc1e483e4851f03044f881bd13d61cc416189a90256277c1e0834504ca1dac25384b90d7212dc2238445042e1fec33590ed051e27b44ed89e50eae17a4187877707663f3c1a3892910f6141c4f1852f191614d2161c3c1068a030409582650ed6129c25c81bd0d7256a425b8447088a009c2578443036e109c2d387fb21da16e42a28301058627c44ed891113c60ecc69c852f0a6a52b47e743018c6616e42d383c1018204ac25384b9037a1ae454385a120950b0e31985b90b4e085c239842707820d14060812b04ca1dac25384b9037a1ae425b844506020b0c2c694010a5e14d42d08595035e3942319c12b088a110c2dc854515060c1c4f245b9825603042d387fb036e0d14132876b2b5212dc22284af088617043e7918b06ae25022d3c0c104ca1f9c21381b707820d143b584a7097206f435c84b7088a12bc2dc853b0b92412c2d38ab70bca14ba2dcc5cb068a09943b58445088618cc2ed85e10a8a2aa2213c1bd088a110c21385b90b9618cc2ed85030a8a0bcc2248abc8c67110c25384b9037a030435c83c1203a23cc0ed90331d7e54c49cb45b9884e146406084b7094e163c09587fb07820d14132876b097206f435c95a9088a110c8228d2112821f3c2a28ac30aea2aea213c1b70782030409584a7097206f435c84b7095e14ec21385c1209616842c64427884e14ec0db83c10182099425384b9037a1ae425b84af0fce172482585a70f8615ec0f789a4884f146421381ef0782030425384b9037a) (ReplayFast.packedGroup 6 0x3e606980c1003200ac08c81110c8a3fd425b84a7088a0ac429787b50b2902f60dc81470c5a030425c84a7088a093c1788c5f18c23c0ca2b815b0d720af430d8efb017a03e429b40bd8886030477c84cf094e12e462f8c6128ae1ae430e8ee301a611cc25b85971dfe0a6c2e584fd1166421c17a8d5d017a38348a38dea817b110c0608ef9017a48cc72e42f581a611cc22180c11df2133c25b8c5f18c2515c25385971dfe0a6c2e584fd116e206c85242f18372030416a8ff481f3034c22280f90a0614d43a5841885ab11140ad82910a6a0ac625c84a70e8e1d2c35c42919daa1a020adc0d30c8a023414887a30f5e056c0f8927912810a46069864503e21ffa127c0d308860f440dc80c1200a335466b94570972129c12782bd0d71093e221849101a506e612780d3088606e433a8265811e125a0dcc24f0c5a06e413280c119920d02132c0c1097212bc36d82d28373093c352844703721894314874b04ca0304148426581a6030425b84a70a06123c2c78fef1f0a366c13689f113ce15d44f141b998e6093c35280d3018206e438082650dd60bdc30f8ff68373034c06084b9095e0ac40dc8fed27fa187c1a342b181a6140c3ff843b01a6140c3ff86a525fa07c415842d38dd63fda15ec0d30a06030425b84a7003200ac2ca811108260a6c7f742b181a6140c06084b7003200ac06581e503da05c40888dfb08260bd44b5424f8c5a0304ad282bd05a6483c19b867b1f720ac43fa87ff216e0b54106824f03da504a16ac6a501a60bc416a4337a41e1a94167920f01a608b420c920f0d4a034c06084b7003200ac28187ff066e07c408880cb03ca05c46fd953c849f56940608ae915ba27c4395824e86cf030c74e43458e9239343fe42d38dd60af4ad286a501820bdc1a290072b621f341f5813505a610aa09ac0d3097212dc253802702690b4e06982f105a50d1e06086f71fd50d1631680d30cf61064069808f04ce03047fb8d9b088603047ed80d308e612e425780c501963a5c713833d806624da180c0c119910af60608447088a0af437582f7199245b217bc0c1097212bc9fe8cde85e7034c0608cc70a0649e215ec62d0af20ac606985030831051e14f8147037a0ac4a9682c28573030415c82bd1eed0ab606082ad26950b0e0608ff48563051c14f81bd0182111c22282a719b2336c8b69460851f0304223844519223ddc649916c849f0bdc2f488d30c2108460608447088a335c66a900522da0af47dc41bd8972129c35e4147853e12e4253824f0d7e093c0a38267053e030400c84450f4606f463993b90c3a335ca4741bd829203043db87a3053e12e422284af21a206f4890834106a24ff466f8c9306da08443658a6284cb111c00c8711277218a20a3c147049f03045ee421785623eea0a3c147053e034c06084b9094e1afc10b867519aa335ca2b42178972129c14f86bf0292006410b93b90379085e31680c1097212bc1a094570db60b0c4f941bd81820aa46484147853e051c0a5c64b018212e42538447088a12bc63986bf21a21d143db823302964ff4ad894570fca43b43638ca682970304adc864b01a618bca2b83490281051e325829f01a612e425b84a7004e0ebc09ac08f147104760608ff081f312dc2538595023a3092069c0d30bce051c06080d3026a1fb43f380f90972006401084af051e052caa08091274a422c36d8fed1fe9051e0f980d2826b034c0f980c11992333406980f90972129c00c8445004206f47f9821709ee0a3c04881350de21bdc3f181470d9e23ca10bc0d30182179c7f241bd888e110c325865f0ca6198c571912313dd04d60a595410972129c25786f10dee051c47986db28ae409a069c0f9094e12bc28280c11fca034c2a48ccd28ae1bdc47940d3894e034c06084b70b1e04d43ff8fef02af07b414d4135894e12bc28280f9029655043b581348297030422193e32a6504d63ad80f9094e12bc2828549051e12e400c84450042110c4a081350f9e1f342a28147029623cc35c90dd012218ac33280c108863f947ed84fb18362aea0a5c0c10dd23f9209ac7fb07061dc40f88134828f03047fb4135894e12bc28280f9051e030425c8019004202449d2908b1fca1b6c47986e91fed04aea818a41149103e606984a7095e0bcc07c858b0a0a06e44a08a9b152e030425b84a702561df4552858f0aea3fba095ca9b01822a9cab78a99067a167c7f840f98e221c2c07c824f0e7e051a07ccaa301f20dac52887490e9a051a07cc70b05e6034c54b80c1026a3bf40958147222603e20a3caa5018212e425386b9153a1a9c7fa413581822a8c3938753026a3fcc48988bd123223b417980d3152e0064222802b088603b429387050a0e051c54c8aa50a8a50fc0a5811715361d342d9857d0d05051e09a870b0e4e1c44060844700321114015874528ae45b41f58a9d0232182c30886a9041a419c5024135954619446fa412b8e160fac07cca5101f203dc4c481e912ad047622287470a6e1e944a040d38182034c13282170a92333408e80d3037a25043d284450a6a12dc25381a50b29047606981bd12821e943b98301088a14d4076812b00ee15c422380190056556c09a8df9011604441bd82330672189c31483ab0406192c33486a50fee1f343e8887d023a055c36189291082051c4b28a4712a9051eaa8814682af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d40a4811d0e7a0ffc01680191106434c7da824520ce14920a4c0c1017a1f843ad80d3097212bc3358cc90db6515c0a3cff70dd63fd209ac11d017a0ffc060875b01a6111c0168445060245b409a867714761b1c7da4135818202f425c811d094e1af43f080d32b7656c409a9005201204ae143812b011e4cb209ac0bd01821f84ad895bb023a034c0168019026a090c047932d0256051c8038a190c9a285209ac0bd01821f84ad883ff100a1b1c7dd86e71f71047605e873d07fe1d6c06986230f46052435983eb0d8d03e607c8315017a1d6c3a1894101a6030425c84a7023a19c433586b91fea03ce07982d2823b220c05e40f9823a02f406981351bf21cfc31190b501f104d6069844304ca008406082871fe5047605e80d3018212e4253802d003219c433b86b9048a3fd47c2821507c103e621880c11f6a0c1ca5340f3897212bca7d402b817a1d6c06980c1097212dc253802714723fcc664808f050e1cfc4a04021817a1d6c06084b9094e111c00c8027004200ac22195bb2372190c1aa87cd12821cfc7f986b90dea3fd205ec0d30972129c22180f3023a02f407c85030d72199c24840f9823a03e43ff40bd823a03e43ff80bd15c603e45468371023a2b9439480f30d4a12e425386b92b521fdc3a9891311b204d488987730f0e53243cd413581f2047406987f7094e12e407986b90a06110c0a58490823b03e407980bd029204745468135062a0c5c52e83ad14e904d605e811d026a2b2c07980c10f5e12dc25794571c9a1d848bb8ae7157e167c6694135817a047457180f9151a0dc407980c10f6a1a9406984730886172c32285030b0e1f8c4b18fb7155e2b9ca2b8761197e0bdc1798cd1157e136436486ed0246446449a93b6823b04d407940f981e603e408e81358ebe04d208ec0f90fca02f457380f30fe2047409ac30128ad047606084b7095e1d848bb8cd303ca168a07cc0f301a612e4253811d0d7e1ae409a814b02a203e40ad95b281f3047425384b901e6030435c813502961fac3ae86a5096e111c00c8027004200ac221864323721f341aa89410562163c0f6829b01f23bfc0f8829082a3047425384b901e6030435c813502961fac3ae84b7088e110c66a81510c861f344a082b10b1e055c7fd415181e604d405e8ae514ba05441e781ed1331054605e8ae3018203cc08e813514ba4c3c48988d921f20dac57287290fd62b2c25384b90d72052c35f86a52b463ee41928aaf07ee03b4209414b81e61a9405e80d3088e1114325861b0cce43b45718ae514ba29d43bb83b92a350476069811d0c8a1fd208ec0f3023a03b43fa813503de0b5208ec0f3023a04d61bc84b9094e1afc1f895b4823b03cc25c84a700321114015811d0d721fd4158955b224d047600c802b022e030477e40f3817a034c08e80f3026a19d4ac38a1915aa1aa4161413581e6047405e80d3026a199c4f683031431051e25c84af0db603040958216826b03cc08e802d003219ec1218147241e04d449180c11f16111c221906d0542246c4e74135823a051c079867b088e110c09a87f6828f047400c802d048603cc87580c1088e11140a38cd91f1645b42088fcf0552174c4e74147823a03cc875867b028e006401682430c96111c222844302960c541f58749072645b43b98783067206e41a6837d0b0e0ab43248947141228745128a010d8a43a4506892c8297047407990eb003200b412180c1042617141478c91029625043c186c7055a27f41db81ed12e9052e08e8019005a090c109828f07561714079864b0e8e0ae450e89cf14124c3c2e9891303e243e41938946828f111c22187e5026b41b40a840f3823a03042238443026a0ebc5bb814701e6335c215920f0c8656ec3e683ea81e702f408e8a1901e6051c108952c823b052c066811d029603040dec0cb1c4d047606084431fb60a7c0a5811d0182366a08ec0d30a0602f423980c1096e016c8bc881f114a51c4a52845d09ae14ec08e92151fed052e060814b1fc906e618a83450ffd052e37b82c2828f03040799004817b093c0a384b9094e1afc05e84a70972051c35c8239037a444c060814b2b6a0de43fb87cd088e1d34069834b069a189c33a8ff705d607aa0a5c0bd094e12e40a386b9047206f4889877301a61d340a583150182006401583ab07e20fe4a6e83df0ffe19140dc8203022613ba101c0bd096e3db4adb41eb8d9a274a0dcc147037226744c28a47134106f625384b90d721d341a895a92b6a080c8794147817a0c5431680c1049e052c3db945706a2335c1b6861d037a1e7c33d40bd849e051c0f582bd017a0c04a2b81ed24f10af606980190056161c322811683d702f415e824f028e034c25c84a7003200ac35c81eb05ea023408b955b05e10bd6221849701a507ae069801900560bd408b864503d61ffa17ac4a709721ae4aad84a709721ae430e80a50ffe0fdc16642bd9ff2093a0a3c24f029602f40a380d308e6030425c84a7088a110c15e8c5f1e02318477c94572a321ae4052861d1bd6383417885cb0a0637a477d42bd817a0af40f782f183da1ffa15ec0bd03de02f4ade824f0f6e1ebc3da8147057a02944fc8a0901ee07a44a342bd896e111c222802b036a07b40ef87fd21da05da127c0c103723fd205ec1b9018203e405e8ff50297569432580d3029631cc0adc08f23a1) (ReplayFast.packedGroup 6 0x29ea6b80d109de149c053858709724964459895305d636ea25cc04d0c96068432e829f09de51f434c86f70d8a042c25c939712a603063ca8fcb0072224ca3b844f0a3215d42bb85f9064254dc40b888506da4fdc853830701820f5a2c3c04d0342029c32e829f09de51f429380d101da161c6098c0f1b0a1626919844503fa0114416882f0d2a1a5c169889b1152182422688bf2865161e05384ef28fa149c06886c508324e5c01c864b112651dc2278321102e429c7d04419899e13dc229841889730bac27740a78a4e034437b84ef097236fc362864b0216254c825864b0d8a042c9cb85cb0072018402e81a1009a500c2139477089e14642fc8321102e50748ce93f70276038c13380a7214e3e9a053c115012629b493683350e4a029c257410b807222d445981571136421c4529477089e424c2cc851f0215149e06884ef03420134293857928fa1e5432e829f0b0235f46c6923305b207f4416908710be22cc14b89530722367c46e8d6c8b030bd44a982eb10da3e222bfc86d1f1515e637b8ff48a4f034425c8db90a4e205c277947d004e3e82293c0ab210e41c484944b98dee4112068c0d1081b02fc25c40d18af21bdc27781a1009a02fc20680d11d7e1a64a3e87950cba0a7c9cb85451aa2116474188dd1216429c73a82d7102e061499d40d18dee13bc0d0804d1d8a354c293947d0cba00e440c8e85053e215c44d826d03fa51dc51e82190a320342206c0bf0af2133c27b8453092610346a8457d88a609646ab4579817e3a5a2a4cd57004e3a1a2a2c5cd1d7514de27884050c6a4c5a293cec51aa651f40138e848a4b068489787d3095612ec35094ab1212079442e450388ea11f46ce44af89e212ba277c52509de031c2818dbe8a4b13bc37480c71b81143e0638d5289df1bdc2774271830a09c2277c4ef2319140e02681a1017e4b1432e829f09de37046c18d5109e7018410844ef83424b1405f86f109b33ea423e886d1d81130602d8f8d1d421e4c01344b988ea11f46a644b78d2e0df2257c5670d420dd2253c1db1ff90fc63788ffe848713d4263869907c24ff4121906307e11116222923288cf13c42ae91770992024c1d086a1035e14ac9b7445f8d32493222ac4f70b69112e0ed8ecc855b1a6415684f527f9111e42f92c0888b0a8416c95491059110e17486d2886b0e34287442b9d0e076c7c544258eae1d6422b439981c210941cc426584ca205a213c4f127fe45da20cc4930819104e34b84a2882351dc22780270642205a207c0152679103645b881b00b600e494688b51166226c452844f1f86116a202c4f1075e0fe21ffc6f11f5d096645b881b08ea016c01c928d04b10fe627893fd21660dd21bec44f089a1cdc28d85ea86db3cfc8e1837d06d90fde240924887e31f0435c4237836e0b5c22f4019803208da032c01900c90fae00c84f287d30064abf43e5803232f2099c019026503ee00c80fa826f006409b4101803204021f0c01921750f7e00c846687a30064a8543cf80324b5a1e4c01912910f1e00c88ce8783006463d43bd803231f21dbc019140d0ebe00c877e874300649bc425b8032096a1ccc0190f110e1600c933286ef00648374375803213021b8c01920c100be00c802e86d7157c2b0948f110d0d461cb8898868f228c41482ab28350d1626793c7298a22d49cb85cb12010d06163946a86730b5c1354337855247aa121c019098e42ecabc8242864f0b04980421da99a087218bd3bb08950c4689f925c861f0b640b6430191d21662161cb870b2105b61c88559037e4adc416884910be0b0c0b642f7905a48ca17ad25911650bce91988bb12a50bc683c88b285d71a6489742d388ea011416942d5837e0c3a169c873089e0bf49f742c380160a5a0b4d20d02d10af63c583a6857315442e6858085631454a4742ad80321a6426590bb2af2493a138c6930aae0e4442794a082af00dc02d84411166055c4598271114a1d5c4d3429b8ebe4ce2107c037116a22cc45b889b1036113c2268081041e40fa148c17d02cd09c601b805b099e11f422088b5116622dc84388a51036424c98e89a7275e02041298417024e09c441b886110a223dc31885ef09464f242ab81c2851f00d400742878b9a2cb2132c05b210e22948a988f5134d09763e988d084b300e423e807709ee22d4459889b114a113c4d384931f85093e2ae936c84870b349ba4217830e469a10ac2692ac9084e9a8895284230b8caa591ea8407103421a41eb8f4649420dcc18b0a422cba0cfc18f0bf9056e05f8e3882af0c44189880082a3096433490fc829706fc26f818325b105263a79108826b11646c7412b82562d2c17e8b5282570c1c17f8b46823b144428992c3168503e63a591c681e74d941f4819e81a7066c2b180e125aa26f426481e70b2903061c88f30817b006412e8263005d00b633290fc80570dbc2078902804f11f48524021a7ba43f45c24019817a030400c80210fc21fbc08e8a9515160524add95b1151a1b2c3269006804302f43ad80d3018212e425380210ce21dac33586b919923fd40798940804302f401083830fd256ec05e87710e1600aa010c01901a6030425c84b7094e009c51c8ff30042023c72b8a8c803310c405e80d3018203e43f0811d029256ecad8801919aa04ac66e401981f2111405e875b0182111c8b694570862)) (q (ReplayFast.packedGroup 6 0xbc606a804103fa30442d640d181a2094eac580c7097103460d380c701aa018437884cf0882094c37b9233105a421c4249345116623ec342829501a2003c01a8dd484a7484c06a80610de2133c2209233105a21249a288fb052a003c01a80411b0e0bac6c541ff905a01049aa41a78df2069c09f80a70de23c04782947d0dee3c0a0fdcee3004e35720d3c0c7027e069c0fd86f1014e07fc12980271dcd094e40b88a5134e18b40538e6323ce3c6a0ffc0bf1a8d07ee0538f15014e254c45b881b03f6016c6ae41fb814e35844e08ee683870bc44a941a7818e1bdc09f80a7034e3c0c37880ab08f5069e0538d60827f1bdc09f4127a63a424c2cc9433082e094c09381c3118a214209fc13f03f6083427b81a703fe076c0d68ec483ff07ec09f81a7017e07fc37c86f11d8651f476341ff841a06b20d3c0a7027e069c05f80c71aa635cc06a8200834f031c6b1413f83f6083405384cf09ee11040d3805b007207fc0ed8419248e226445188a5103a4ebc4d3941d01021d64091813f04a2224c73d817f0625106627b81db07ff06b473541ff899e00e402d8441258a05e405f81ff248e226445188a5103a4ebc4d3941d16ba02043ac8123027e094418988931cf21bc4a3e8e7c8627491c44f90c11076226484185210aae03545258be9240623ec2c180ff290e1dec39a892a83ff08340d680a70df21bc4734947d1cd9069e0fd80a709ee07fc0ed81a70b1239ec378952b1eea500c7b841a78aae0c4c02192470a4203540bf8be91132227c7e79083107643040d382c511f603fca3c85828627029c0638d6883ff029c9628179034e02fc06381ff1ab210646a4952b0b660c4a0ffc1ff248e14845f48899112a352c7e58cb7280636520ffcd4705aa1bc46b282eb1ad507ee2dc8f5d0b1a016c2dc859f09ee110406a81ff03b63b142928fad0ba6083c0fd41ff8b1a16e41ff859f0b8a02fc74241fba72e00e402d84cf214e09b43788817147a173c45281ff03f6237c76d845a82fb05f406a81fd0722201c42591b08b8b035401c8c1887ff1be42cf85d30b8a0ffc1758faa8b8b035402d8441041e4e5c449803900b61104a3b844f26aa17122e9c0d500720c44a9581bf28ee03d45f045c5905a229c9e945b98b1a01dc05384f708a616e429884930b8a14840bf8be9165e069c09a45c580ee029c25c8f188b7301dc27b85b9248e228c40e84b903b63ccc9fc8e7a8b7301dc05384b91dbd0c4603083108b6722646a48cb7280635ea2c6c0c70b19167e0538f128b1b16342cf85ad817e35422c6c5ad014e02fc6a886f10b1a0b546dc45ad9af212e46b9420180861bc40308441246620b4417889b001e22a49f0844f03fa08042cc86f9144d167e378859f1b920bac6e3459f814e04922cad23303fa285a2c6cdcd1b9e370c6b28ca50625162676f92471ed510666ac92471ae5029e05381af88ea11f40638d9a81e726f40708563035e132402681e303ce04442ca80f325a9029e37b80a708323fd2190d233105a217c16c8f4b072205b496091332006402434283a0814f029c20c86f706424bdc75f81ad8df200e4449923328ee113c4178737103622a410a93f6814f031c1908419014e06bc2648589035a16342b180e1257226f22c6c41925ee163437b8d568b1b029c20c84c9064216240d68a79053e1bc437b82d91baa01747e78d7902da3734233c5d908cd162637b8d888643106405392f714f20a7c37c86f70b12429c136932f1032205c40d86f1113622dca3b939706423afa2c4c0a7018e1bdc20c92f714f20a7c2b880ed182a305c2c48d568833163420c80a7035e4b1406380bf0b3e168a2d3cfa510da3a722d1c6f91b41163620c80a7035e4b1453c829f018e160437c923d1f4a1634a2345818df236f220cc0a7035e4b1406380bf083216042cfcf8510da3a5a2c0c6a500ba300479744198b02029c0d780c70d4a017420c93970b9616463da8df11e5d16362fc902a8b171a9402e8bfb1e5d160605381af018e1a9402e84c1981a3cba25cc0a7017e0992189cfcb17d235d2132c2651d2e354418988191136491c7314313a14e3a0a132c4cb04ca0c4c378847b8b021302189c061088235746be8041246611140fe882d210e1a4c00788b31b4a03544a98d6d079e367a132c12510da3b9c108c893248d04969198125105a4f2c6ad412583fa0114030844124661114416882f210e1a5434b889b001e22a44599247089a0c4ca19895317ee04920abc899248d03062089396814f029c06080c708f5030637c81570182029c05f8e9c82af1be40ab80c1014e3fea0abc6f9018e084405381571f4a417c10880a705e60bd4a1885cb0dee12e20abd05f0d8a055c37b8dd120ba1f4c132802682af254c0ab8dbc84231be4108458783424b12108c0a7009a068406392c50cba3e9414f80610b0e21b41088dd28b0f21b4919908705d622cc4a98dca8a4b1bb482d8fad193654aca0190568183031c06044f3a50a4cc2060c6f90182029c37b904e8973149482e44118072224c208425d89e20972060c0c1014e1be405f8ebc8183029c02681a1258a197414f84b901821be4279452793fe3612279c0611f4a3714277c793214d12e637c8fa509e621b46e940c185d61be434c86c5009a068432e829f258a0bd49cb89530182372a053c0c7014d03464a9912f2095) (q (ReplayFast.packedGroup 6 0x14ec9cb8df71c12212481e80d51ca6168497540c188ea1bdc02184f708a639546a1840d04b2030216ac6f103f61bdc1f8804308ae390c23a80450086105c17c81ff0d320b548978e4085ab11d4021952b1c7e113492382d50a3237bc5018e0085f3105c23a80450086131c0ff869905f2113c2fc823685f31a6426384750dee01740228043113254aca019087072e30dc84984b11e5e117c17c82fd1e7a06942fc8fcb18da37ca169c2d31bb9115e0218e448857093c44b81a5296607448c544178086030c6ee4237a16208dc35c440d83b6378a1f8c3f1081a07ec1528d83042b506c411881b103e229423a9401124a1cdc37b821523b50fc60fd84cf08ea0adca7a840d295e45242e58821116a207c45287ad07e21bc420b89531b8235446dd81d523ce1f4c31692f90b85105e3d68db8881b1bc40fd83f1082e103422b82bb053e11d40218c2318420be4849882d210e226c4599289272e17e42bb842b1c25115e0fd86f107e2105c0618e82885751947be440d83f61bc41f884170dee13dca7a842b2836207c4529083081910462e58475099e3b0c92385cd1cd23b2450184f10fa639e420886da8833030c76744178dee0adca7a94af08aa207c452908329ea103620680c308ea133c8a485cb099e3ae42a284f10fa62a142968e75082318b422d8457000e14ec9e881b70b8510360618ec087ff411c2e6904c87e307ec23a83f107fe0d163da834487ff1bdc27b8d2d08550fc60fd86f7056e53d422a81fb099e11d4abe914886a352bc413880d29610c863d187f68633208442f831886271bc40ffc0431c8d07ee0ff81fb1f0a1eb40618d9a86033074a3841ff83fe3a5a169c6a500ba090a167c4cf004e48749d742c3884e334a14ac53b0b5109960ea934e84a7010c72142378f820b32108c6991215083e8ff890a83ff07ec7c2925b295d07ee0218e26835b018484388a5016208dc98e41a7916a22dc410881b22f20c0c8b8413f92a617344599147210e0be405840a78ac6482a021c0c729ae02fc02181fb033a158c0538f6d0085029e0d3804303f6067405381258ac63db2053c0c7014d035e2eb82c2814f1be405386f71b7e08340d68ff4814f029c37b813f08a607ec02184c9012607fc3788dd501ae04946e641ff841e084437881ff1f61084680492ad1f15083e3628264827f133c7748f031ad2009c95681318822488a093cceb0bb207349cf8131272104962678dbf1f4e009c01a826d102e206c8ec88a5116e54a206bcceb074217640e6813122b503462538ec48087035c37b813f01a2010c0c892c52089035e06884751fdd034606380d7081a035c37b804309ee034405f8191258a3a7c37c844b0de215f47688953150a3b2a06bc6f70086013c05384cf01ae11f423a8d5d1b464b1470e819104a635b206bc6f9008603440c892c50dee029c06b815d0de204947fa40d79e0635a437880d7024d06be0748176808706bc02141a78dee3afa021c0bf041e010c2878043017e083c10880a71cca1bdc76286f11d8e32940d38e8e84233e84107c0c7017e010c05386f709723a7c2a4917d1cd5049e1088f24824b491c44c952b024d010e37b8043041e0492093d087114a049a107c6f101561362092c043018e042e3788dc080871be402186c50249035e36288930216491c06b412580ee029c1078125052a09962bf80ab03fe0fc2107c20f10da3e1a107c59f035a07fe0308441041d049603b84b8808707ec02184cb095612940538ff5072e2264459917f01af3c7c4a98a851e45010e05580c7014e0b3c09280d7194a010a06bc0a703fd010e1328015014e07ec06382cf024a1a6405583130086064406b937d0d7a4b542fc84b106a2113a132c1fb018e0b3c0c8826501510b3e6d184b91b39099605580a7024a387406b81ff84ca3612092c1251b8d035e14f80ab06261b1405382cf04ca010c6078d9103fe48cc22281fd063e035c416882f0d2e0b4c42b88a90c120c0410c4313814e358c1328d6885e3205c37f4201807227220fdc6f703f63d8c37c80bf040204fc0d492c503f601741788c431e5e39e2178c86d035a3ca2107c20f0181080609f81a903f6031c2c58d7683f71be40fd41ff88820184100923303fe35f20fdc13f0352132404982f1009e29c496280bf11923f3c14f81fb06423a7a0fdc1fb027e06a417892c5017e03541008ebe85e302fc17881fb01aa031c1898da30afe3a7a189c043062630641f8c1ad1d0d0c4e1008d5685e302fc0fd805d027e06a417883131f4a3114797431381aa031c0208c191aa10bc606a805d05e23e941008c931e5d0bc603080d5088201042ca41fb827e06a406380a703f6083496280bf1ad20ffc78141fb817e017409f81a9014e07ec6208e6b1e5e39a20fdc0c7014e07ec14acd6910da3ba20fdc05d027e06a406380a7246620bc40d81fb052a009c0d642958982359a147c4af2a9d09c640584a1293d069e151803503fa0bc209fc0c701a204fc6ce86f7027e03447fe813f014e034477f80351e8e035460c8f870df20fc4a3e8ffa81a31be406881a7027e09c4ac58f4928fa1bc47a642718af2013c70e80c7017e133c1298e891d3a0a8c138947d1d41094e06a844100c252444168849268a23ec6868295051e3632068c0d104a50bc61368027063e2202068c1a701a2031c17880bf1d05) (ReplayFast.packedGroup 6 0x2e7a20bd0f5082d082e2b7820b0a2a00ba20bd3890ade1c3c31343f581c603842b743f1812e03840174303a9e21b7a161c3030586032c1b9c0271d590c0e1618ddc84e70b447fa4207804e34f471e8e0f04e64b4c40c88570da23892036d54500da0c0a082d23d06e636d2080c20700a202548d19315048a0404081810509e50fae12285f3167d0b0e05f82c287372c1432b8b0886e748f41378d80860743f405a86de85e70bcc6cc40eb8a2a03aa179c9ff1b010b0e0628265804e38e2129c34906aa0a349dc421587c20fac5d441fb80721ce422741a786b243f44f441558a4248aa07dc6f91ba1034616390b08087060c6b840278dee03ec013815504a6016c23e881f1046421c40d909305fa45c2013c0d11fea009c129804301f603440aa847d099e207c452947100b6208c40d91710caa01740d38e9d0de218741698ea0834f094c07d847d099e208445a84fd0b96207c45293af00b600cc411881b00fe048c8b8837328e2195412880d10086009c2208265053e069c07681450a1220f40fd88ef0b3a18c42f78876834f03ec23e84cf103e22940218253104222d427e947100b6208c40d91710caa099c31680d105e6009c27b8453034e475c10a41a7812a131c2e580330d3213d41f081a71dfa4ff494185630d223d22132cb7b042a1874a6a42158de2401a0fdcff7034f02541e482c3252640020aac0fb252e094a068c6f702aa03ec12981a71042506c06890ae834f094c453881916ba476c013820d060608520aac253008603ec02d847d004e083437c82150606069c25391db272e05e43dc88190b96164c44d880e81f705541f882f301a213dc37b81fa81a30fd4021c0d101560bcc02194e881a303ec7f780fb04a6034421586f701f63fbc129839b08fa133c8d38821116a13f42e5805b1046206c8b88267103e2294a38862d275e14ec7bf80fb12a61bc41328e9f2006479c804426585e6009c27b84531d2e475c8008265200d0e6e07d815585e6366a07dc0fb04a6009c10686f90a1d03ee07d825305e611d4267847b1b7103ee37b825305e6009c106815501f636e20aac2f309ee117c0aa81fb83b6355a0aac2530df211d422084cf2756207c2378821116a4e5c2b98877007e22942128823113a009c1068085096d03ee7bf84a70429034637b82f304a6009c20c817901a212e407d8ffd1b3a140c163803317f2276207dc05d05e6094c01384cf030603ec23e803302aa105c8018bdd03f50556a4a802681f701446a68c011ada02540e4926f01c2247c258839b029a055407d92e68973009c2608ffd058e1be425c8ffa8983094c01381891e060b1c37c84b91e01034620c84f709821364068450f854a085226cc027058e11d412982a5124a17e4a3244c184a611d4267847b854a50042bb914888330bcc23d8d9b04a6009c7bf8ff508323fca25cc61d28c911ee17994d709ee094c013804308de4b3428c85f908f6068c643913488f7009c1298475259a17e427b847b05d6034223dc47505e6094c0138c8108be11ec1638d68894f094c9d58823103611d485c44a38df2371223dc25308ea4b342fc82f31902117ca328d6888bf133c23a82532756207c4528425104222d4411889d10364b34237805b13f626aa22bc0e70781112e14f894e885706347da41ad897606b2179c6f70de20bca1a2c6f901863b32189c6f920a109660c68e8f03060962179c3451fea0d141798313004e3fdc209c61d05a50d161f884f7068a16d2206c15308550d1623a834505e713dc2298413174210342098ffd04a6030c74f82f3200652fc20bc18903063c0c46e8f4a88270c4c2068413004e10647f78253082e3ed220cc61d05d5104e0618e96881b0fc427b85b507e2009c1898253010a11d4325820d099e1104061803f054a3ae46279149283650042b98823105222c444e84b686270c4c1b3c6f91fe50c4e1f8836709ee0c4c1fac475068b0d141294367881a0fd4206836704a6009c37c8ffb08263c04a4a8fb9082f0634a5f441384a610460c494be881b0fc41b343f58df240121f8c2530df24bfa1b3c3670df210621b3c4f706ce0c4e37c831286cf1be41b386f90d32094c01384cf08ea00fc0618ec3190239a4a4a8e91031a0aeca3f846f2292207c41185192106229444e84108627112c80242f58f82531a175c2c728c9094e37b80431c8a094c189802700861be427482d3898e117a129c6f704a6010c1898e3f1c8a389c23a82f50086254c1758e4084a7010c27b82530d4a48246ee42cfa80e1ebc202425384a6192c02183130d8a009c10684cf088238fc6ee8c2b1c4e30bc06184751a7e0b3c4a993971c820b4c8f388a711b50df637c8e4284a71be412943018b9a4cd2167c03900b611f4013820d099e110445a88b711360b3c169881b28ee113c1fa80810a3e146c47442f9802a50d216ac6f11c8d0b4e01c889b059e51dc1be857309450b3e2aa841284b33f2c72d88dd1cdd009e37c802683ff17e494441fb8b9a451a098c1591085030684390f6804f010c1f88e1107e2010c72181fb07e21bc416a80c1008607fc69f8475099e04c401341ff84b211d402184cf03fe377416788171036229445b82d312a634fc1808e4085a7010c71f42cf8086429c69f425988ea1bdc02e804308a60b4c6f28c3f1a8a3cbc01382cf04b205e40d281951032)))) (q (q (ReplayFast.packedGroup 6 0x1be47d28f61295e060c40f9079064d0cae352805d273209c42bf86f91e2e14844ca832782fa4122138c1930092054c84b93ed1406038495981cb038e0cac38a816104cb3cec1b14259888a0fe412c826506724e6475e827109023a1473b8e8f0c060604193427184e24e6475e84810b4a3a0a19cc3f9088a096474b8265a7320d9c2bf803f0df23e947e68f61295e063440f907920920ce4108425987f2111429e857d27323ae475e848104ca03b4501851928ea227445b846f12a60962132c48104ca3204a44426592ee39641328e5a8afb4e64542857d0aff1be4821457d89aa4e6403486f91f4a412415585cd0aa24524a9084731e2e494c1db453d87f20d9e9cc8366888b0fe49cc837c87f3129c22283f90d4a017400782f7035633a479743f9894e003c7c8800f088a38bc7ed800f07f2405c0078ea5056e52bc413881f101a421c0be90190a7a518c7a8453d8f6e33a4352805d032607f416c8297281a0e340db81730ad615b4890940687f3003c80b800f1d4a0aaca0d881f007e003c34c8fbd031a0fe47a8907920320ce448543f9831a2a141fc936b0b9a15449bf85190a42280c7844445801e11147c78e2d20223f6465c92ae888b003c222850f1f22003c80d8481255d143e37c8fe0897343f436944a7801e402a23dc6f91f490f461e8809c888b1be471a43f9a37e0f4641088b512a640621b9c4d109aa3aa2180d33b1eb10bce0288331034605349f842c3858e1a6417587b711a2102c20187cd220d0aa645a88cb06010a760c783d1088909960c6826484e306340c18e6e843b019c073802e808307f4154831f00820872053c4c7032a029a132c603260105f63db926a81bb39dc74780dd1cc905a686182b88253129425892d50d7104361c8829d109903be02581531406063c84b81cb0219037602081fd07220aa40be80d504e1003e00780ef258a51f40d480dc81e706146ff40758f9a1fd2007c0f3058603bc29e80dd08a6003c2658699012613c41ba856527fa12bc02680bf034201d489095370a6e1d243a3873d0926045408c86790d065424094400f804e03cc16180ef0f2a3f1c29e80dd08f6114c34c80bf05460dcc0078169071a48cc16c882d10be0a5c0fe8f9882d303840d0804d194247340f184b10ada15ac9ff807507f24acc1a687250c6a0c0a007c0271f8e05a401384531f3a33fc6818fe9125e003a0b4c0271f8e0bcc0c2806109b605a2077c0ef04c9081e263833f0e9e1eec2cb40f3894e03bc0798207017e0dca103c0271bb6383c61482430542081a253c0f301de129a079c0ef0a1e12e40138e3900c2136c013844101e63e646d884ef1e1915e60638e388a1f1a6426380ef04ca024c1d08027205e03bc263853d04ca009c2878fc70f820b2c9be450f804e15e4151850e8af30bcc2a4c2a1061d0bce01382f31e85151616c816d1ead14f607784b88a4b20aca17450f861e3cb2284c2cb148913be01b807c85e701840138d6f09de3cb2077c02701de3ab401382f28a0f320c0c08ed68a0700ec97044d9898e1ae4a40858e896f17e416940ef818603ba22dd2930485104626383e10ac20b4c30c8621299d0bde1668b7a8247214c41e88ef05de193c97440ef82460adc10680ef08f6026401382f724ca506c2088823113a326c6da8243096d048e0138db101de11ec01382f7024640c423c802720e6499c40c829f057653143e08fc6824711e402d84c7004e110434c86a50d8a192c3e48fc70576506c8e992ab2802207c41182690e6e229440d88f10dfe1174a3881230a0e135c97488c3118e40fc47685ed0c1903be0778027295e208c40d8db104da016ca12917081df15c407782f7004e36c4076857101ba192c35286c508b5133e01984c1a4b651fa060d1d315ee030440f445b88f2016c01f82a528fe50048e992ab103e208c28d851f04d209d447888a51036116c22e86ff09ae048c29e8144896f34b46a744458392067a208ccc324ca30121fcc0e1031e4a9a03ec26d29221e4c03e882e8587009c81680ef858603bc1fc8411004e3bea1fcc0ef1a5a0b0e16182f7804e3f92161c2c301de11149d38c808587009c7f280ef088a320422980c3248503be077847a82b712bc1fc40ef82b612e413280dd09820bdca3e82c30082018426d8027088252443c9882f1b3209b403ec0ef00f90bdea3e8699004e136426784b71ade155c17b44d989961a6401383cf099e12dc6d9855105ef0bdc29084cb1196226c56f85f92a6e1af43c782cb0b06062c7e344cf80c2136c0138d8108f2491c6568898898351f40138ee51abe200c77d44b9818e09920adc02702b602fc756415b804e056c6ed44b788f245f485344a7804e030c0638dda88fb03d4a3a447b804e40b223ad02f02963d5a0b4c391037e05a222fd0b7266d11160138f0c8587009c7cc40dd804e40b401390310586009c06e826505e734b47f240dd81ba0b0c9fd8027018e0bcc4368f988857524489d842a81bb114c24882c3004e3f9416492c527f6018426d802701ba3f1c0d08531054649cc5d140dd8f2a5244416889b248e3c32007c2b5008a018426d844129220b6422281fd105a20bc34a8697001e217c44d88a9052e113492394330722147c28d80dc885727fc9238ee4884b030c75642c3804e40c416180271d5a009c06182a524ce36c220ccb1303da) (q (ReplayFast.packedGroup 6 0x366415b9179104e203442d8869007a2e2c16b830903fa086414b83ad02fa3f1a020c20300ae09646cc82b722f2207c8438fe90082202474a40418406015c12c82b71fd60a2c082804100f20eac7a18d991982331415b9179104e216c01e81fd2996086415b91791046206c4138869093e45c44ad81b7038206ec02c836922be21d416b888d270a0c2203cc0571e861a647e3890f07220b3486d8b568083080c02b82591b320adc8bc882710b63fac276807900821a6402b8203007a09640828d99056e45e4413885b043617e43db86b880831a647e3890f053a010477d407980de366415b9179104e20347f584ed095201e47e381fd24f6064c16b949317e101e615b9179104620e440d882710b600f40c6926f1df6087c18f807923dd0ede02b8e38871f01540a5437d8a4a4fda101c05704b2080c69e8e3d068f12144ff42038406096402b8db50c0632341a392888407015c4a2903080af1a9402e8057076e080c23d4295801e09646d44203852a080c1c7429580ae1a9402e825906fa0a5412c839c852b080c12c85a300ae131c34c82b7124a17e43e482948407015c352805d04b2080c1bec243019d080e1be805704061a9402e83b78486096406742038406003c1db848720350ede1018057001e143c15b84b72555080e12c8203019d0c9634c93fd098e0dd483182d2846f0f248244203856e13b404a80570d4a017434c8bfd040611cca42803722f2209c42d94e3239d080e15584c70d3208dc2fc826d04050a56263896c840749f493f405784b2015c6c180571f42015c1018e10827f135402a8033090604fa101c057001e3e4410180571f09080e02b84830066080c268868e840711ec27686390a5a1f4c7d1405784b2080c6dc86f9052a080c1eb82031fde080c75c8325052a080c1db8483010a134401e84ed04b201bc1fc928b0c720b5c296847117da1f1429d91792802209c40f8d1110d2216c40688af03fa481c136895b25020c2410c84a100ae016407b802b0b5d0fe6241803d2a2e34bca5782b712b64a049558827280204ec004805710d2216c28c8219063a0da407b85291e3a20f441f811528a243e491b832305ae10cc18443b7852a080c1db83d787ae120c7f743d780aa4a021dbc6f904063fbc19282950406120c1db90411d72172c14a8203064a09645c582d717da45e44138869007a13b43e9852d03b218e47b4951704d60c247e984310f6e1fea1dbc4ed07ae0fe41db8ec287f311145c543d7a0aa1114945420384b2033c192820307ae1be42a885cd07f209646de43d7840615442e6832507ae0fe6268806f09da18e4a4b852d08e211cc3e2853b225a13f21ebc325052a080c2e6825907ae1734268915f036e0fe423994430a7616ac46a8821295d080e19286a500ba096410184f91b75080e37c8325052a1a9402e853d040613e65fe81d50afa2422101c03d0aea0b5c10194971a2a34647f8847304da52bc15b81fd19022494a0086090bfe256c413882909f215cc28d886910b6203437e830904320a5c34b836f075a1c1c1914203807a34dc91e8d35295e0adc0fe882709f621a442d880d12b649fc1848219052e0dbc1014575a2be4a2c0db81c9247a3dbc27d849e8a7b0c9414a82590a7a2e2c16b857507af0b5c1ce83d68a7b0c9414a86f90a7a0b5c8248575a92e11cc1eb453d84b2457c94581e703be0724145923d1ede060c581449f8306155c8b9444585ae0f5e01e81fd055645e48a38445104d0a5671f832507ae1be429e849f0aa2173426886f9064a0f5c03784ed12a622cc4578e430c720a54296453d88e6525c721449f864a0f5c37c8e430c72479c7204295852a11c2222c49f242d0f5e192838f1bba1be41eb8e270906084a1ebc4ed1c82390c1dbc7d30c7214b21c7c2591a7d0c96192800f202d0c961db803d04b2003c222857f010a120c640853d04da52bc15b892512b649fc41394010c1217fc004805710b6222428d85770aea08641b48529107a20fc87c832519ce514440a8433071e0f5a29ec259076e14f4222857f09060fe401e826d295e0adc93f8827228e0024029880d093e162490892be8b13003c80c457f801e3f6a2bec17d059a32a229ec00f1c5e52bc411881b04b2003c6d4853d09064fe4752453d801e09646d4853d1d4a52bc40f908709aa45bc16b8211203114f674994af09a211d640f908729c1084e10993f8888b003c6d443f98b9a134455943f7837e17348f94259818609621dbc00f1c5d0116022848121320fda1b3c2a105463de219cd3e319723f82144c2891d25096606382588417082c2b785111e750a267d98f41061e3f7a138d0171d4a3d4478493e5203109661fc939900d209641b382f704b30964756828904b20fe4222817d1c723e649cc9031007e180c67b902d04de0adc4e8907d1e1a002413884748513096475682591f8e0fe49cc8e39088a40c47cc803f273201a430182c1067201240a992af08e6494c048902d076e099c144845120fa10f41bd85190012045423a81ef2891111612c8fe4867340b48988f0c84b30fe412c939900d20ce41b3c7c10356438c58382d30bca10eca0887fb0ffe189c31587d5158e0a640fb433985ee0962193c73f0ee109661fc844504b24e6475e8e9709024abc741425984b211141fc83270a790cae0c1945f27590c9e9cc832b0afe) (ReplayFast.packedGroup 6 0x3de40928f2b06ce0c3a08dc2590372003c6d4869900ae00f406985090d4a017415681b901260f24007812506ce046c241828882371a9402e82ad04da21b408d8e92824b015c01e819d0249034e23d803d00ae1a6428481b904b2003c06986f91b59034e007803d00ae06e404983c90436034c37c8fc120463d4c2a48eaa81a7003c0dc803d0126015c1e4821b06e6096437c819d0ac600dc1458fc11d56015413680d31e16081c18f89d500f906e601e809300ae1a9402e84cb0d3213b4961855f03724ff41e382d2837311ec01e80570d32142401e80930d32015c5168259037202fc1e4820a837300f402b86990a121be434c803d00ae086c0498a2d0372120c11b8ebd1ec215247dc41b98436169c02b826d0542046e25b944680af00f465280570d4a017401e84cb01260964007869903fa3e4c64b8d7f023602fc73f82031f2a13c425783750aca06e2101c05509aa32c42e6943d1f0107f601e86a500ba046c0e0c1fd0382087a0fec09309964b0c03782030139046e02b847a8107132c04992c30d3203842b5856d03420134276829d1942078c5078f3e80af00f46528057052a00f4352805d0106132c34c809309e20dd42b284af02364ff40dcd1212a6e1ebc29b411b8436015c12c800f023611fc4368e931d56180c13682b5288d046e37c8fc08107086c02b8259001e3ef40dc80831d4e3f74241886c81bb0aa44a94083801e0dcc01b803d09961a640418055023617341368213090607f415a90b101ba186c19f8ef903160c7ca2d81ef172507f614f81fd05b2219208dcfdf0906090a041c0371d263aa4241849d04da0ad44a985f9116a22dca9b88cb10ae226c40d878f248e51dc04181fd0572397c28c813b02360862121c86d1d5106e623f886d1d2627fc75540a595fa02945ab4057843600f40dc805704b2132c1e7821f0b0106e612c803d043606e410f80570417082c15a86f90555087e04984cb258613b434c82428373086c01e86a500ba06e40e0c09309964b0c2b5856d09da1a649fe9121043d06e610d805704b2082c12c803d0932064414984ed2b32494c1ce828b0126132c96186a500ba1a64181863f18121ebca03949d0e9a07048e1941504de06e46d042ab9aaa372c1878d76853b42dc02f83a2852736746e284810a4d082e37c8d928407024c26592c30ad615b45fe869922424dd4a9b809309964b0c05286990d661ebc10141c196ea2c045be857b094506ee1c88b6c81bb01340d0865c80af086c02b803d0d4a017403c407380e60c0a03cc4ed0d324ff404984cb2586159425782110fa61b6caae863f05d21c9420f87af0fee1cfca9b40578436015c01e809309964b0c276869904860a4c27686990436015c01e809309964b0c12c828b082e54dc9ba83af0ade144479d8303053a082c052805308c648f40e086f9037610fc241807913821e4c06e41c18382120c580429d80220a5e24c91828527086c02b803d0126132c96184ed0d3201340d0825f2a6e090c20b425f875e15bc1fa87af0a1a47ea121d28b0c72027412f8302841713b4105409d89da18e429684710f0a16ea02bc03d0d4a0174276869927fa024c26592c30ad615b412c8057048617e4890828b04360a4c3a2874d0e961afc8e1829f013a48f40dd8487052e21b474c429789322df42bd8b748527086c01e809309964b0c276869927fa1a9402e8243181217c42658093258615a427686990ad60c0c1af85471e7506ee7dc8ffb03163c0203cc48300f2062c92388931d2101e673482131e41015e276869927fa00f404984cb258615ac2b685690a9e1a9402e825903761af463385f922421d143c78c090be21b7c16b958100f2015c04e921f056a3a3a0ddc4ed0d324ff401e809309964b0c2b585690d4a017412c829f0436090c2fc81bb23a20a4c31f8c090e9a1d2c8e1809d014a070691e81c109a225bc37c80371d3a3c0402a807c852713b4181835f05263cea121c21b007a13b434c93fd0126132c96186a500ba087ea9b82090f5e3022104c4ed0c7e17dc1048302843702fc01e420389da4ff4604890f0c7e17dc47586df005202dc0b741c18df2400204ed23d288d01e634c93fd0d4a01742b58c09224217c436f82d700f2135402a80b1105a20bc465881b217a400415c8ffa80f33a6474e8e9b090e22e415c4057806e120c227889f21821e3c18b82b90a3214841b68f211392399a01ec057007a3e62020c2b703fa2ae201ec03d00ae129a01ec0571c720964067807900824a2c16b864b00ae096435286c5292e11cc15583ab007a36c404e8827104621a442d881b113a09b44e0895b061200241b7907d04320704191886f11fe1bea0e0c0f728ea3f9203cc04104b201e4067863909da025403782430792551a03cc25900f2033a0ddc4ed0d324ff430d86150d6a05f660492c280f3015c12c8db104da13b402086390a5a4a2c85b82cd292e11cc02b8fc7058200f416b8259237e209c40f882310d2216c841881b1b6245c4004800720fa08642fc831d063e1aec3f092bd2aee2e340bc8f0d031e3d5c1808309075a4212020c3b7054a00f404e825900ae010401e817d020a131c3e08699104e216c03c417d85ee010602b80411c7101e6a6886b88083096402b810504063f9c6cc82b722f2209c40f880d210e010403c8e9500aa4b2a03cc05704b2))) (q (ReplayFast.packedGroup 6 0x4ff405c80c302a601a429c823704f2023c1749183266e4b945329161154215040884237802e07b4092803700a213b434c93fd0172030c0c790db02a601a40bc919301220914a1b84730052081428c811b01de0ba4181933708c204c41c587e1046e090c12383ad176e0bf45b94247978a2da417d8bb284872dbc5da4237846e0ee41d98bc30cb62d9211bc237078a2f3c32d8b6a846f2ee45b182fb1761081e1038bcb17a9081e10383c507722f32103cbbd07662f02077c6f91f8d02e6276869901de02e206ec21f27fa492c1cf829c817300dc06e801709da1a649fe80b9066a0cb408192db040d086e35c86bb095a0062103c4ed0d324ff401b8539019e025491b810500324bec2a0923f0d7502e601b80dd09da1a649fe80510372082c1039157017250da103c207002d082e1a68205003a0912103c4ed019e07b40f7806f246e1ff4101c6d7224903761aa80dc8267557417486e0824b077c00b41118ffe1f3492840dd86920a345c440b9a2ae50ec0ce401789da1a649fe80370a72005c18a83350172037407187250fb61b8420f88830641037601b8017062a13b434c93fd022201a405c821f21ce0cd402885390406053c44181530122044c23985190a5e143409281331c0a10dc07984d1043e07dc2e584fd0faa1fdc45a88b30dc21e3c44d908705ae03741038e99256e3d1a103c44d28ea0004a488dde83fb07f42379001112a3fea0fece4f112a392a0a7c223045a00bc25686bc822302e434c84ed01df087c87380ce817300dc00b832d066a0c54276869927fa14e405c80df01c60d8c3928f3b2aba1f6453240b9802e0c5401b805109da1a649fe832d017204440a993df08e64b6c0778883066a044c28c81611e7604c48c081d1026603cc37c8e0724c23f32099c1550237046c71e8a1b1fd5046e8248895208503ce0798fc682230cb418a92db066a01441119161045a053c8ba86bd095a037c09981fc8173005c18a8037065a033c011c4ed0d324ff401b802301be0d8c97d86410dbd008e04a80510ab6074c08d401daaea082c1464017806e014410d801d0486014427688cd002d007601b84ed0d324ff405c81112aea086c7e380510a721a9439081b927da008c9f9811501e6007401480e3033a436c1238219040e1adc3a383af0e490446276869927fa00dc0289193048a06e492a40b9822209e413f9429264601a402880b8822301448c9824500520814088915925b9005e120943b048a0a7c00b84990a3206749ee8e3d1fd6380ca00421b89da1a6401b80510436087c11b824382a64fcc0148245011e054c08a802300d213b434c89e92306059c1ef86b90952332a11bc34b06b20a34a1d8bbe824b13b410f87dd0249087e21684290dc1086e01b86a500ba13b434c93fd00a206e49f98115003a00a406f824522c2067410c84ed036648bc0824219a7fa10f48b3820ba0ee0e92103c08916422c74591848b163502e606f8a13029e02e409c418b840e38ec0c58dec840f06340c38f0e81e74e340798e3a83732f9c0dc4203981205c207cc0f9020907f60b08138833b1bcc082403d833a00f42408d8c8383070c44a8f350a423b4a0ddc3bb162a2c3458741b9a4a6463a0d9c7d30bbe1ff20cec03d1b25059e3a3816082ab0e6c330865b1681049627686db08c2172208dc0510ab60d8c96d8a1308d6454424c4105893211aa03cc079172a2ebc5e283b517a1034e0b09182814b134414340839d1e3a2472d89d11bad01e6218929d1729015e87792db230500f624184871f7100de02b84a7007a132c049869909da4b0c01b83c90abe020c31c89e900f20c92041c03d006e024c26592c30ac21a6451680830f2a0b2c0d987c10d8202941d480a506961074879840a814b1024203837921e5020e02b8259007a00dc082828b0d3228b404983c909964b0c7e380831ade36cc10d8d4f037e0af48e08b4905b22d7c894842905323cea041c05704b200f401b8699145a024c1e484cb2586086c15e8083020a3e947c18e811f3a00e4242809d85b201f2041cfc7020a0a2c24c869b037621b47394037807a329401e80370126132c9618083013a01bc10f408389da1a6431c89e90126132c96185690ad6070403cc35706aa2e5a01bc25900ae36c402b803d006e1e5403c8f9b1f4a3b9410d8e8100aa020a03cc057043601e412c80570d3501e6436811b1d2900de02b80371f363f1c12c8105051600f404984cb258601e47968185014902c62428be8814b3cb47e382bd05460e44052408382aa3e0a03cc057006e00f404984cb258615a47ce821b1d02137c02a8fa51f36020c7c18485085500de0fe803d00ae06e410d80b11f8e0964082828b006e01e40694037824a00dc0ce81791e863a540b38efa83fb00f402b81b9043601e401e809309964b0c058804d09da105c0d0825f280d06e63528fb7068e3412058c057043600f404984cb258615a40698fc703220964082828b010600da03ec05509be4fdc41580b0806f00dc092819d1fce3a5477d805509be062c4b7807c833b00dc21f84851d663c4402a84df00f90496092886d1d29049601b811b27ee206442b889b024a40dc15186d0824b00dc92389c91e21020e041803c823727fc75940d3806e3ac47f489c92075015e01e8093001e1a64352805d00ae0f240dc80d3055a142408d8f951cfe) (q (ReplayFast.packedGroup 6 0x218c14b419d819e1a6427680170d6a0f8401b8229012a08ec037802f0a2a14e431093fd0d4a17e414f818b02fa08542b787852aba079c11c8231004606e4279819d087a0e2a0bec09702f9062e02e8fb718523014682812d890a4aaa08ec18b1f8d03ae14e8787073e5574389408b8fca04ca02bc7ff0fea078485b81771fae0c6c8b3401780ae005c01b853909da1a649fe81f101d61ebc3d19303025a012c034808b011a464c12282412946460c39280250d6e0472096c0eb0f461ebc276869927fa00dc29c80cf028607cc0f1809500de457c39282e521ae090431586b70ffa45ec36b851108e103ae276869927fa00dc35c84ad035e012c0348b25011a494c8c1812d03e603aa0d7c4ed019e07cc0f1806f22be1fec3ff86d7071211c2075c7fb0ffe1f548d64057802e03ac0da809703de077c0f68057006e14e434c92790f5e1e8c5428237009601a406181af011e2c948c18c0914ca082a0d7c53909da1a64aa68c090e4a0a740d7423783de07b493c81df036a00dc29c8699019e079c913957302871a9402e8fb7185230146328cfd2ad6341201ec03d1f8d03ae11b8057002e00dc29c84ed0d321ebc3d180eb009601a413f808f04f24ef4a51918302de2e04431828d02861f843f787ed0dc244a40fb41438d3213b43d1803700960a74034918304f21ebc9fe8539041a1a943628143164a0dc4392854122ce2e347e3814f04bd050e0a1897b0cb2261c4bf893b133642341ea8919075a23fc4c1958f0fe22642146c27f09da4ff41de81e70e4a150483b416f89da025c592825881d7015c2768699046e005c01b85390d4a033c466957500de23ac0b78b8101d602c400e837b07022e347e3803d070e126412f428b9f8e03bc0fe425f963e2c4c599959f166903ae04a86b701d60dc20b7c25903920c6c0b74237802e00dc11b80690096024423980572a9a097c5c0828d111e0a2a146c037046e5534276869900ae1ebc025825f002e01a40488473048a081414687e10ee21b841a580c305d10a365c0828b82aa0a1e7b08f1720863f345f48ff284bf14e427682598d324ff43d787a318120a749d9423789da1a649fe8057002e00dc29c80cf03ce23ac12c8b8104be1adc120888f222a055424c8e03046d097e067805709da1a6400b80370a724ff40f388eb04b2126404a84ed075e1a648bd803700de4ff429c86a5230602c4288925084b307245f8816f0ad61e0418d95cb05f108661438bd317760efc5e4420b89da156c0bb90b7053a1b841cf82e8840713b40b881750ab644a422f41e789da087c8734057806e080c02580690d321ae48b284a909da02e400b8057036a07b40ef81ef0ffe1fec44787d5216e1f34a61830b0415015e01b86bb053e080c02580690d321ae48b284a9095a005c02b843703ea079421e81e7111e08b43fa8091216e11cc0b98b8102aa3c5c7f9934d1c85079e0f280c300d213b40f3821906e2023c4319182843301a4025809105f2156c09241e7a93605c410c82f880af00dc35d86990d7212a41018069002e030c65d8057111e086c11687f70ffe1f5485b81e702e629945c08f3b048f0ba40eec1dd05fe0bf457f41dd95f60c1c58c4057802e080c65d80c3006e1aec14f804b00d21a6435c9165095213b405c82471702017c0448fc71f96097c3fd81f70faa07748a7835f00ae11cc12c85cd1f91097e7e385cb029e096202fd0b700be436a12ccfc71f96134427e88b51042027c1f78e16848f32ec27680690172526c12387fb0faa42dc8b082f902e9091ea4d84ed03ce05cc0b88a65053a0be479d839f04fe1c4a105d16105f103ae07583e0840700dc067806f012a005c27686990d721aec254820b111e0064101888f0ffe1fd40f681e5216e1d54082420383ea01bc276948d04061fda117cb37288a2caa105c6990d7212a401b80cf00de005c276890f041606d40f681df03de48dc3ff9227265a0be40bb420b8d321ae425480cf120e243c35d803700de025400b84ed04b2091c1b89575045e0c6c105821922ae1ffa123c037002e033c35d86990d7212a4487890704b2091c0f2915f05f205c45c0853109322d9c36b825e850f2cdc59383b9163d097e24c871716762cdc5788b3108362ce2058c05d1f6e34146028c7f18ca3f1c0588cfc848f1a64067890f03ee489c0e48b810932091a12cc0cf00de02540fa81e70932510c532837102e22e0486d8247848602260448b1b16460ecc58e42439f8e00f411bcb01060e2caa0a7c14f1f99059e01f8a58829f12047da41318ace478a083c1351f8d02e63b089cc810f13b45fe8c3480e30c8492887f6802f00dc05c84ed0d324ff4038835300d227a400b80510a72054c04383350206043c0a7821b01221184001801926ea4a1c91f4087802e02e4034869909da01c410f81ef06b6021c0479183020e142c2a381670fba486435c4107817201a4043808f2306005c03881ef086e054c01b8051022e29943ee9392810f005c05c80690d3213b403881ef069610dc0a9803713d20144048943715224352038c0b900d200dc00b869900a201c418a832d0206041c0a780910186077c043812580d213b49fe830308c204c2043c0030ab501c6092803709da1a649fe80b9018608dc038824322c24c8c043424380a2091410282e9042108de00b81ef03da00dc02884ed0d32) (ReplayFast.packedGroup 6 0x5400f82ea80531ef43a8401f806e007c00a82c71945007e00a843b006e007c025806922ca1ac425484ad0c4213b405c8015008e1dc43fb9495007a1f343ea853100520814a4792df06c5011e3588037002a0b1c194840b03de00dc00a86b1058e0ca4205840306961fec3c39106803f00dc00a82c7003e328a012c3e10126033a00fc0150f6e007a011c6f903f9007e00f84a9095a00dc00a82c709da1a649fe86bb00460c54194822b047a00941ee83f3245a4b6c017810510c607940b94025806e005416386bb004608f41158329062a13b434c93fd095a009401ec7cd0faa523c96d802f01ce144c132402591061fda011c0150876005401b82c70816064c201907503de1fea00fc0150346007c00a803706620b1c3de86b1188e00a401e401f89da1a6400a803706620b1c09786bb081618840b880d2802b005406380370d32005416484cb01264b0c96281910046068404386a5016217e427686bf075e523c28a801f0782014c38b82870df236c47f2827703f5007e01b8699002a0b24265809325864b140c884ed009e1a940d080230162021c35f83af291e14442fc8105003e014c11f82670e2e0a1c37c8db103f63f92011c015099651ec01b4017973e2e441d68b98802b009401b80170c4217d401b80170116008c012869909da48b40f881f50a62188488480c303ca020c5c081ed0bf20834007843d002a09e40a08047022e25ec4cd898b01ca24ea00ac06900961a64048847302322c9403a8adb002a049203ac2290d6a1acc03a810282330b7c143410389da01a405c804b164a00bc15892c28107012c31085390d32025c0818b2509521ad408b808f023100960458023002e009401b8069111e0c5427680b90a72020c0da8097011a0f02041c0c3006e08cc0348621067608e41f3888f062a13b405c8083078200dc1a58539011a2e04123408d81d211943e68070804b13b40118069017200dc00b8621004a18ac04681f324a6460c0d987fd25ca1f540ac4119812e00541054025811600dc011804b002e188429c8025036a077c0f7810309521ad435887ff0ff6434c3e687d5002a530a012c0230186022c0348037002e17e400781190106011c012808f21ba0ddc8c181b314c9020e04b8b8112e60c144c14025806e2b6c29884ed00d202e402586210bf214e434c8091002a08fc1818473004a118408d86b10f4610140b783a717022e34041411b89da1a6463382030a2e017c0ce41198116008c03480370096005c31085f90a7213b434c82310d6a1acc0488103197611cc5c0805f0112020e7e38fcb010607047e440478d4a01740238fb719fa307ca60411789da01a405c804b0122460c112813722c1022e08b8023006e005c08c8069009608ac1f884ed062a08e434c922d00be06bc061808a8233045c0118037002e18840f881ed009613fa08bc037002e008c03481170d3213b405c8315009608ac1f8805f02321e8ca4780e3000600ba08cc32d04720c5427680b90d324df463384ad0782038c06f948f02621e3453287db04c9045e01180c302a600dc08d8adb09da01a405c804b002e1a9408c87a3022e523c1a9805d164a312460f82e913e9045e034804b0c42038c08b850d02c20fa42358025011e08fa08cc11903de063c0118153023605e42768069017200dc025801726fa32ec3fd91651ece1f3403c948f1f8e038c08b8519029e0a2a08dc11902f213b40118069017200dc02580170d320a7c11882290d660fc402f815303de024423983f1006e18842fc8cbb0ff61ffc3e687710692523c0718117005e1464145811b01b61be4866930102870e446ff4119802e008c01b804b0c42054c27f410389da01a405c8097164a05f2069c015007b014408c849927e6494c86b823f003e034a011c02303da00f207cd0b7026500f601184ed0d324ff401b80170c4214e406781ef012a01bc91b82e5007a050c0da8c0907d203e4447805681f3005c067809509da00dc29c869927fa00f40a18621004606d460483e903ce01bc91b81ef03be06e491386211812492c185801503764bea01ec0cf00de02540118017006e00f408183c0807b1a642768037019e008c0c7805f03720144129806f012a07a400b80f900f200f207cc03700a213b434c93fd0c4214e435883e9080a0ebc1fa80f9022d00f634c84ed006e033c01181b900a2094c0f381e903de00f4a27823f003a06ee1c387fe807b00dc00b803d0d3213b40678023031e017c0dc805104a601bc0bc93fd0a72146407c8131051506e601181ed004600dc29c80170c4213b434c93fd0d4a17e414f818b0d6a05f40da86b3047608a406781ef012a01bc1f08215005e0fd43c287fa802b00548a041af8d3213b491693fd26fa319c256832d0d324b6c1e080e3033b1abca474171919a0e0400e4023833a00dc00b80cf012a01bc011814302e206e40d783c08373008c01b8017033a033c0a1817117021a64276805f00de02549fe81b90d620fa41d7948f0932144423541b98376041a0b8c09509da1a649fe86210a7230240e48bf107d2526c0b890b701d6005401481b9111e44243fb41b9847e0e1c1c087f680471a6406781e7006e13b49fe80170c420144390802303720cb427f419d8d3213b401b8539002e18849fe86b50d4a17e414f818b02fa08ec11480cf012a01bc017819d035f))))) (q (q (q (ReplayFast.packedGroup 6 0x54248803d0d3200dc012801f0d72129491682c701f2003c00a82c901464ff425682d3003a012c011827f044208b48b08067005e019406f81b501ca086201ec01d0186005434c801f0d7212940368491007901b61a587d516b21fdc3868770807b003c00a8037004a0b2414f82c70d32007c35c80a3094a4ff425682d3003a012c07c803d04fe0884116916100ce01941c281b51702022201ec04b01ca021c036803c810f1ffc9ee85cb202238d47f08373229101b6447837f00c7054c9ef403d8b6e07a410c402d86b2108420f84b8803f00dc012801d0462007c00a8491004700540078023178e33ca011c43d086e050401b401f804a1ad401b82290c42186400e804b002a1a64ad4801f012a13d4031841107c223440178785181214542b7401f802a1244077800f002a00dc01282c92b520a7c16380a30d6a08c411c86210c3217e400e804b0d32007c3fd87d50f9a42dca47821902f207a40ef93df0122103c925834f069a43fc1748303025612c4a10854b0a2e1be428c8e2d1fb2249c016802328023f6200fc0a30bca07bc0f9801f045e13fc082401d806e00941638015001e1a6401e91d1119a08b435c84a502e2007405183870fee1ffc85b8015092a11fc0f78218807b00dc00a847f004a0b1c164800f007a01b424a80a3019e1a6435c84a5245a4ff4a0382d3087a07b40f281f525ce02d497d949b21b6086410d80df0292223c59d93dd204101b601e8037002a0094164800f0d3217e430c862104761ad424a80cf012a13d420883e127fa234403c8785181215bc28a87e9170a02f4010403d801e0054012803d092a01b444193dd203501b601b8015092a11fc163800f00da1fdc3ff90b7016101b601b943b001e005416482c70d321ae4051847f092a033c25282d300da42dc3f38207043248dc36b8af5202240842e6902280db005424a8087006d00f601b80250592033c27a8037004a1ad4164803d006e56a400a869911a21f34a478025047608a4164851500da033a012c015006e1a6435d937d135e4ff40d38025011a050c25680db0f9a523c31080c3087a040c033910901c60f020a1c08d006e1aec9be84ad0d3226bc9fe8015034e036c3e6948f004a04dc26585f916f6003c06180e5003e040c09787ff0922012c01081f3069a4f7a081cadb0205023601b86bb26fa12b434c89af27fa00540d380db0f9a523c0128137011a10e42488141809607c49ef401fa02238d48109023003e3f8209bc04b04fe089410e9160811b00dc012804b0d3226bc9fe86bb002a4df406d87cd034e132c25685f916f6003c06180e5058608ac1948067005e1194046817929a5023601692cd0a1e3f62016ce331c5a38c46ec81c31bf9009600a86bb26fa036c26585f9135e1a645bd800f08fe125403c808d004a1fa40b889b9174d009604680150d7617e45bd803708fe4df406d84cb004a08cc046800f002a1aec2fc8b7b0d3200dc03c849508fe26bc9fe937d01b61f34a4784cb095a00b43ff8021170a098c36b910e805b1a644d793fd0d7617e401b8015004a08f4447837f0282038c36f80bd0059009600a800f216e0092046c43b002a1aec34c8037135e069c0468233058502360a78037001e005435d85f916f61a6403c849526fa036c3e689af034e4ff426584ad0c3204dc0108b85047a098c05e86d7011a050a0a7c0150d761a649be80db0f9a26bc0d384cb095a04dc01b83290d7608f434c89af27fa523c00a81410dbe00b413180bd08ca050e1d48407246e033a0a0c0cf016a115c97d4137806e005435d8699135e069c161413181c64a7a097c88f06fe038c03383c0824b38cc6ec830f1bf9046e0c681198df2403208bce23031a3f72088c2f927e5041637c811c820743f434c84a5060503be00a800f01cb0ce465c8fd881b71a6425288d081a73864a008fb2816307bc10c80a2810f0b1c043808a814703bc7e0408b806e1a6449c80cf09ea1d6c00a847f0d721b6caae86e10952191c8ab80b705ce040417c8177036a2e0410c8242810f13d434c86bb0db6557416386470e320a72041cc27197e338c676801f19dd01e68088dad2042408c24e8fe0804b100c03c802480eb3f1c70c8fbf1f963ecc01f8343215501be09b854c804b3f1c70c8fbf1f963ecc00fc03f2155005601b86a5002a007caa984ed0d3218e44f4852d27fa187494585390fc61f843f292bd02220a0412485412b09007e3529553002a13b431c852d0fa6005434c80370c3a1ae4256946b09da18e429689e927fa51f49cc85390f9a033c31c84ed00de09ec2388a6506e219ec3b7876b06c615043924015802a1ed43529553002a007c263802503da48e2012c699002a131c01b856109da009403480b900e9007e00a87b5002a00dc1698b7b04720a7c2fc869909da007c583808300be12f404984c70bca3db42c781790a32021c06d808b1faa13a437c814281172f6c37c90cc810f3f1c70d84d90df23ee2041c037004a13b403480b9002a131c34c85390f5245ec2b080758abe523c35c4047a45a04ca012c02505a6005201ec3e1019d009601b8621002a131c29c803d06ba0d4c5768024807b007c01b86210bf2005429c86a5008e01d401e8aec80eb00542638025804a4512023c4ed0d320d845fe82e90dc900f60518c1f0315007e01b80150d320b1c5224015806e) (ReplayFast.packedGroup 6 0x402a012c037002e00bc30e82eb004242dc3e687d50506007433d863b0d0611cc8758a6d28fa1a94007801500461ffca0385cb02b200f4983830b26260d8c298838b065e009201ec05f137200f41444021801e005402f8017006e18740178283003a19ec31d868308e651f417589b921d629b435280230d321fdc19087fd00e21e3c3d785cb00ea0084029803d01d2072c925405f86e6403c26f8ea280a700dc00b947d0d4a003c00a80230d3204cc26684b1007a4c1c185931301d225a201ec9b900de506c8a4881f201e3a8c7a780f320f1007600b80370c3a00bc14182eb21d629b4352800f002a008c34c876f0ed60074239866b00a61f543e687e10e4a1ae4a0384a5095a00f436f4053802e1dac3b7800f002a00dca3e861d05d626e414190eb14da1a9401186990a5a1b4c25284b1096a48c435c83cd07da1e3c3928075007a0d6c214854b00f2038c943924b0a32500409280d2807b012c174806706be096c2a580e300f1007600b876b0ede00dc30e802f05060bac8758a6d0d4a003c00a80230cfa18ec02f835b0faa152c00e87a30e4a00f460480e900f2145c96a8109021e16da01ec00f002a00dc00b947d0c3a0bac4dc806f001e005400b803728fa00bc141861d05d61a9401190eb0ede19f431d805f0faa00743f689b90f1e01d4025869900da12c410f933705ae00f40a981b517024ad480c403da836207c04881f700a605e401e80a5201501b60078015002e00dca3e802f0506187417586a5004643ac3b7867d0c76017c3ea835b0a96007487089b90f1e01d4536876b0f461c94036815300f3223c29882f90a2d01b6a0d881f210e00541ad854b002e00dc141804b0d32103c048806d0a2e014c16b85190dc210bca0084cd036e02bc92140759fb23f747118fb31fbe045c0b4809e80bf0a0c025815927bd007634c8017006e1874175802f0ede1ae4252801d280e1dac007801528fa26e414190eb009629b43528023266e04cc3fd878d05ae0d6c392854b00be0a240f9806d00df049470c406da836207c843840f0122145c02985192802490caca936a80bf03a406e403d9c323a2c7df8fcb1e6e00fc0a5402f806e005ca3e80ce805b0d74174829a804b51a4392402191d60a74870835b039612c4074854b23da25a200ec0f900be0d6c0754017801e005480d8037001e00543528023003a1ed43db80170fde1fc401e849100421a6403680cf00961f943d7802f0cb22de413c886b0ebe17cc0f88047137208441ef81ed22ce12c403c806f2b3613fc0434021801e005401e84910d4a008c00e80170fca1fbc3d187b70f6a00dc34c86b3046a097401688d1096a0084012808b203500f606180150d4a003c011801d002e1f9434c84f52aba1b6c323803711a201b49fe890f0fde1ed423f849502e202240808fe1204238d46408f0a805f00dc025800f002a1a6403686a50046007400b87ef0f6e1ed41f583e3222a07b40f2819f02aa01d405140258bf21a94011803d197e0a14063802e804300840674017802e0094352800f002a008c00e87af21a501be34c822d04461af491884ad02662d6410f871f00de2d3200bc1b3002a1a64352800f004600743db8037002e01b43da878f0146023437c900a804b020c01281b281071a9400780150046007401b80170d3201b401287b70f6a1e3c051808d09224f72012c0170d4a003c00a8023003a1edc01b86990eb61f84012804b010613d4487955d0db617cc32382450202223a041c037002e009402586a5001e0054011801d0fc21ebc04140a5a10e454c99d8e708107220c3b88245069a0d2c2f9844280f31be48074075823604640c28dfc804b1a940078015004600743f087ed0eb61a6401b801700da1edc3da847f019e13d4487955d0db623ac32380a30202223c24a802503b206d45c08063964e2c7c1d68b2a804b020c37c8e2d1fb240346408f06802f1a940078015004600743da80370d32097400b80bf00434b142c3819104e1005e34c80150d4a003c011801d0d6600dc3d187b7004208cc012809509ea243c9fe88eb007a11fc24a8016804b00540108151006e08cc34c825d0d4a003c011801d0d6617e43d187b70f6a018c03a90dd019e09e401284b5007a1f543fe86d3084607bc5c640258d320c0a010c0150922003c00a86a5004600743c787b5006e1a6412e85f90f6e01d40468079046a1acc3d780a500420d6401240a5801e00543528023003a1e3c3da80370d3209742fc87b700ea02343d18063291e01e435987e111a212d407780a506b243f44dc8b5b0caa2e92052c6b30d4a008c09788eb002d01e634c801504ba00dc352800f0046007411a86b30bf21e8c3db87b5092a01e4067809509ea022c3f088d0811b40448118fe11c6a40842a8803f0b9a0634912408b978e00845c2948f069a081409880bc811305c49ee4087a9361dd2041d011204638d481080a51e1501b626594f2802f26e400b80a2805f32fc655802f184d018e65f8285010500f609b948e805f0aec4924025978e00841a6806307cd008e02e8ce0803b005434c801d09e2008c3e9922d11a2501c4838132804700742788015006e1a643e987fb0fee2344aae86db0bae220c17586470e1a1c64248862b21a60a742db808a803f06d400f8b81164e2cdc1d98b2a803f38647df8fb319023bb200ec01d0186)) (q (ReplayFast.packedGroup 6 0x13c464829f14e23f3c16c816d00f23d52016c03700460114032808701121bc42f281a90992024c03881db004e3424268808d1b7e00e4241889328ee113c28c85f911224e5484d936f0b26157c3d8807d04ce09b4875802d1f6101f68ec807d037e0b5c8d08f74811b24746d7886d1f2d022e0d4804f11920a7c5388fcf05b201e40b68d788113021c89a4071a26a06a40388a71009e3f3c464829f0df20b6403c816d1ee501c603880fb0072120c04e408780ca076c75f8065006e452c063808327323914518905280df3d84a2a8fcc80cb1bdc01bc0372065012e1419262806f076c7568045009601940ed802300de13240d48037009e29c40548fc7053e151403cc1a9099217942b18891143e1ec496a80e1244100de0d48db1010e00dc375936323763e7a01bc5e5006e11cc03c4087a6c201e68dd8f9880df01bc011404b80ca011401181db0bca012c646808909be021c03c40898dea3aca043c0870072015484894e10a9e20b48db939480f334f449f8e3c80970264646804a80cb008c0ed80650af1012e71c92d1206101160448ff5011201148224001800242b2022c0230116076c0448045009601e475f804f0b9a51044a988b5113636fc01c83f723e651dc9b38f63036e0b4409d909680f3076c75f94411b7e084c7d3404b83b6008c75f8dbf027e3912022c0c70046022c0448045010601a402585cd0df2413c141848d0122054c0f981f10a620b445ec830716fd01160448023011602347d38079008a413a046c0270b9a134471b8f97007e0adc5d09146811740cc044c6f71fca40b40ed8ead004610fc26f85510d1a0a9c16c91f700121e82043c6f51b69009623493f50049020e013901c80f34e648c6407590424a5a038d23d28163742037c0631c71019e0338e3a80db1bd4818406b80aa1e82033c6131d5d0196756806389be184a023c7d10ff900de276863924a648149fa83030a8e142c9b7402d84120f92012ca6509a5008e82586f7205d0086050816b103d007e15d81810142209c40692c0803b120c8a44017a06a28c47f24015812e0dd2007c00f002a005c01b861d14da1a94011801d00321f4c04a86990bbe07544839219059d006600a86a5001e008c00f87a3002e1a6400e84f527fa00dc53687af0e4a51f430e82eb13720064916843100ca09ec061843d22ce074c03580e703da07c409c85110a16124c9af83e109e61adc4cf8418803f1a6400b80370c3a501c00a86a5001e008c00e82eb09ea006491693fd04f6030c21e916703a601ac0f681f50176526c86d801f0fd21b5c2498678803f00740358017006e1874a0380150d4a003c01182eb14da13d434c93fd0fea1e34249935f020e1dac10c872501ce086a00cc01d01860054352800f0046007c3d780170d32007427a93fd006e29b43d187250c3a0bac487806528fa00643f080210d6e0f8428a8024804326e43f0827b09ea29b401082810492074c03580bb092641b433c40218fc209ec27a8c77237a4af405d9237039e46044cf8b1105fe2c2a00cc0150d4a003c011801f0f5e005c34c801d09ea4ff401b8a6d0f461c9430e82eb053a243c032947d0a5a4cdc01086b707c214542888019004b019c04a824900d60dc200cc0950ede19ac9af81072b1201ac00c80b7027207a40a6899f00c5008600b8037002a1a940078023003a51f430e82eb137213d434c801f0f460a743c793fd00ca01d401087fd0dc6124c0838b9f173207bc1d88b128043005c00e84f50a5a00dc00a800f28fa187417589b90cda19ac9af8b9f060e2d6a00fc01d0186005c01b8341002a003c01087ff09264d7c0838de70502007a010c017003a1a64487803728d60d0453684f5002a1a940078023012a4ff413d861d0ede1dac249935f020e0d8c035801f0ff6489c3e6872501ce00641b882190cfa1b5c91b401f803a0054352800f0046005c34c84f527fa243c01b827b06c601ac30e86b909520d04032947d03de526c86d801f0432037c10d401d802e00dc30e8699249e1a6401084f1003a1f4c0234021802e00dc30e801d004a0bac00a86a5001e008c536947d0d3226e401083e30fca1ebc3d187ef008e1c94036806f0506379c239802c80df005c01b947d0c3a007401282eb002a003c4dc878f00ea1a641f187e5008e1a9401180210f5e29b43d1872500da4d84016406d896203a40bb81e10251019e2498de680cb0ab422d405f8c3a034202bc48323f9014e019913c807b37c48d2402f8eae47c2012c01d006e005c30e947d001e005434c834128d61ae414f84a50952011c9fe87e9216e1fac01282830d0619ec239863b005a00bc17c805702e900be025822700ca2f92016c03d0511009600e8699006e005ca35861d0d721294023800f002a1a94011947d068212a491693fd216e0a7c012824906160a249b0803c804b00dc00b80150c3a007434c86b9094a011c3f4941880430d84016401d806e005c2098017006e00bc1418699003a13c43e98133036608442788037002e18748758a6d0d4a003c00a80230ed632ec3f687a32166547200ec00f002a00dc00b802f28fa187417589b9050643ac53686a500461a6400e86830cf611cc01087cd216e1b54012878f0f5e01d4392803d012e4c1c604825901d20dd428b86b7126214c201ec9b900a600f480b4053937201ba01ec03f07a2) (q (ReplayFast.packedGroup 6 0x20e71384851a7d01a63778e4280cf0064377903080cb0064816405d803238e202cc0190af1015e8d5852b0b1d014e162823e8033006427b801680331bdc00c402784ee009a022c4610b7d00b63e9890b0da612ec2309214803300647fa801909ee003c1b24027806a558a00cc6f7004e006403340278216006600c80690dee0064013901d008a224ca3b8519003213dc0169353226900b637c8019209e0064378804520a6224ca3b82d109ee076c067802d00a5011637b804480a718e404985df0fa6344c8b481e5051d011600c8454803b217c5c740198de20194029801d008a06a496286a500ba13dc00785e5205616442fc8019247a015a00ec6f10039011602986f100b2007424184f7001e011476088930105011624184f7001e161c760886d1f51007600e804480b313dc007904680a71bc400e80bf008b13dc043402b9bde148471f401d803a1bc401384f7001e407a00ec2a50906500428c92ab0bf246a400e86f1010a13dc00782a5208e120c6408d2900a63b0200ec6f1003a0a9424184f7001e023c8bc401d8de213dc5c582d7003a003c82382a509063204042803909ee003c9559179280217e440f8519011a34a484188dd0346321c7b28fa90306155c136895b25020364022849f00b200aa00ec08b0de213dc0078135209a0ffc15d84d10039023e41088b5209a254c823408b89ee2e2c241800f01162374378808c81170b5c045408da08e320478d408b89ee003c3788bef234e207c22c82bb26763d92044c56303360e62026c4f10a7e18e4499402d8342013431c87d30876344c8b48cbb03c600b40544079a6a617642ae84f122ee01e45c34087801e391a041d2471e3501f66f788dd1c0101e6264809307421a7c0d485d923ba14fc127406d839a22b2034c4f70045019e27b800f1b7d019627b800f1b81012e2ab8183279a4eb2024d2b32b4e044a016c3fb022a1d1c27f4017818e005a00cc6f10df23b3a00bc019005a005c352805d0092012c0078078809701a427580b90bbe019a024c017005a003c032402d802e0064016807d1a12020c2ef806909d602e4822855d0df2332c827848d165211b42a1853f0c7a18dc8b3803d173a52a2016c02d002e006403e8d090ae209cc7fa8e450bbe012c21d808300d213ac78c8c8108e61204235846d0092413a025c5711dea3f3c15d80270186452c0b3864b203a3afc275933f010d01262a1853f0c7a18dc01bd27929b100b600b8037003200b437b85df087649e40418153034607dc0eb830d03a213ac8a190450f7232ec82f402d803200dc00b807d1c8a15c40a985df034610ec0fb81d724f20c3446e80c3010613ac03687fd036616f4a45802c808f1bac7234037802e55ec0238017003201f46848e45004e407401b8ff502a6012402582bb00d213ac05c88dd2836207c84386f920be0d1482c8f73112e06940c081b703ca54040ee82d7281900de15d8027203a00dc03484eb0172177c0a990450aba069466586f10df2021ca008519265204548ba88050726450c0d9905e810f11cca5190530c72413a03ec6f7002d011e2b880170032177c0a9804900fa01a427580b9010e417c2468b2924c6528c486854304fa19b437b8d0904aa459c3eb804710b9021e9cc8d0a80fb009c37b901c802f031c00b4067891a2ca403394a2802f005c71c406d89d601240a981f703a2450c44181150e8213fa016c06908d611c404794b703b9005e01680c3002e3ab2033c5430a7e18dc0334017801e005a033c63d22ce07ac42c402d9c72030c7568017206601f400c806d018600b421d8cbb0f72019a016c2bf150a030c7e38089005a3abc7398897036e021c7308503104e207c406908302c900b67e382bf005a027a044cfc7150a141c079808780921032016c81f2106209c40682bf150a00b48068f4f112e06dc0b2407da066006403e806da73201b203eca85018601f475a90131eb6060ca5f407d884a365c805406f85b24622016c7d30bbe136c016809f036e207c0d6890880cf40e48068eaf09b6019a00cc0c7003101963788027203d0066032802300de006416a406f9c72019606180650046006403e806f0112008c00c80870046006421f84c70d4a01742f287b50b2237c450f8179034a06ac9d5881f2106022c0008e751d1a0f6415d8685249e418c26c408b9e363b049508f6480df0194011807d003201bc044ce9700023fda037c02300de412475d848109aa1794aaa406f804613440448179035606549d5881f0df201bc75e40898d4a01742f287b51eda40acaaa94111be212c4576847323aa32e203ec023003201f4043cebb0002413203ec065004600641b2806500460064043807d02a60124013808900960a947529269203d022637881530092009c6958ec1203e411c7d49263295e09f440f94631eca4ac49f681cb038e0f2a043c0650046006403c407d8de23c6ca97904680f31bc4189406581860194011400185ba138434982a506322bbc416800080e306dc95840659d5a006400b40458142432c184402da2c6027a011c023005a3fd201bc6f10df240249cc9004805b1bdc7f2802380ca16d40228089035213240498023006e01940438071004e342426885e50de200b403c808b0072120c4499477089e14642fc8891272a426c9b785930abe185c03e87b104ce43ac1f240798352) (ReplayFast.packedGroup 6 0x413c7b184851902411426185e326e6146424d40f384ee126c1fe851926e6320a03cc02d1e32013c273802d087e04e403b80cb00f234848258d2301e641149d889d11902154440f85f908e6508c9ac863902c64b1c3428c0281e7139c36e84891a5a407203cc02d1c89013e05b802d82720504016804f00f2177401c80ab019637bca37881f01e6046c78440f389e211e40794079927e3c5a027c0af005b050409c802d00f2013c082803900aa51bc40f90870232410c640847301f50466a37881f210e0b6405681b7112d041624292d080f300b409c804f127e032c721404f805a04e449f809e805b050409c8055009e01e401693b11902207c239908701f500b603c804f028202ac0a18d97015600b480b40798272013c04c80772269013e0a084f10272013c06585dd00a638fc0ab81191c5d014e055802c809f050409c8039087e015402e8151012a01e40328019020a11cc8dd844d0126228444c889f1146013c406883b103a4fdc1338159017a03540bf8be9100203fc06181f9063a014a0acc1910db20e345c741058c7202ac929810480f30b8403c415185c2029405184f10b3600e423c807900ca055c92385cb1132228c94a9087103a05420abc479248e226445288330a76136c02a843f0d1a4f5a0a8d31d21264b3c12693f6828305040a88f148283050409c815102ae05640af89d10c0241220b0c5850b0602e42aa85532615057e49f905482b304e40ab81510046139c03b81590a42274464081210bf211cc68b8d1b26e23e8c31c92c727ea53bc12487d522d105660a881412081055e0a88023019639020aad4eb05e1054603181390282008c0358532829b11e406b81568283053409c8141127e365c2f180632092053e26194e5203105360a08063016905060118141019637ba0a0c13900460504065893f00ee390c27380ab1c5e12245d54141804604e40658e41264a136c49f81411c86130c2738055185a30c47088e010bc629b40ca810f26e6477421a907a828311e426d803901aa50bc0df8311105a520c9a04139818e366c0638141027234b46d44141827204dc0a08dbf00c636ec0a4c0ab0dea36f40a1c5dd023505060668136827f184c37a84df209104e609b80cd019634fa09bc017012104d62ee93a08267179c9bd4131834a158c07087bf257504be2f187c1058e28d40d592f3268e4e0c1b541098196003a022c00f09ce177426293a10d3212f43e9804481cf003c26293a10fa6039c084412b801e131434c866b0ce201b43f086b881cf1ebc00784e70d321f843b880e72aba536a094c5e3098a31543e081ab268e1ae42af8c74824f0b6499d41018d1a0b6408041058fa60414689410da18e421c16c8b8f02be204a06bc4db088221dc342839680af09dca83402d898600b402b406994da1db202bc89703be035a016c4e70dba17742138897049e1f4c01681df0a7e0434894806906aa015a01ec9e90079009608d801182c6004431c848909ce07cc0f7802480eb00e402a808100ea2062079d473097653aa044c5e3098602240cc80f2824b12249298639258e427c33c411d89860e8208dd4e5095601ca08cd21b29c9044601c81a30662477c0888519027648a208bc26f22a904562738639091211a436d93f5248101ce273863900e6058a089d289020f0a7c083410f812e158c1ba4045808a1b6a086c6db08c25162085c00f0d321ed42f0951f0896164a084c00f09ce1a6436d84c50d721fec3fa866707060c9a083c5f901c9041689486d282071f7425584e70a02087c90c40898986139c044410189be1564a8a908e81af157406b40578aba13c425f84ab0d42015a034c4c31c92447c03440fb992a12ac2ed87d3121634c4a9c40f9898606c4ab8871d00d103ce2b180970a5621e200ec01d105903be1529024800b1384171906905660012075cc092a21029e2b5856d291e4dd202fc0a700bd01b6036852c81d3029c96140e78b62003a072d569001d038e986800e81bf029c1e740dd855e043206dc447105903468909582819f11cc09d8af6818f033400b40a7898a003a036c4e7001d01a62ea959c806b00d403480cb00c901a671f803580d200d406580dd010e06a4962806d23ea20b442f94b1012501b60d480c7019d00d601a847300ba178c053937b09c601660668d3f1c4e11e4717403580b200d4065806c819f033c0688f2e80db021c0d4809100da4b1406d406d812201b401140dd8dd602da036c1a901b629c406180dd024e01b40e684eb216e461206ed1f5105a217c96080bc81b74ab4049403580d2017401a80a7034a30b46188f2e806b01646ee85e3006a38bc271848926f6029e3758e44806b34fc06e91f5105e22a46f780352ac6099c06d82dd1c82166431686eb1c8a187417a867b1c36223c9f482f9014e380206ec5e30986139406e8e2f09124e8206ed1f5105e22a4416885f09c21bac9d78e450a76438c9df8e1b2582380206dd2ad1c21006600c884681a7006408e40d180323012067c019180d030e00c8fc6817b00647ab40bb803233ea05cc0190ba102de00c9032816b006481740b180323f92057c0191e1902a600c9034814b006467a40a3803233e2050c0191ce5027e00c9030812b0064805409380323e62048c0191b61023e00c8e608117006475b408780323ab202cc0cd00b101a603380cb00d1)))) (q (q (ReplayFast.packedGroup 6 0x1d2488b40118022565a030c03109da009401180490026033406581a50112018436e8473021634fc7208e011c86018e13b803906f9009601880230092004c06680cb015639146df802500a7413c242805280bf131431c805e80c31224544405fa12a01b2024c00f016d008e018802300260334055805f009a018446e80490bba00fca37881f210e0afc0a482d90dea04340938055015a3f340db80fb019e4f52030c0ab002600c402f8023009a04fa02fc031002602ac01180cb019a34fc49f8e43009b050c01240238062005c048893f013e18e417080bb0046177c68987d3226e01340f2876b0365008e352802280b348f46de826f1b0501266b8893f1ec100de1008e108063012403c80311fb603342678d9a806301240188079007e00dc02c8061203a3d446d484c528fe0a9416c8041204a09ac7c884df1f7a406402f8497026900de024803f087e00c403c801300b201846728f51056636a493a82d9020224fc40f804104d6406480d90871f223ef42ee881305e629b40db8909041e10ec689856504c200da030cd2d009101660668078809301e40658e270092391402c86991c5e139c36280ab246620b4417889b103622a40308e3f0b3218b4181824b019a34fc01c886d238a53fa030c01300f2032c0248e45185a30c427381a50dba03347978496809301e406580311c02012471f85571c5e018426d9090809301e400980cb1c4e38bc030843f006238046168c310d1a38548a6908f072238447208e1b01f21bd45368e428063004c04a803111ba406426f8fdb007e51fc16c82a5103e40948438da900e202ca018c01300f2018c044809501c2063c04b84e7013a3fd434c84c506ea130401880330092054c6cd409d9a5a0252044c5e3098626c404481311a45025603c80cb00c6391434c84e7012e13141ba856b0ada025403c80cb0d3238bc6168c3109ce02ac919882f1152166431683030dbe095c0668133092e4484095867a80c7004c46e809d0146018c80c40a389b6184c04ec01300f2032c6188c2d011238fc717806111ba1e84720409581960162044c4e7011100be134802e80f3004c076800f016202dc05180a5012a136c03c805d002e49d415f93610182024203cc01300ea237405e809500c2136c00780b705c2119c1e1806480eb003c0114073890a1002034c1132835014e13b8074805b048448b826d2321005621f91e4802700b400784e7098a004c00a806901be3bf47a28053190604d423980731fde4ec42ab83fd103e09dc06b8ff309123f6a039d0e3054a3ed46388127103d01a600a8013005a1a6400784e7098a3bf47f884df00a642047a2810f1fde11d49d84053802600b40848e26802b004c016800f019a366a009c02d001e1314273869900d2015400a80df0026014c04c85dd026a11cc01594eb1e12565c78b827724560ff428c81791c921dd2029c01300e500ae40f8899022645e2009c02d002a037c0348055087e003c26284e70d3200ac04c8c832756207c41194eb1036177409a847319020ff4966846f04ce17e481f81f90026405c13b95972085004e072800f0d320474871801300064432015c02d002a037c034800f098a139c06581351c02014c71f802b0aae126c0a68e43091238ba029c02d00a6003a00ac06900720154016800f098a139c34c801500f23c540538f1302963b6404b83750ad615b40688f09022a3c5c2428277013903466348699001e139c9fe8479067a4f6c13b829f01a23c5a053c015005a1a6400784e7098a01a403c8f1509be015408781291db23bbc0df8bac80f30054039c02d021237ba00ac069005a003c26284e70d3201cc07b8079208214840c4804f0096153c00a8f5e80f3420408d80550d32003c27393fd098a343c7ae809706ea046403c9281202e3e8408a80a720860a7c13b922b268603d41fe4119801e139c239813281ef01a4039803900aa00b400784c509ce1a640878c832756209c40f88231112421ca75881b0bc61b74094847307fa4b34237807f0bf203dc07286b9053e1e3c08c814f04ee412208ccc8321024a3c79c82fb07b501e600784e70d320e5c03c881f113211f49d5407380d200b400784e70d320464084800f09ce1a640558e411c7e00ac2a8814d1c5e126c0398e428233131408781290196386c72082911c0101e600784e70d320552034c02d001e01a40668d6080d300b400784c500f2037c09a80cd08e601a46418c811b72003c262813508e64b342fc80e5053e4eac40f80cd01be438c6b88105824e363a03cc02d00f2041408c8db91b76046e2a8804f8a42320402793ce823300b4066800e820b003c26284e70d32043c0668c832756207c8418d71254236ea03cc02d00d3003c065800f019a34fa025c04b08de013e2e5847301c500b60168ff5009e00b4034807902071bd47f94079816217740558d9702363f6a034c02d037a02c2027c02d1fe2137c02786131c4d013e06580b0805b00b478c806900f2013c0168139007201542ee904f090a040c7228c81208a157426182771b4e22aa081c0cb009d01a60168f19009e01e4016813900ee17740658e4500d2320482284c311fa539480e40699a42177421384e708e6508c36e813524a618e490290450956040c9fa86db0a7e27443ec85f900d2049203cc02d1e3201e4027802d0272032c722904b2102) (q (ReplayFast.packedGroup 6 0x74059401988f2113a002c76522020512000c001002201246e08043009200dc02080051e36006482384c313ba1464152940108e6502200cc049006e001478d88dd1eca060c02085dd004a0064829959700e6414200cc049006e001478d88dd1eca00cc5b888252182209c42d85c70aae060c6948d2b1a4e009469280410b3602ac49f9051091200c400c8fd10346014c7d4860724ee00b2029c2f30346139421d81350952332c12482ed03b9006615f87970032160c28d84490a3e1ab43458689261602e2018c049006e001478d88dd1eca00cc5b888231036207c8418557030601542cd83fd259a01fc8dd826704ea17e406c81451f5204444228fd111ca02e400c40259a4a01040248037000a3c6c694901f11ba00947b28031208d00a601492a90e4a1eac35c4029866600a2024c001019a0102021c0111fed00de0008036802b13843498014806f00dc008904d09be0b64077402d857e00b2018c03316e2208c40d881f210e001426d86ff21ee476a015c09701d5009e01d818924ad008e344868b2635001601880230056009c01180bb05c200c4002802b00aa00ec8569593105a02dc4108217018606ac797402780ca4d5c9d840058062009c0118005016d00c60118040804f008c007809f0dde02a2012c47911f9008e01580550076009c0118011004a564c8234025804600149d888252182062401180110d4a349469480490a42274430285fb004a010a011c0270062008c8228053202e138c09940539a5a3fba018c02b2762207c8438053006200ac9d8881f210e015c008942c80af00ac9d8881f210e2022029c4c500225172024c011028d00c60118134804f00ac0138053002200c40db8057105a208402f8563032a3db426185e3143e4dcc3a385190ac6025c01580530092004401881b700ae20b444d8077007603b47fa8535089a1c6c38f86a3284500c60248053004e178c015805500620164844805f99064eac7a240598bc6130c0768a1f26e64f0c3a3922080633d94829904d0f7e065445693c31fa248d453280308093014c2f184c3005600ec07680110092287c9b9874728de207c8438057036e48849e14057a32e20c4270904c80930044029802b00aa00ecac9804880a7008ca044027807605ec04d802b02ba008c40f908723ea0044a0480488047008c01380111fea00147fb4049a09a42047b24023804e11cc01580530986178c01180f30055008e011804900ae12248298d97203d015e0119050809311cc024405388e6320401190470093138416e8048804f1a94239802b00aa03b401380111fee02349408fa9025e3f440c38c9f07fa11bc966881f04ee09a429188a520a223c42448599203d012601d916f18f220b4410889b28ce4eaa013c473004e1224013802b14623f6c94d82a5297e4d5c7c291e1030e18747f782f51f69009e0158a31004e3fca015c137019a00ac6cd404583121c8a021c8d702c1010600880a8806f00446e0402b946200aa018c18715e500ae01180a9019a3702012c6a7016e032c00890531fea28c47224019831a5582009c8292941002e00580bf00b9002e05486eb00150036152803309ba154494c947f001a428a005c0b1016e02a400b8091001602d400984dd007e10fc152947f2532209c2ac880d017a4c9c9cd4013816210fc05480b7001602d426e8017012201942a89298801702c401f80a903aa002c8c390e3018642dc16d826b0025002e05480170122019c0588351012600fc04c831905b60a94a3f8867104e208c4068839273642841c6800b004a02f446e895f003202bc06180d302ce03f407f807b29d90096058861d00ca288c17580c2802722b405e4011802600c401180b1004a131406680cb1b36389c00888dd00be04d47a28ff308e6011413b91e91fdd004601180130162032c7138031019a366c0198055004a13146648ff100223fbc0a58f45031e01b40208f848023008c0098031016200940088ff31fe2137c0658e27019a366c01986a509da022436e8f4508e6015a012c0231fea004c05880ab0062013408140238062004c0118049004a23742ee803700be038c239804500a600fc021802b00e201547b090432502060c7d283fd259a099c2fc81111f9a0a94093404380a600fc009803100460124012803700be03342ee804501c611cc46e8dbd1ae236e40218b71255e4b3440f8d830bf2039414f82c70209014e0098031004601240658025006e017c06685dd01c611cc0768d3f00fa390c02a803904ee4fdc40c881710be421c0fd82010bf23844072829f058e386c03794e0808b01141e440378062008c0248013019a032c0558e451b7e013402940258062008c0248013019a00940308011006e016401f806300f236ec6b8832b1b71018e6de90491ec20e3c8214059804a00dc01f806300b201e6242807184ee4fdc40c80699042226c034405980c6004c018802300920094008818f006e13140668c0b00da01646c194af255e180c15b882708e6114442d80e303e64642031c0130062008c02480250022063c01b84c5019a36f468e806d1f4a010602094ae806f004c01880230092009400880cd019634fc7208e43010600dc0318e00806f004c0118049019600c401280111c86033469f8c2d098a063c01b806d812e03a42b5856d01c213b434c93fd00a214e4a478c090d72) (ReplayFast.packedGroup 6 0x1bc02c803f004a139c34c93fd098a039414f82c704ee506c023881f1046420c40d80810f5e001c0158d0d000100b60378b9b00b1008e00b869900de016401284c50d721afc2fc829f02590086325802500e201fa00cc6ef00a5005e063801f0032005c021806f00b210fc0088009057e4654413881f101a008402980050d0e0074976800123923222010c043003e005c00c806f00b24654411889d218a010440d82bf007e0094008800900d611cc24494012376017c28c805d23a61bfc028813b22724574023800105fa09aa00cc02500c200cc021803f000a0074016801705660024012801f001a465440f8823114a22748628041009a017c8fc84d70032474caac89350a3600ba004c0050012008c010804300aa007402f807d0aa200940278017057e25dc23c80488013008c00e855100aa010c01080310012005c037804f00b1002602a80090086009401b801f27320324020860100cd00de2a88521004a01bc02c8c81008a01c43c7803c80430024008801d00aa01bc02c803b0312010c0108052806b03340064023802200260218009002e021c004807d002e00dc00280550096009432584e70d8a130c2f180cd0dba539400f8473232a4aaca00881f0c0a146428e88a526e600b402f8035003a000426b91d328e20f4c1348022809700cc00f9195104622748628040806f00941528060801300cc00f805500de0164042803f0d4a10fc004805b08f2499401b917924ce474c9a194012556209c40f826904ea04f4078851d0a46203445288010bda183447382ef25d21d5c4788875102a0e549cd40378066007c03780590012499401282bb00ba04bc023400980de0164152806f00b200cc00f802500aa178c2619179104e208c406881b113a017cacb804100e209dc642940122e2017428c8009025e4dcc02380dd000100ce0668024802b130c2f080150a09009e008800d803e01bc02c8053001a009a014d2650085009e002801c80430a940104013951211cc007c4c50bc21ed4039400580ae0194019800f000a0152007c065004e004c06f8000800b0014032800f004e01bc02c80c7002601dc2ee80e308e600dc13b864b01ce125c9578427098a060c02593ad259a146440f8823006201742fc92ef2106206c29c91710052001c6868046800b009c03b85dd0026038c23980df018e00cc032806f00b2003c2cd8037000a00e60c18000800b01bc02c86a5275611bc40f88230002010484188a5103622742ab959700be016c93291db0dfe00e413a80d90009004e032805300660194013806f00b200fc03b85dd001e1bbc02a88dd00de016402080012b2e51fc2ab801300bd00ce0078065004e01bc02c80770bba1394640847326f5009e0328017004e1bac0328a8500a5009e032800101060194021806500ee009c065805900f24654411889d1036207c45290830066003c0c18557218a0104031805f00b611e400c924523f21bfc8ed851b01b209d4091406380ca01dc0268086804f019400b800f0aae01942cd80830112035403d8059232a0afc42689211046105441c80432a42009c0318855017102260328054810f1bac029408380ee01fe066801e801f01dc032800f00c3032c02c400f80ee0334007801f80ca00da007c00f00ca005c00f805780ca010a00fd1951046227403b807f00ca007c28c8e490dd6014c03f81df112d007e272807f28ea11cc36e400f80fe15740328f6d21c606540d2808300c2003c061801f00ad020e03f855d1eda06943da8c630bbe13940f681df0ffe43942e0407f80ca004203ec05900f7032c03b4063823e018a03cc065002d01de0128065818a019201cc03908f2268c22e8b17238a1134227825129f9019600580c500c9007e01d801e80e7240414f941b124e208c25d889d03fe1ae2036c47704ee499c083806c8093033401b400f801e0122038c485008101be065802480db016c0fd403d8bce139c24494e50c72494c9fa84ab007901ae2738baa80cf004402c804313a20152032c00f03b602c2000c0011ce9018e00081c480c30004050405f80023a9202ec0011d0501660008ddc80af000404740558002398a029c0011d810126000808a808f0004746404380023a5a020c0011d7900de0008d50806b0004627403180023132016c0011895002e00580258002021a00ec0011d75005e0008ebe802b1ed425984b1135e0a7c26c40119d7200060088015000202ac01a80408023032c00a8001015600d40088e46802b00540658016802b000400a8e450022000402340158022005400b84c5000239040128e43003a122409a401d8002005472080251c86389c00e8693000238bc220801709c22b44239848f1a7e47d465b882d11324d14923807c804b1bbc00e4015802e00040668d3f1c4e00748fa8835002900760008e46802f005c000805c802f010401284e1005a00c400e8031002e02d403580908063009401681970082005c05b8795258a030c018907f012100b601680250082005c05b80bd01221e548fa80db018500b600b804109c202f4048855700aa4242012c025016e005c0168055012100b6020802d018642b4416885f258202f402090ad105a217c01680c303224b14018c337012500b601280b716c2005c02084e1015e024404980b100aa10fc27740258dd6010200ec2d90ad24da48e681b7071a))) (q (ReplayFast.packedGroup 3 0x4aac09d826704d2146439b88f1286e51c419a800309ae056c00e400f802e01bc0348058801b007c0068043004a005c000806f00b211e40078010800f001c0128011006a009406680410086000400b806f00b201b400f40078002114c0128007019a125a003c043002e01bc02c801500490006000804100be005c0038699004a04540b1801b01d1001e0038025019a009a003c00100be005c01285e32b2e0102000c043002e0064012806f00b2004c3778053008601bc02c800100ba180c08b40018022008400b8699004a131427393fd00de0164018805f0a72033400f80010c4200b401580388003008c00b85390062) (q (ReplayFast.packedGroup 1 0x60628025019a007c0128017000e0024325800100de016426286a5001a1b1434c804308f200c4014805d001e18745368819114e0a9437f91db2802) (ReplayFast.packedGroup 0 0x1400080750015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38028 : (runProg 6 (evenMask 217) (s38028,get4 s38028 0) p38028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h56 h72 h80 h85 h98 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R Z7759 u98 98),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4328,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1547,(R Z5992 u98 98),Z1547,Z1547⟩,⟨Z2553,(R (R Z6925 u44 44) u108 108),Z2553,Z2553⟩⟩,⟨⟨(R Z164 u8 8),Z3591,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1030,Z4520,Z1030,Z1030⟩,⟨Z1830,(R (R Z6265 u44 44) u108 108),Z1830,Z1830⟩,⟨(R Z2698 u120 120),Z7087,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R u24 Z1212 24),Z5078,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u72 Z2052 72),Z6610,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2923 57),(R Z7253 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z679,Z4144,Z679,Z679⟩,⟨(R u91 Z1425 91),Z5403,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6798,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7522 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,Z7783,(R u65 Z27 65)⟩,⟨Z910,Z4364,Z910,Z910⟩,⟨(R u91 Z1586 91),Z6060,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z6989,Z2585,Z2585⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3639,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4578,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1885 37),Z6377,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R Z7135 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z520 27),Z3868,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1327,Z5124,Z1327,Z1327⟩,⟨Z2135,(R (R Z6642 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2943 121),Z7283,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4184,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1494 u85 85),Z5462,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,(R Z6844 u98 98),Z2389,Z2389⟩,⟨(R Z3184 u64 64),(R (R Z7546 u44 44) u108 108),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R (R Z7818 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z931,Z4404,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6104,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R (R Z7017 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z383 72),Z3716,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1112,Z4640,Z1112,Z1112⟩,⟨(R u101 Z1904 101),(R Z6537 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2804,(R (R Z7156 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),Z4058,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1363 27),Z5180,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,Z6727,Z2211,Z2211⟩,⟨(R u121 Z2975 121),(R Z7353 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z740,Z4230,Z740,Z740⟩,⟨Z1511,Z5601,Z1511,Z1511⟩,⟨Z2430,(R (R Z6867 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3204,Z7701,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4464,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R Z6196 u98 98),Z1799,Z1799⟩,⟨(R u56 Z2665 56),Z7045,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1162 21),Z4692,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1974 37),Z6570,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),Z7204,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z624,Z4100,Z624,Z624⟩,⟨(R u91 Z1391 91),Z5330,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7379 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4276,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1529,Z5759,Z1529,Z1529⟩,⟨(R u128 Z2475 128),Z6897,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨(R u128 Z3291 128),(R Z7737 u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R Z7766 u98 98),(R u1 Z10 1)⟩,⟨(R u65 Z872 65),Z4336,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1551,(R (R Z6001 u44 44) u108 108),Z1551,Z1551⟩,⟨Z2561,Z6930,Z2561,Z2561⟩⟩,⟨⟨(R u72 Z180 72),Z3603,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1037 u88 88),Z4530,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z6269,Z1850,Z1850⟩,⟨(R u37 Z2706 37),(R Z7118 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z498,Z3839,Z498,Z498⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5085,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u57 Z2076 57),Z6618,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2930 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z689,Z4152,Z689,Z689⟩,⟨(R u91 Z1430 91),Z5419,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z6803,Z2368,Z2368⟩,⟨(R u121 Z3149 121),(R Z7526 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z7792,(R u65 Z31 65)⟩,⟨Z916,Z4372,Z916,Z916⟩,⟨(R u91 Z1596 91),Z6070,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),(R Z6995 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z298,Z3645,Z298,Z298⟩,⟨(R u21 Z1100 21),Z4592,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1891 101),Z6498,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2766 56),Z7140,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨(R Z2143 u44 44),(R (R Z6647 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7310 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4192,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1499 u85 85),Z5473,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,(R (R Z6849 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3192,(R (R Z7550 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R (R Z7823 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z935,Z4420,Z935,Z935⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨Z2646,Z7022,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z392 72),Z3742,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1140,Z4652,Z1140,Z1140⟩,⟨(R u101 Z1940 101),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),Z7163,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4066,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1378 91),Z5196,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2220 u108 108),Z6732,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7358 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4250,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1516,Z5615,Z1516,Z1516⟩,⟨Z2434,Z6872,Z2434,Z2434⟩,⟨(R Z3234 u64 64),(R (R Z7712 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z995 24),Z4476,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1812,(R (R Z6206 u44 44) u108 108),Z1812,Z1812⟩,⟨Z2677,Z7049,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z450 65),Z3776,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4724,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),(R (R Z6576 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 Z2862 56),Z7212,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z642 u5 5),Z4122,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z5350,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z6761,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7384,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4290,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1533,Z5780,Z1533,Z1533⟩,⟨(R u57 Z2490 57),Z6906,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3297 128),(R Z7743 u98 98),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7772,(R u65 Z19 65)⟩,⟨Z894,Z4344,Z894,Z894⟩,⟨(R u27 Z1560 27),Z6006,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2565,(R (R Z6952 u44 44) u108 108),Z2565,Z2565⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨(R u21 Z1044 21),Z4546,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6362 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2714 37),Z7124,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5091,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6631 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),Z7268,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4162,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u21 Z1455 21),Z5433,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2377,Z6833,Z2377,Z2377⟩,⟨Z3166,(R (R Z7532 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z35,Z3386,(R (R Z7799 u44 44) u108 108),Z35⟩,⟨Z922,Z4382,Z922,Z922⟩,⟨Z1606,(R (R Z6076 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2616,Z7003,Z2616,Z2616⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3670,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),Z4612,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1895 101),(R (R Z6507 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,Z7147,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1350,Z5150,Z1350,Z1350⟩,⟨(R (R Z2165 u98 98) u108 108),Z6665,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z7315,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,Z4206,Z716,Z716⟩,⟨Z1503,Z5509,Z1503,Z1503⟩,⟨Z2411,(R (R Z6856 u44 44) u108 108),Z2411,Z2411⟩,⟨(R u128 Z3196 128),Z7564,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R (R Z7828 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z4432,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),(R (R Z6144 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2652 56),Z7028,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z406,Z3749,Z406,Z406⟩,⟨(R (R Z1144 u85 85) u88 88),Z4670,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),(R Z6548 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z7170,Z2824,Z2824⟩⟩,⟨⟨(R u80 Z596 80),Z4076,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1382 91),Z5221,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),(R (R Z6741 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,(R (R Z7363 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z757 80),Z4258,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6878,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3241 128),(R (R Z7716 u44 44) u108 108),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,Z4490,Z1003,Z1003⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨Z2687,Z7059,Z2687,Z2687⟩⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,⟨(R Z1199 u88 88),Z5063,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1998 101),Z6586,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7242,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z666,Z4128,Z666,Z666⟩,⟨(R u27 Z1401 27),Z5363,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R (R Z6772 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3102 u108 108),Z7389,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4308,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1537,Z5910,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z6911,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3306 128),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7777 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z904,Z4352,Z904,Z904⟩,⟨(R u27 Z1571 27),Z6034,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6983,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4560,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6370,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R Z7131 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5104,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R (R Z6635 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z703,Z4172,Z703,Z703⟩,⟨Z1470,Z5444,Z1470,Z1470⟩,⟨Z2381,(R Z6840 u98 98),Z2381,Z2381⟩,⟨(R Z3179 u64 64),(R (R Z7539 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,Z7805,(R u1 Z39 1)⟩,⟨Z927,Z4390,Z927,Z927⟩,⟨(R u128 Z1645 128),Z6086,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2626,(R (R Z7009 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z335 72),Z3692,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u24 Z1108 24),Z4622,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1899 101),Z6517,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2800 u120 120),(R (R Z7152 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z560,Z3931,Z560,Z560⟩,⟨Z1355,Z5156,Z1355,Z1355⟩,⟨(R (R Z2169 u98 98) u108 108),Z6678,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7346 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z735,Z4220,Z735,Z735⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨Z2418,(R (R Z6863 u44 44) u108 108),Z2418,Z2418⟩,⟨(R u128 Z3200 128),(R Z7693 u98 98),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,Z7837,(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z4446,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z6189,Z1787,Z1787⟩,⟨(R u56 Z2659 56),Z7039,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3756,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4684,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1970 37),(R Z6558 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,(R (R Z7181 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z608 80),Z4088,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1387 91),Z5316,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6748,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7371,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨Z1525,Z5718,Z1525,Z1525⟩,⟨(R u80 Z2465 80),Z6892,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3251,(R Z7733 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z149,Z3575,Z149,Z149⟩,⟨Z1018,Z4506,Z1018,Z1018⟩,⟨Z1822,Z6238,Z1822,Z1822⟩,⟨(R Z2694 u120 120),Z7064,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z478,Z3813,Z478,Z478⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5073,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2019 56),(R (R Z6603 u44 44) u108 108),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z7248 u98 98),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5377,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,Z6776,Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7513,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z830,Z4320,Z830,Z830⟩,⟨Z1543,Z5965,Z1543,Z1543⟩,⟨Z2541,Z6921,Z2541,Z2541⟩,⟨(R u128 Z3313 128),(R Z7754 u98 98),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z7760 u98 98),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4330,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1548,Z5994,Z1548,Z1548⟩,⟨Z2557,Z6926,Z2557,Z2557⟩⟩,⟨⟨(R Z166 u8 8),Z3593,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1031,Z4524,Z1031,Z1031⟩,⟨Z1831,(R (R Z6266 u44 44) u108 108),Z1831,Z1831⟩,⟨(R Z2699 u120 120),(R (R Z7088 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z491,Z3833,Z491,Z491⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5081,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u72 Z2055 72),Z6611,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2924 57),(R Z7254 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,⟨(R u91 Z1427 91),Z5405,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6799 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),(R Z7523 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z7787,(R u65 Z28 65)⟩,⟨Z911,Z4366,Z911,Z911⟩,⟨(R u91 Z1590 91),(R Z6062 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),(R Z6992 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u72 Z284 72),Z3641,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4580,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6386,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2748 u85 85),Z7137,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨Z2137,(R (R Z6644 u44 44) u108 108),Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z7284,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4186,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1495 u85 85),Z5464,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R Z6845 u98 98),Z2392,Z2392⟩,⟨(R u128 Z3186 128),(R (R Z7547 u44 44) u108 108),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R (R Z7819 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z932,Z4412,Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6108,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2641,(R (R Z7018 u44 44) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3718,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1114,Z4644,Z1114,Z1114⟩,⟨(R u101 Z1933 101),(R Z6538 u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2805 u120 120),Z7159,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4060,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1365 27),Z5184,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,Z6728,Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R Z7354 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4232,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1512,Z5602,Z1512,Z1512⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,⟨Z3209,Z7702,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z4468,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,Z6198,Z1801,Z1801⟩,⟨(R u56 Z2666 56),(R (R Z7046 u44 44) u108 108),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1164 21),Z4700,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1985 101),Z6572,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2857 u120 120),(R Z7205 u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z630,Z4104,Z630,Z630⟩,⟨(R u91 Z1393 91),Z5340,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6758,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7380 u44 44) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4280,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1530,Z5772,Z1530,Z1530⟩,⟨(R u80 Z2476 80),Z6898,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3293 128),(R Z7739 u98 98),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R (R Z7769 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R Z878 u85 85),Z4338,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1552,(R (R Z6002 u44 44) u108 108),Z1552,Z1552⟩,⟨Z2562,Z6948,Z2562,Z2562⟩⟩,⟨⟨(R u72 Z184 72),Z3613,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1038 u88 88),Z4532,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z6277,Z1851,Z1851⟩,⟨(R u37 Z2708 37),Z7119,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z6621,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),Z7261,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z690,Z4154,Z690,Z690⟩,⟨Z1446,Z5421,Z1446,Z1446⟩,⟨Z2371,Z6804,Z2371,Z2371⟩,⟨(R u121 Z3150 121),(R Z7528 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7794,(R u65 Z32 65)⟩,⟨Z918,Z4374,Z918,Z918⟩,⟨(R u91 Z1597 91),(R (R Z6073 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),(R Z6997 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨(R u21 Z1101 21),Z4596,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1892 101),Z6500,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2768 56),Z7141,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1345,Z5138,Z1345,Z1345⟩,⟨Z2150,(R (R Z6648 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2948 57),Z7311,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4194,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨Z2404,Z6851,Z2404,Z2404⟩,⟨Z3193,Z7552,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R (R Z7824 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z936,Z4422,Z936,Z936⟩,⟨(R Z1733 u38 38),(R (R Z6141 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2647,Z7023,Z2647,Z2647⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3743,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1141,Z4656,Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2811 56),Z7164,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4068,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1379 91),Z5197,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2221 u108 108),Z6737,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7359 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4252,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1517,Z5636,Z1517,Z1517⟩,⟨Z2435,Z6874,Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R (R Z7713 u44 44) u108 108),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1000 24),Z4480,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1813,Z6209,Z1813,Z1813⟩,⟨Z2681,Z7050,Z2681,Z2681⟩⟩,⟨⟨Z455,Z3778,Z455,Z455⟩,⟨(R (R Z1196 u85 85) u88 88),Z4732,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z6578,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7238 u98 98),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5352,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z6762,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z3089 128),Z7385,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z815 80),Z4292,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1534,Z5829,Z1534,Z1534⟩,⟨(R u57 Z2493 57),(R Z6907 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u128 Z3300 128),(R Z7744 u98 98),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7773,(R u65 Z20 65)⟩,⟨Z896,Z4346,Z896,Z896⟩,⟨(R u27 Z1564 27),Z6007,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2567,Z6953,Z2567,Z2567⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3618,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1051 21),Z4548,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6364 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7128 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5092,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4164,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u21 Z1461 21),Z5436,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2378,Z6835,Z2378,Z2378⟩,⟨Z3167,Z7533,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R (R Z7800 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z924,Z4384,Z924,Z924⟩,⟨(R u24 Z1608 24),Z6078,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2619,Z7004,Z2619,Z2619⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3689,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1105 21),Z4614,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1896 101),(R (R Z6508 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,Z7148,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),Z3885,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1352,Z5151,Z1352,Z1352⟩,⟨(R Z2166 u108 108),Z6666,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2952 57),Z7317,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,Z4210,Z717,Z717⟩,⟨Z1504,Z5519,Z1504,Z1504⟩,⟨Z2414,Z6858,Z2414,Z2414⟩,⟨(R u128 Z3197 128),(R Z7688 u98 98),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R (R Z7830 u44 44) u108 108),Z88⟩,⟨(R u27 Z954 27),Z4436,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u56 Z2653 56),Z7029,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4672,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1961 37),(R Z6552 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,Z7177,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z602 80),Z4078,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1383 91),Z5224,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),Z6742,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7366,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4260,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1521,Z5670,Z1521,Z1521⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6879,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3245 128),Z7719,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4492,Z1005,Z1005⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨Z2688,Z7060,Z2688,Z2688⟩⟩,⟨⟨Z471,Z3787,Z471,Z471⟩,⟨(R Z1200 u85 85),Z5065,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z6588,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2871 56),Z7244,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z668,Z4130,Z668,Z668⟩,⟨(R u27 Z1402 27),Z5371,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨Z3105,Z7392,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4312,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1538,Z5954,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z6912,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u128 Z3309 128),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R (R Z7778 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z906,Z4358,Z906,Z906⟩,⟨(R u27 Z1572 27),Z6036,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,(R (R Z6985 u44 44) u108 108),Z2578,Z2578⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3633,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4564,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1878 37),(R (R Z6373 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2732 101),(R Z7132 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z511,Z3863,Z511,Z511⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5115,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2122,(R (R Z6636 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2940 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z704,Z4178,Z704,Z704⟩,⟨Z1476,Z5447,Z1476,Z1476⟩,⟨Z2382,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2382,Z2382⟩,⟨(R Z3180 u64 64),Z7540,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7808,(R u1 Z40 1)⟩,⟨Z928,Z4394,Z928,Z928⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6088,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2627,Z7010,Z2627,Z2627⟩⟩,⟨⟨Z352,Z3696,Z352,Z352⟩,⟨(R u24 Z1109 24),Z4624,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1901 101),Z6518,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2801 u120 120),(R (R Z7153 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,⟨Z1356,Z5165,Z1356,Z1356⟩,⟨Z2170,Z6684,Z2170,Z2170⟩,⟨(R u57 Z2956 57),Z7347,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z737,Z4224,Z737,Z737⟩,⟨Z1508,Z5588,Z1508,Z1508⟩,⟨Z2420,(R (R Z6864 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3201,(R Z7695 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7840,(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,Z6190,Z1788,Z1788⟩,⟨(R u56 Z2660 56),Z7042,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3757,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4686,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1971 37),(R Z6560 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u120 120),Z7182,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4094,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1388 91),Z5317,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2294 37),Z6750,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7374,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z770,Z4268,Z770,Z770⟩,⟨Z1526,Z5736,Z1526,Z1526⟩,⟨(R u128 Z2469 128),Z6893,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3252,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3578,Z161,Z161⟩,⟨Z1019,Z4508,Z1019,Z1019⟩,⟨Z1824,Z6249,Z1824,Z1824⟩,⟨(R Z2695 u120 120),Z7065,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,⟨(R u24 Z1206 24),Z5074,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 Z2028 56),(R (R Z6604 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7249 u98 98),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z676,Z4138,Z676,Z676⟩,⟨(R u91 Z1422 91),Z5379,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨(R u57 Z3123 57),(R (R Z7515 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4322,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1544,Z5968,Z1544,Z1544⟩,⟨Z2547,(R Z6922 u98 98),Z2547,Z2547⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7755 u98 98),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R Z7763 u98 98),(R u1 Z6 1)⟩,⟨(R u65 Z859 65),Z4332,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5998,Z1549,Z1549⟩,⟨Z2558,Z6927,Z2558,Z2558⟩⟩,⟨⟨(R Z167 u8 8),Z3598,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1035,Z4526,Z1035,Z1035⟩,⟨Z1834,(R (R Z6267 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2700,Z7089,Z2700,Z2700⟩⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5082,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2058 u120 120),Z6614,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u57 Z2926 57),(R Z7255 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z681,Z4148,Z681,Z681⟩,⟨(R u91 Z1428 91),Z5409,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),Z6800,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3376,Z7788,(R u65 Z29 65)⟩,⟨Z913,Z4368,Z913,Z913⟩,⟨(R u91 Z1591 91),Z6066,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),(R Z6993 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u72 Z287 72),Z3642,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4584,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u101 Z1889 101),Z6394,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R (R Z7138 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨(R Z2140 u44 44),(R (R Z6645 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2945 121),Z7290,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4188,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1496,Z5468,Z1496,Z1496⟩,⟨Z2395,(R Z6846 u98 98),Z2395,Z2395⟩,⟨(R u128 Z3187 128),(R (R Z7548 u44 44) u108 108),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R (R Z7820 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z933,Z4414,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6116,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2642,(R (R Z7019 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3719,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1138,Z4648,Z1138,Z1138⟩,⟨(R u101 Z1934 101),(R Z6539 u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2806,Z7160,Z2806,Z2806⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4062,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1372 27),Z5190,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2217 u108 108),Z6729,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4244,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5606,Z1513,Z1513⟩,⟨Z2432,Z6870,Z2432,Z2432⟩,⟨Z3211,Z7703,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨Z1808,Z6202,Z1808,Z1808⟩,⟨Z2675,Z7047,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z443 65),Z3764,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z4704,Z1193,Z1193⟩,⟨(R u101 Z1986 101),(R (R Z6574 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2858,Z7207,Z2858,Z2858⟩⟩,⟨⟨(R Z639 u5 5),Z4112,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z5341,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z6759,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7381 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4284,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1531,Z5774,Z1531,Z1531⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6899,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3294 128),(R (R (R Z7741 u44 44) u98 98) u108 108),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,Z7770,(R u1 Z17 1)⟩,⟨Z883,Z4340,Z883,Z883⟩,⟨(R u27 Z1554 27),(R (R Z6004 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2563,(R Z6949 u98 98),Z2563,Z2563⟩⟩,⟨⟨(R u72 Z185 72),Z3614,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1040 u88 88),Z4536,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,Z6285,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7121 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5089,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),(R (R Z6629 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),(R (R Z7265 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z691,Z4156,Z691,Z691⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨Z2374,(R Z6829 u98 98),Z2374,Z2374⟩,⟨Z3155,(R Z7529 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R (R Z7797 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z920,Z4378,Z920,Z920⟩,⟨(R u91 Z1598 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7001,Z2594,Z2594⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3661,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1102 21),Z4600,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1893 101),(R (R Z6505 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2778 u38 38),(R (R Z7145 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,Z5146,Z1347,Z1347⟩,⟨Z2162,Z6658,Z2162,Z2162⟩,⟨(R u57 Z2949 57),Z7312,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z714,Z4196,Z714,Z714⟩,⟨Z1501,Z5487,Z1501,Z1501⟩,⟨Z2406,Z6852,Z2406,Z2406⟩,⟨Z3194,Z7554,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R (R Z7825 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),Z4424,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1734 u38 38),(R (R Z6142 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2648 56),Z7024,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3745,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4664,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z1958,(R (R (R Z6544 u44 44) u98 98) u108 108),Z1958,Z1958⟩,⟨(R u56 Z2813 56),Z7167,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u80 Z592 80),Z4072,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1380 91),Z5214,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,(R Z6738 u98 98),Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z7360 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4254,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1518,Z5656,Z1518,Z1518⟩,⟨Z2437,Z6875,Z2437,Z2437⟩,⟨(R u128 Z3239 128),(R (R Z7714 u44 44) u108 108),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1001 24),Z4486,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨Z2682,Z7051,Z2682,Z2682⟩⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨(R (R Z1197 u85 85) u88 88),Z4906,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z6580,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2865 56),Z7239,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z644 u5 5),Z4126,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1399 27),Z5353,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z6769 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3093,Z7386,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4296,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1535,Z5854,Z1535,Z1535⟩,⟨(R u57 Z2497 57),Z6909,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u128 Z3302 128),(R Z7746 u98 98),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7774,(R u65 Z21 65)⟩,⟨Z898,Z4348,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6017,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,Z6956,Z2568,Z2568⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3619,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1060 21),Z4552,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R Z1867 u98 98),Z6366,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7129 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z508,Z3860,Z508,Z508⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),(R (R Z6633 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4166,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u21 Z1462 21),Z5441,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2379,Z6837,Z2379,Z2379⟩,⟨Z3176,Z7534,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R (R Z7801 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z925,Z4386,Z925,Z925⟩,⟨(R (R Z1629 u16 16) u64 64),Z6080,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2621,Z7005,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z332 72),Z3690,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u24 Z1106 24),Z4616,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1897 101),Z6509,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2798,Z7149,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1353,Z5154,Z1353,Z1353⟩,⟨(R (R Z2167 u98 98) u108 108),Z6673,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),(R Z7343 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4212,Z722,Z722⟩,⟨Z1505,Z5530,Z1505,Z1505⟩,⟨Z2415,Z6859,Z2415,Z2415⟩,⟨(R u128 Z3198 128),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7833,(R u1 Z89 1)⟩,⟨(R u91 Z964 91),Z4440,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z6170,Z1773,Z1773⟩,⟨(R u56 Z2654 56),Z7031,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3752,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1147 u88 88),Z4676,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1962 37),(R Z6554 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2849,(R Z7178 u98 98),Z2849,Z2849⟩⟩,⟨⟨(R u80 Z603 80),Z4080,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1384 91),Z5314,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),Z6744,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7367,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4263,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1522,Z5691,Z1522,Z1522⟩,⟨Z2463,Z6881,Z2463,Z2463⟩,⟨(R u128 Z3246 128),Z7720,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨(R u24 Z1006 24),Z4496,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1819,Z6225,Z1819,Z1819⟩,⟨Z2689,(R (R Z7061 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨Z472,Z3789,Z472,Z472⟩,⟨(R u24 Z1202 24),Z5066,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2000 101),(R (R Z6601 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7245,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,⟨(R u27 Z1403 27),Z5373,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,Z6774,Z2341,Z2341⟩,⟨(R u57 Z3106 57),Z7395,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4314,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1539,Z5962,Z1539,Z1539⟩,⟨(R u121 Z2532 121),Z6913,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7779 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z908,Z4360,Z908,Z908⟩,⟨(R u91 Z1580 91),Z6046,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,Z6986,Z2580,Z2580⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3635,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4568,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R (R Z6374 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z7133 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z2126,(R (R Z6638 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u121 Z2941 121),Z7279,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,Z4180,Z706,Z706⟩,⟨Z1483,Z5452,Z1483,Z1483⟩,⟨Z2383,(R Z6842 u98 98),Z2383,Z2383⟩,⟨(R Z3181 u64 64),Z7541,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7810,(R u1 Z41 1)⟩,⟨Z929,Z4398,Z929,Z929⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6094,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2630,Z7012,Z2630,Z2630⟩⟩,⟨⟨(R u72 Z380 72),Z3708,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1110 24),Z4628,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1902 101),Z6525,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2802 u120 120),(R (R Z7154 u44 44) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z567,Z4052,Z567,Z567⟩,⟨Z1357,Z5171,Z1357,Z1357⟩,⟨(R Z2193 u44 44),Z6723,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z7349,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z738,Z4226,Z738,Z738⟩,⟨Z1509,Z5591,Z1509,Z1509⟩,⟨Z2427,(R (R Z6865 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3202,(R (R Z7698 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z7843,(R u1 Z99 1)⟩,⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1789,Z6192,Z1789,Z1789⟩,⟨Z2662,(R Z7043 u98 98),Z2662,Z2662⟩⟩,⟨⟨Z429,Z3758,Z429,Z429⟩,⟨(R u24 Z1158 24),Z4688,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1972 37),(R Z6562 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2854 u120 120),Z7184,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5318,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z6754 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7377 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z776,Z4270,Z776,Z776⟩,⟨Z1527,Z5754,Z1527,Z1527⟩,⟨(R u80 Z2470 80),(R (R Z6894 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3257,(R Z7735 u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3579,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨Z1825,Z6261,Z1825,Z1825⟩,⟨(R Z2696 u120 120),Z7066,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5076,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6606,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,⟨(R u91 Z1423 91),Z5380,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),(R Z6796 u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),Z7516,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4324,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1545,Z5973,Z1545,Z1545⟩,⟨Z2548,Z6923,Z2548,Z2548⟩,⟨(R u128 (R Z3315 u120 120) 128),(R Z7756 u98 98),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z7764 u98 98),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z4334,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z6000,Z1550,Z1550⟩,⟨Z2560,Z6928,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z174 72),Z3602,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1036 u88 88),Z4528,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,(R (R Z6268 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u37 Z2703 37),Z7092,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z497,Z3837,Z497,Z497⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5083,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u57 Z2067 57),Z6616,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z688,Z4150,Z688,Z688⟩,⟨(R u91 Z1429 91),Z5418,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z6801,Z2367,Z2367⟩,⟨(R u121 Z3144 121),(R Z7525 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z7789,(R u65 Z30 65)⟩,⟨Z914,Z4370,Z914,Z914⟩,⟨(R u91 Z1592 91),Z6068,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),(R (R (R Z6994 u44 44) u98 98) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u72 Z289 72),Z3644,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4588,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z1890 101),(R Z6494 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2764 56),Z7139,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1331,Z5128,Z1331,Z1331⟩,⟨(R Z2141 u44 44),(R (R Z6646 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z711 80),Z4190,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1498 u85 85),Z5470,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,Z6848,Z2401,Z2401⟩,⟨(R u128 Z3188 128),(R (R Z7549 u44 44) u108 108),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R (R Z7821 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z934,Z4416,Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6134,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2644,(R (R Z7020 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3721,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1139,Z4650,Z1139,Z1139⟩,⟨(R u101 Z1939 101),(R Z6540 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2807 56),Z7161,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R Z589 u44 44),Z4064,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1377 27),Z5194,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2219 u108 108),Z6731,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),(R Z7356 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4248,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1515,Z5608,Z1515,Z1515⟩,⟨Z2433,Z6871,Z2433,Z2433⟩,⟨(R Z3233 u64 64),(R (R Z7705 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨Z1811,(R (R Z6205 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2676,Z7048,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z447 65),Z3775,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1194,Z4708,Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R (R Z6575 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 Z2860 56),(R (R Z7208 u44 44) u108 108),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z640 u5 5),Z4116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),Z5342,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),Z6760,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3076 u44 44),Z7383,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4288,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1532,Z5776,Z1532,Z1532⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6901,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3296 128),(R Z7742 u98 98),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,Z7771,(R (R u1 Z18 1) u5 5)⟩,⟨Z887,Z4342,Z887,Z887⟩,⟨(R u27 Z1559 27),Z6005,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2564,Z6951,Z2564,Z2564⟩⟩,⟨⟨(R u72 Z186 72),Z3615,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1041 u88 88),Z4544,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1863,Z6358,Z1863,Z1863⟩,⟨(R u37 Z2712 37),Z7122,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5090,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),(R (R Z6630 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),Z7266,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4160,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1451,Z5432,Z1451,Z1451⟩,⟨Z2376,(R (R Z6832 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3158,Z7531,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7798 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z921,Z4380,Z921,Z921⟩,⟨Z1603,(R (R Z6075 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2600,(R (R Z7002 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3663,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),Z4604,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1894 101),(R (R Z6506 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,Z7146,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1348,Z5148,Z1348,Z1348⟩,⟨(R (R Z2164 u98 98) u108 108),Z6659,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7313 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z715,Z4198,Z715,Z715⟩,⟨Z1502,Z5493,Z1502,Z1502⟩,⟨Z2408,Z6853,Z2408,Z2408⟩,⟨(R u128 Z3195 128),Z7555,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R (R Z7827 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u27 Z944 27),Z4428,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R Z1735 u38 38),(R (R Z6143 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2651,Z7027,Z2651,Z2651⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3746,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4668,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),(R Z6546 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2815 56),Z7168,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,⟨(R u91 Z1381 91),Z5215,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6740,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7362,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4256,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1519,Z5657,Z1519,Z1519⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6876,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3240 128),(R (R Z7715 u44 44) u108 108),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1002 24),Z4488,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1815,Z6212,Z1815,Z1815⟩,⟨Z2683,Z7057,Z2683,Z2683⟩⟩,⟨⟨Z462,Z3784,Z462,Z462⟩,⟨(R (R Z1198 u85 85) u88 88),Z5058,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6584,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R (R Z7241 u44 44) u108 108),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z665,Z4127,Z665,Z665⟩,⟨(R u27 Z1400 27),Z5361,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z6771,Z2325,Z2325⟩,⟨(R u128 Z3096 128),Z7388,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4304,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1536,Z5890,Z1536,Z1536⟩,⟨(R u57 Z2499 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 Z3303 128),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R (R Z7776 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z901,Z4350,Z901,Z901⟩,⟨(R u27 Z1570 27),Z6019,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2571,(R Z6982 u98 98),Z2571,Z2571⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3620,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4556,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6368,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5101,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R (R Z6634 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u121 Z2938 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z702,Z4168,Z702,Z702⟩,⟨(R u21 Z1467 21),Z5443,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2380,(R Z6839 u98 98),Z2380,Z2380⟩,⟨Z3178,Z7536,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3408,Z7804,(R u1 Z38 1)⟩,⟨Z926,Z4388,Z926,Z926⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6084,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2623,Z7006,Z2623,Z2623⟩⟩,⟨⟨(R u72 Z334 72),Z3691,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u24 Z1107 24),Z4620,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1898 101),Z6512,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2799,Z7150,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),Z3915,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1354,Z5155,Z1354,Z1354⟩,⟨(R Z2168 u98 98),Z6675,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2954 57),Z7344,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨Z1506,Z5540,Z1506,Z1506⟩,⟨Z2416,Z6860,Z2416,Z2416⟩,⟨(R u128 Z3199 128),(R Z7691 u98 98),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7834,(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z6178,Z1786,Z1786⟩,⟨(R u56 Z2658 56),Z7032,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3754,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1148,Z4682,Z1148,Z1148⟩,⟨(R u37 Z1969 37),(R Z6556 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7180,Z2850,Z2850⟩⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,⟨(R u91 Z1385 91),Z5315,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6745,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7370 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4264,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1524,Z5708,Z1524,Z1524⟩,⟨(R u128 Z2464 128),Z6890,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3247 128),Z7721,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R u24 Z1008 24),Z4504,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,Z6237,Z1821,Z1821⟩,⟨Z2693,Z7062,Z2693,Z2693⟩⟩,⟨⟨Z475,Z3792,Z475,Z475⟩,⟨(R u24 Z1203 24),Z5072,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2011,(R (R Z6602 u44 44) u108 108),Z2011,Z2011⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7246,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z670,Z4134,Z670,Z670⟩,⟨(R u27 Z1404 27),Z5376,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,Z6775,Z2342,Z2342⟩,⟨(R u57 Z3112 57),(R Z7512 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z826 80),Z4316,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1540,Z5963,Z1540,Z1540⟩,⟨Z2537,Z6915,Z2537,Z2537⟩,⟨(R u128 (R Z3312 u120 120) 128),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7780 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z909,Z4362,Z909,Z909⟩,⟨(R u91 Z1584 91),Z6058,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,Z6988,Z2582,Z2582⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3637,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1095,Z4572,Z1095,Z1095⟩,⟨(R u37 Z1880 37),(R (R Z6375 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),(R Z7134 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1324,Z5117,Z1324,Z1324⟩,⟨Z2134,(R (R Z6640 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u121 Z2942 121),Z7280,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z707,Z4182,Z707,Z707⟩,⟨Z1489,Z5454,Z1489,Z1489⟩,⟨Z2388,(R Z6843 u98 98),Z2388,Z2388⟩,⟨(R Z3182 u64 64),Z7544,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7813,(R u1 Z42 1)⟩,⟨Z930,Z4400,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6096,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,(R (R Z7016 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3713,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u24 Z1111 24),Z4632,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1903 101),(R Z6536 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2803 u120 120),(R (R Z7155 u44 44) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2207,(R (R Z6724 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z7351,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4228,Z739,Z739⟩,⟨Z1510,Z5596,Z1510,Z1510⟩,⟨Z2429,(R (R Z6866 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3203,Z7699,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z7849,(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z4460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,(R Z6194 u98 98),Z1791,Z1791⟩,⟨(R u56 Z2664 56),Z7044,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1160 21),Z4690,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1973 37),(R Z6564 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),Z7185,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5328,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6756,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7378 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4272,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1528,Z5758,Z1528,Z1528⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6895,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3263,(R Z7736 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3589,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1029,Z4516,Z1029,Z1029⟩,⟨Z1828,Z6262,Z1828,Z1828⟩,⟨Z2697,Z7086,Z2697,Z2697⟩⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5077,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u72 Z2044 72),Z6609,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2916 57),(R Z7251 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5383,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6797,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),Z7519,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4326,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1546,(R Z5990 u98 98),Z1546,Z1546⟩,⟨Z2551,Z6924,Z2551,Z2551⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z7757 u98 98),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38028 ok38028)
