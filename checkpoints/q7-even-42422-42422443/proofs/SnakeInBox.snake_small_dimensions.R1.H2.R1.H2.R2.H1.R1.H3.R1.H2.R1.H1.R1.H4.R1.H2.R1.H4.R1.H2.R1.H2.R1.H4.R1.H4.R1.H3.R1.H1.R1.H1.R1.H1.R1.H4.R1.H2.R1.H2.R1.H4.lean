import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s17883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125435793466) (lf 57349) (lf 57349)) (node (lf 319511) (lf 9298276008120105762874) (lf 319511) (lf 319511)) (node (lf 70925010329693) (lf 990882084149395492) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 117110136283269) (lf 6420169582758764707864) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115557187757) (lf 12012830732) (lf 106115557187757) (lf 106115557187757)) (lf 7449976939) (lf 3424567)) (node (node (lf 14966841503) (lf 9297915703657241051164) (lf 14966841503) (lf 14966841503)) (node (lf 1679499) (lf 140747824168986) (lf 1679499) (lf 1679499)) (lf 111830139851395718072385586) (lf 3441021)) (node (node (lf 26941055131661) (lf 8264925063722461151272) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120967253) (lf 90163174998028) (lf 8120967253) (lf 8120967253)) (lf 70926889492573) (lf 1116999920575774750))) (node (node (node (lf 1335443) (lf 1135014321366990912) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 9298239993616737894484) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 130857454583918) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 10268893333) (lf 8264898033328603856920) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808193998979228) (lf 130853897093168) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429788193594314358828) (lf 3178821)) (node (node (lf 1843393) (lf 9150395794262824747036) (lf 1843393) (lf 1843393)) (node (lf 7449731087) (lf 15972810794) (lf 7449731087) (lf 7449731087)) (lf 8389566549) (lf 954870333587488792)) (node (node (lf 129754989961380) (lf 7084360466799689891884) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832853203) (lf 990873288056143886) (lf 14832853203) (lf 14832853203)) (lf 139104664527069) (lf 1144021519011135528))) (node (node (node (lf 13356032135) (lf 1117010368419266646) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 2023438) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260004) (lf 3162395)) (node (node (lf 33537051025429) (lf 9297996766251510611992) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 10334978062) (lf 12819226783) (lf 12819226783)) (lf 9298226494919463764140) (lf 3514795)) (node (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 14765572188) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 810733704162213916)) (node (node (lf 26941189365801) (lf 7822257252446690033710) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492372788973043740) (lf 1071960072789655566) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358756543) (lf 810743599766863918))) (node (node (node (lf 1812111379) (lf 1135032463510175844) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026797) (lf 14765416540) (lf 35738222026797) (lf 35738222026797)) (lf 9076870067985174806694) (lf 3195179)) (node (node (lf 121508719730843) (lf 9298275989428408090648) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 13288767508) (lf 1728707) (lf 1728707)) (lf 9372026984762365821102) (lf 3482023)) (node (node (lf 31339370061861) (lf 8412526032412612132894) (lf 31339370061861) (lf 31339370061861)) (node (lf 1108007568553951430) (lf 17181769856) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615707) (lf 1116978478823964700)) (node (node (lf 1482931) (lf 9297996781644673400884) (lf 1482931) (lf 1482931)) (node (lf 53332690001951) (lf 8781713109969049321492) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969) (lf 878307492533633076)))) (node (node (node (node (lf 286727) (lf 1144021520219095098) (lf 286727) (lf 286727)) (node (lf 1515687) (lf 9298167925027583557696) (lf 1515687) (lf 1515687)) (node (lf 15101321437) (lf 120952453464106) (lf 15101321437) (lf 15101321437)) (lf 141304358772929)) (node (node (lf 7822230220957683957892) (lf 8412417942723020161048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115557138589) (lf 129754385448972) (lf 106115557138589) (lf 106115557138589)) (lf 15906726115) (lf 3359035)) (node (node (lf 12953313433) (lf 7084333436405832597532) (lf 12953313433) (lf 12953313433)) (node (lf 1695883) (lf 120957285662756) (lf 1695883) (lf 1695883)) (lf 2007219) (lf 3277185)) (node (node (lf 33538124898317) (lf 8264979106917989695528) (lf 33538124898317) (lf 33538124898317)) (node (lf 8120868889) (lf 120952453414924) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658419772) (lf 878296496611885096))) (node (node (node (lf 1089541) (lf 1008922877850550356) (lf 1089541) (lf 1089541)) (node (lf 8120639541) (lf 9298185957018279116896) (lf 8120639541) (lf 8120639541)) (lf 7852630117) (lf 3178765)) (node (node (lf 32437673631771) (lf 6862999526919656341528) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 11006148620) (lf 8523358271) (lf 8523358271)) (lf 139104127639725) (lf 3342661)) (node (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 14898937904) (lf 14966972615) (lf 14966972615)) (lf 16980582645) (lf 1008913529116033048)) (node (node (lf 1433647) (lf 8855274919476792344620) (lf 1433647) (lf 1433647)) (node (lf 14967070875) (lf 846761396367736846) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131228) (lf 878304193461829676))) (node (node (node (lf 221195) (lf 1035951072684589152) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 11006828580) (lf 1531963) (lf 1531963)) (lf 1612353544697692198) (lf 3440925)) (node (node (lf 51131384569883) (lf 9150539907251877609496) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862583857) (lf 12616957966) (lf 70922862583857) (lf 70922862583857)) (lf 62129856897071) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 9298167905236374257692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 696341) (lf 15973531758) (lf 696341) (lf 696341)) (lf 2089207) (lf 864776899690758172)) (node (node (lf 62126769446959) (lf 8855301942174068244526) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709890928797) (lf 6936669407425293664276) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099733975230) (lf 864786795295408174))) (node (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 1900595) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404841) (lf 3211569)) (node (node (lf 121508719730837) (lf 8412426952121298173980) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 129752305074196) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 70926084202545) (lf 3252619)) (node (node (lf 128105521160357) (lf 8264979101420431556638) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798001593970114710) (lf 81367081844748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114833147) (lf 1144000076588236828)) (node (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 846761396367917082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889525345) (lf 1080971125033140276)))) (node (node (node (node (lf 1204357) (lf 1008913531800387648) (lf 1204357) (lf 1204357)) (node (lf 1466535) (lf 9298276011418640646208) (lf 1466535) (lf 1466535)) (node (lf 17248821469) (lf 1071960072789655594) (lf 17248821469) (lf 17248821469)) (lf 141304224555201)) (node (node (lf 5838725143) (lf 6641539518842936737816) (lf 5838725143) (lf 5838725143)) (node (lf 103915996946589) (lf 693635714461679636) (lf 103915996946589) (lf 103915996946589)) (lf 1126030764565946594) (lf 3277117)) (node (node (lf 1286297) (lf 8855220867485170778140) (lf 1286297) (lf 1286297)) (node (lf 1794187) (lf 130852890460196) (lf 1794187) (lf 1794187)) (lf 1859795) (lf 711652313336627224)) (node (node (lf 59926672416805) (lf 9150593959243499175976) (lf 59926672416805) (lf 59926672416805)) (node (lf 991257) (lf 15569649676) (lf 991257) (lf 991257)) (lf 114852675792886373586534460) (lf 878307491728326696))) (node (node (node (lf 172037) (lf 1117009268907638868) (lf 172037) (lf 172037)) (node (lf 3825541145) (lf 9298276032309361573990) (lf 3825541145) (lf 3825541145)) (lf 128108474425509) (lf 3293453)) (node (node (lf 102815008792731) (lf 8486313005409049673752) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 1622028) (lf 8523341855) (lf 8523341855)) (lf 139104396091565) (lf 3293515)) (node (node (lf 55528357437477) (lf 7822284264148849655836) (lf 55528357437477) (lf 55528357437477)) (node (lf 1843405) (lf 17180917808) (lf 1843405) (lf 1843405)) (lf 16980549861) (lf 1116999920173121560)) (node (node (lf 34637904994319) (lf 8855446056262632734764) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810525) (lf 3221569550) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884) (lf 1008900883859898412))) (node (node (node (lf 1206988890263601156) (lf 1135030259721961483) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105016045559963) (lf 2023466) (lf 105016045559963) (lf 105016045559963)) (lf 131407277777095) (lf 3490079)) (node (node (lf 51131384569869) (lf 8412724187497681911832) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241712) (lf 1900558) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 140203907735787) (lf 3195245)) (node (node (lf 6912598055) (lf 9298194926834138529820) (lf 6912598055) (lf 6912598055)) (node (lf 134155184283858) (lf 129757136912476) (lf 134155184283858) (lf 134155184283858)) (lf 141303956283625) (lf 963856091493089308)) (node (node (lf 62126769446953) (lf 8486511175887282241582) (lf 62126769446953) (lf 62126769446953)) (node (lf 9298167940976811344076) (lf 8707556838504631844884) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841393) (lf 1008913530592428078))) (node (node (node (lf 46732801155093) (lf 1144046259834699888) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311925) (lf 15838576691) (lf 68723839311925) (lf 68723839311925)) (lf 136904835899561) (lf 3375413)) (node (node (lf 52228882915343) (lf 6641584557038233780252) (lf 52228882915343) (lf 52228882915343)) (node (lf 876623) (lf 10335158298) (lf 876623) (lf 876623)) (lf 16175194349) (lf 3449251)) (node (node (lf 127555698237604) (lf 8412724190796216795166) (lf 127555698237604) (lf 127555698237604)) (node (lf 5839167513) (lf 1153002877057400844) (lf 5839167513) (lf 5839167513)) (lf 17114816747) (lf 810734803673841694)) (node (node (lf 93091568025196665124454420) (lf 9298023806540972556346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140202699612375) (lf 8117414153830718210074) (lf 140202699612375) (lf 140202699612375)) (lf 70926621089857) (lf 1144021519816441908)))) (node (node (node (node (lf 1597575) (lf 1080971125838446656) (lf 1597575) (lf 1597575)) (node (lf 2023615) (lf 9150548947436481200212) (lf 2023615) (lf 2023615)) (node (lf 6913040483) (lf 127558113525808) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171700928)) (node (node (lf 14429642899) (lf 8486213926217247342616) (lf 14429642899) (lf 14429642899)) (node (lf 7084401006900703232156) (lf 129754385449002) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 68727060930605) (lf 3408193)) (node (node (lf 15101075613) (lf 7896017197248293535772) (lf 15101075613) (lf 15101075613)) (node (lf 1941709) (lf 14764703786) (lf 1941709) (lf 1941709)) (lf 8389599349) (lf 878297595049787416)) (node (node (lf 59926403915789) (lf 8264925065921484406828) (lf 59926403915789) (lf 59926403915789)) (node (lf 8255152219) (lf 990895278289027084) (lf 8255152219) (lf 8255152219)) (lf 139105067049149) (lf 1080956278874701864))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 12416622761) (lf 9372081032898448162936) (lf 12416622761) (lf 12416622761)) (lf 134706081079461) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 8264979098121896673304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 15838576652) (lf 17114341567) (lf 17114341567)) (lf 9298240007368016167116) (lf 3293533)) (node (node (lf 99517413531813) (lf 8265096193911231774748) (lf 99517413531813) (lf 99517413531813)) (node (lf 12470404365078758055954) (lf 15570796604) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16443547829) (lf 878294296783290396)) (node (node (lf 12752117926) (lf 9372026947921477763116) (lf 12752117926) (lf 12752117926)) (node (lf 68725718556701) (lf 120952453464078) (lf 68725718556701) (lf 68725718556701)) (lf 141304358985967) (lf 1080971124496269356))) (node (node (node (lf 9961593097067773902854) (lf 1144037463741677664) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1126003273486450842) (lf 12617932860) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407143297191) (lf 3424553)) (node (node (lf 12684861595) (lf 9150611964845915668504) (lf 12684861595) (lf 12684861595)) (node (lf 12953559225) (lf 84672327663636) (lf 12953559225) (lf 12953559225)) (lf 140203907735727) (lf 3342701)) (node (node (lf 15503581351) (lf 9150341752166807830558) (lf 15503581351) (lf 15503581351)) (node (lf 1098999269653364884) (lf 129757271130206) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664) (lf 1035913685531148316)) (node (node (lf 11216124835161333661736) (lf 7084387492795500675124) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9298154428528259072156) (lf 999880487445331988) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808609) (lf 1116999921649516590))) (node (node (node (lf 99516339658901) (lf 1144052853146370172) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570810909) (lf 15973376110) (lf 68723570810909) (lf 68723570810909)) (lf 1117020816129425576) (lf 3506485)) (node (node (lf 10551960982613777367054) (lf 8412471988117571960860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1695949) (lf 122056126218266) (lf 1695949) (lf 1695949)) (lf 16175177961) (lf 3219847)) (node (node (lf 90068884532266470469812234) (lf 9150611968144450551838) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 991319) (lf 127553683800076) (lf 991319) (lf 991319)) (lf 16846119099) (lf 1008893187278503966)) (node (node (lf 9002857885867424759972) (lf 8486511182484352008250) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9371954918371161129118) (lf 8781713113267584204826) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 116061638510497148122693696) (lf 1008908580441292858))))) (node (node (node (node (node (lf 155653) (lf 1116999922454822970) (lf 155653) (lf 155653)) (node (lf 93696104730989123072213014) (lf 8855392024062220468288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838175) (lf 1062939679261065252) (lf 8657838175) (lf 8657838175)) (lf 141304358969569)) (node (node (lf 6641530511650192507012) (lf 6641530511643681980440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399599773) (lf 16576233484) (lf 103916399599773) (lf 103916399599773)) (lf 7315742763) (lf 3473719)) (node (node (lf 1302685) (lf 6862963500321660567580) (lf 1302685) (lf 1302685)) (node (lf 1695939) (lf 11006197796) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 3539325)) (node (node (lf 59926672416811) (lf 9150368779262130241576) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510256153) (lf 990882084149297164) (lf 6510256153) (lf 6510256153)) (lf 70926889492541) (lf 1134993976845107230))) (node (node (node (lf 1597587) (lf 1144021520621748288) (lf 1597587) (lf 1597587)) (node (lf 4362543157) (lf 9372026969911710318676) (lf 4362543157) (lf 4362543157)) (node (lf 8634112179769926238370) (lf 9445804952201567518828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3514795)) (node (node (lf 12416393365) (lf 8486258962213521129496) (lf 12416393365) (lf 12416393365)) (node (lf 4362592315) (lf 114700) (lf 4362592315) (lf 4362592315)) (lf 139104396091627) (lf 3227973)) (node (node (lf 1008911880251736216) (lf 9297969746852769595420) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1695943) (lf 12616958000) (lf 1695943) (lf 1695943)) (lf 8389566517) (lf 963853892469833752)) (node (node (lf 15839109284) (lf 9297969755648862617644) (lf 15839109284) (lf 15839109284)) (node (lf 16846135515) (lf 1153002877057400846) (lf 16846135515) (lf 16846135515)) (lf 139104664527037) (lf 783720902490964012))) (node (node (node (lf 108862792450183) (lf 1135024766928781398) (lf 108862792450183) (lf 108862792450183)) (node (lf 12416524441) (lf 12013748250) (lf 12416524441) (lf 12416524441)) (lf 1099008067021611172) (lf 3195163)) (node (node (lf 51129237069845) (lf 7896161310237346398232) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 11006148622) (lf 17114325167) (lf 17114325167)) (lf 9298240007367613317292) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 8486511165991677591580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1744981) (lf 14899789918) (lf 1744981) (lf 1744981)) (lf 974951) (lf 878300893853155356)) (node (node (lf 62125695688749) (lf 8264979110216524578862) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839492374438441811996) (lf 1153052355081388046) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140204578824415) (lf 878300895061114926))) (node (node (node (lf 10134659219) (lf 1144039662764933220) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 14764925020) (lf 68723839311931) (lf 68723839311931)) (lf 136904835916005) (lf 3309867)) (node (node (lf 12684861589) (lf 6641539521041959993372) (lf 12684861589) (lf 12684861589)) (node (lf 1859779) (lf 120956211920916) (lf 1859779) (lf 1859779)) (lf 1974385) (lf 3539313)) (node (node (lf 1333096278779019300) (lf 9150395795362336374814) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1108007568553951382) (lf 130857722298476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675) (lf 1116999920441557020)) (node (node (lf 1532083) (lf 9298023803242437673012) (lf 1532083) (lf 1532083)) (node (lf 69825498701855) (lf 738675004505620506) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590897) (lf 954870335466537012)))) (node (node (node (node (lf 286739) (lf 954870336271843392) (lf 286739) (lf 286739)) (node (lf 1515671) (lf 9150666030031676768320) (lf 1515671) (lf 1515671)) (node (lf 17248821471) (lf 122052099309610) (lf 17248821471) (lf 17248821471)) (lf 141304224751857)) (node (node (lf 7822230220957885309060) (lf 8486204919017992585240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139101174472885) (lf 12012830734) (lf 139101174472885) (lf 139101174472885)) (lf 16846266603) (lf 3440955)) (node (node (lf 15100797081) (lf 8264925057125391384604) (lf 15100797081) (lf 15100797081)) (node (lf 1794243) (lf 122056797306916) (lf 1794243) (lf 1794243)) (lf 2056439) (lf 3342721)) (node (node (lf 59927477723179) (lf 9150422822457658785832) (lf 59927477723179) (lf 59927477723179)) (node (lf 991329) (lf 129749620178956) (lf 991329) (lf 991329)) (lf 114852675792889672658288700) (lf 783718703467708456))) (node (node (node (lf 1409392645) (lf 1026937276360065108) (lf 1409392645) (lf 1409392645)) (node (lf 4362543145) (lf 9150621011627589025888) (lf 4362543145) (lf 4362543145)) (lf 7315693605) (lf 3195149)) (node (node (lf 50031738740763) (lf 7896017195049270280216) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 344076) (lf 4228341807) (lf 4228341807)) (lf 139104396091621) (lf 3162443)) (node (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 1900592) (lf 16040714439) (lf 16040714439)) (lf 16712114405) (lf 1026927927625547800)) (node (node (lf 26941189349391) (lf 9297996777246626889772) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569883) (lf 990876586591076366) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196) (lf 864785695783780396))) (node (node (node (lf 352267) (lf 1080987068958376032) (lf 352267) (lf 352267)) (node (lf 33539064422427) (lf 417834) (lf 33539064422427) (lf 33539064422427)) (lf 1612353545167495206) (lf 3490077)) (node (node (lf 33537050976269) (lf 9298113859841822457880) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 1622030) (lf 35738222010417) (lf 35738222010417)) (lf 110620845065368920025317422) (lf 3457383)) (node (node (lf 1368103) (lf 8486529180390187106332) (lf 1368103) (lf 1368103)) (node (lf 6241820693) (lf 17181491328) (lf 6241820693) (lf 6241820693)) (lf 2023655) (lf 878307490923020316)) (node (node (lf 35737416605737) (lf 9150449847353957941294) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218701) (lf 891797398547021844) (lf 139103322218701) (lf 139103322218701)) (lf 9445881518900173848766) (lf 878307492130979886))) (node (node (node (lf 1220629) (lf 1117024662070427760) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 1900723) (lf 68723570860077) (lf 68723570860077)) (lf 136904835915945) (lf 3260721)) (node (node (lf 990895282651873428) (lf 9150296715071022415900) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 963883583311200390) (lf 130851816718356) (lf 963883583311200390) (lf 963883583311200390)) (lf 70926084186161) (lf 3375481)) (node (node (lf 101166412513444) (lf 8412553054010376405022) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510272597) (lf 846758097832804364) (lf 6510272597) (lf 6510272597)) (lf 16980599019) (lf 774706006654812190)) (node (node (lf 93091568025198314593337380) (lf 9298167918430513791028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862871) (lf 990876586591256602) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525313) (lf 1116999922052169780)))) (node (node (node (node (lf 1597573) (lf 1026927930309902400) (lf 1597573) (lf 1597573)) (node (lf 1466519) (lf 9372062987713613070400) (lf 1466519) (lf 1466519)) (node (lf 1843421) (lf 990895278289027120) (lf 1843421) (lf 1843421)) (lf 141303956250817)) (node (node (lf 10268893331) (lf 6862900447727854010392) (lf 10268893331) (lf 10268893331)) (node (lf 139100905971885) (lf 846761400327438362) (lf 139100905971885) (lf 139100905971885)) (lf 1941613) (lf 3309885)) (node (node (lf 12953297049) (lf 9150368772665060474908) (lf 12953297049) (lf 12953297049)) (node (lf 1925259) (lf 393258) (lf 1925259) (lf 1925259)) (lf 1728691) (lf 878288798956634136)) (node (node (lf 33538393350157) (lf 9298185926231953539112) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794139) (lf 129749620228108) (lf 1794139) (lf 1794139)) (lf 141304224768189) (lf 954870334661230632))) (node (node (node (lf 303109) (lf 1135023663659057236) (lf 303109) (lf 303109)) (node (lf 8120639529) (lf 9298276037806919712880) (lf 8120639529) (lf 8120639529)) (lf 130307497681061) (lf 3326221)) (node (node (lf 6862900449933387776138) (lf 9297969744653746339864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 14764703756) (lf 12953575611) (lf 12953575611)) (lf 132507057627309) (lf 3342667)) (node (node (lf 55528894308389) (lf 8265006121918684200988) (lf 55528894308389) (lf 55528894308389)) (node (lf 1974477) (lf 13289095228) (lf 1974477) (lf 1974477)) (lf 16980549845) (lf 1134990678310223896)) (node (node (lf 61026184060943) (lf 9150593961442522431532) (lf 61026184060943) (lf 61026184060943)) (node (lf 68725987057749) (lf 103358119886862) (lf 68725987057749) (lf 68725987057749)) (lf 2089087) (lf 1008913530458210348))) (node (node (node (lf 1206988891270258698) (lf 1135030260728823904) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855787295844221082) (lf 417840) (lf 855787295844221082) (lf 855787295844221082)) (lf 128108608413863) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 9150593950447406153752) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601592) (lf 15838576654) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203907735783) (lf 3244397)) (node (node (lf 11745435815) (lf 9298239962830412316700) (lf 11745435815) (lf 11745435815)) (node (lf 120960574963860) (lf 130856648556636) (lf 120960574963860) (lf 120960574963860)) (lf 141303956185273) (lf 1008892087766876188)) (node (node (lf 11215908654132681343016) (lf 8486529190285791756334) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8265136760400524181660) (lf 9445426601454356086804) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841377) (lf 1026927929101942830))) (node (node (node (lf 46732801187861) (lf 1135043454868357240) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311917) (lf 15839158380) (lf 68723839311917) (lf 68723839311917)) (lf 136905372803241) (lf 3391797)) (node (node (lf 52228882882575) (lf 7084306414808068325404) (lf 52228882882575) (lf 52228882882575)) (node (lf 647179) (lf 103364428267546) (lf 647179) (lf 647179)) (lf 16175194345) (lf 3473785)) (node (node (lf 90067113590792198824411146) (lf 8486511167091189219358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 794711) (lf 84665616777228) (lf 794711) (lf 794711)) (lf 17114816731) (lf 878307491057238046)) (node (node (lf 101716973625493) (lf 8412670162993851039802) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699579599) (lf 1044938477978222618) (lf 140202699579599) (lf 140202699579599)) (lf 70926620958785) (lf 864793392365174842)))) (node (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 1368215) (lf 8855446078252865290324) (lf 1368215) (lf 1368215)) (node (lf 7181475939) (lf 127558247759920) (lf 7181475939) (lf 7181475939)) (lf 9482770506746634698944)) (node (node (lf 14429708439) (lf 9297870665461944008728) (lf 14429708439) (lf 14429708439)) (node (lf 9298023808194401697948) (lf 130853897093162) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 68726792429613) (lf 3440961)) (node (node (lf 1581209) (lf 8264952078723155656732) (lf 1581209) (lf 1581209)) (node (lf 15906611405) (lf 14898937898) (lf 15906611405) (lf 15906611405)) (lf 8121131109) (lf 878300893584719896)) (node (node (lf 59927477723149) (lf 8855220876281263800364) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 1153042459476590604) (lf 6241869851) (lf 6241869851)) (lf 141304224719037) (lf 1080971124227833896))) (node (node (node (lf 1543626759) (lf 1026938375871692886) (lf 1543626759) (lf 1543626759)) (node (lf 12416622745) (lf 1466380) (lf 12416622745) (lf 12416622745)) (lf 1099008067021611234) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 8412553050711841521688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 15972810764) (lf 12819325103) (lf 12819325103)) (lf 9298240007368016167084) (lf 3342685)) (node (node (lf 125905692598437) (lf 8855392004271011168284) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 129754989428796) (lf 14430150867) (lf 14430150867)) (lf 16443416757) (lf 774704907143184412)) (node (node (lf 130854635823270) (lf 9372062976718496792620) (lf 130854635823270) (lf 130854635823270)) (node (lf 12839492374438441861204) (lf 15569649678) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358985951) (lf 1116999921515298860))) (node (node (node (lf 9961593105863866925062) (lf 1035953271707844708) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1126004372998078618) (lf 1622067) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9076870068535266394310) (lf 3457321)) (node (node (lf 14832345243) (lf 9298185917435860516888) (lf 14832345243) (lf 14832345243)) (node (lf 17248559293) (lf 9932455956) (lf 17248559293) (lf 17248559293)) (lf 140203773452463) (lf 3211631)) (node (node (lf 8486285992611741450374) (lf 8264925058224903012382) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134155184283796) (lf 130856782774366) (lf 134155184283796) (lf 134155184283796)) (lf 1153058410315186360) (lf 1035935127148740636)) (node (node (lf 434227) (lf 7822257255745224917044) (lf 434227) (lf 434227)) (node (lf 9298167940976408625308) (lf 8117414150532183326740) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808577) (lf 1135002772938129454))) (node (node (node (lf 117108525703317) (lf 1144052856904466556) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570745373) (lf 15972884590) (lf 68723570745373) (lf 68723570745373)) (lf 1117024664621465768) (lf 3522869)) (node (node (lf 10671579287) (lf 8486258964412544385052) (lf 10671579287) (lf 10671579287)) (node (lf 1679555) (lf 15570518042) (lf 1679555) (lf 1679555)) (lf 17248952557) (lf 3375485)) (node (node (lf 1417261) (lf 9150620975343705309214) (lf 1417261) (lf 1417261)) (node (lf 712729) (lf 1062934181702746124) (lf 712729) (lf 712729)) (lf 9372081034554964132026) (lf 1008913529518686238)) (node (node (lf 9002857885867424759956) (lf 9150593969139103825978) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9371950412022486253726) (lf 90163175047204) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002361) (lf 1008913531397734458))))) (node (node (node (node (node (lf 286725) (lf 1135009370007896122) (lf 286725) (lf 286725)) (node (lf 1515699) (lf 9298113881832055013440) (lf 1515699) (lf 1515699)) (node (lf 8657838173) (lf 1071946878650023972) (lf 8657838173) (lf 8657838173)) (lf 141304358969537)) (node (node (lf 7822122132367603810436) (lf 6862891440528599253016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139100906021037) (lf 12012879884) (lf 139100906021037) (lf 139100906021037)) (lf 7449960491) (lf 3506487)) (node (node (lf 12953313437) (lf 6641611578635998052380) (lf 12953313437) (lf 12953313437)) (node (lf 1794255) (lf 11006246948) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 3359103)) (node (node (lf 24741897609229) (lf 8486313014205142695976) (lf 24741897609229) (lf 24741897609229)) (node (lf 991317) (lf 1062939679260966924) (lf 991317) (lf 991317)) (lf 70926889361469) (lf 1144021518340046878))) (node (node (node (lf 1597603) (lf 963886881576763476) (lf 1597603) (lf 1597603)) (node (lf 3825639465) (lf 9372081013107238862932) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 3547567)) (node (node (lf 101165338640532) (lf 9150341748868272947224) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 9932275724) (lf 4362592303) (lf 4362592303)) (lf 132507057873069) (lf 3260741)) (node (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 1827023) (lf 1622064) (lf 1827023) (lf 1827023)) (lf 7852564533) (lf 963877532842246168)) (node (node (lf 15839232173) (lf 7084387488397454164012) (lf 15839232173) (lf 15839232173)) (node (lf 14832853147) (lf 84665214124046) (lf 14832853147) (lf 14832853147)) (lf 139104664395965) (lf 878300894926897196))) (node (node (node (lf 106507) (lf 1144031966183538774) (lf 106507) (lf 106507)) (node (lf 16711622825) (lf 16577151002) (lf 16711622825) (lf 16711622825)) (lf 1892455) (lf 3277083)) (node (node (lf 33537051025421) (lf 8265096191712208519192) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 344078) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 3359079)) (node (node (lf 8412490009117514285188) (lf 8855446047466539712540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 761941) (lf 1900742) (lf 761941) (lf 761941)) (lf 974935) (lf 837755301926486044)) (node (node (lf 35737416622121) (lf 8412553062806469427246) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218715) (lf 693635709294297108) (lf 139103322218715) (lf 139103322218715)) (lf 9445881521099734106334) (lf 837765197531136046))) (node (node (node (lf 10403094675) (lf 1117019164512288870) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504365) (lf 14898937907) (lf 33539064504365) (lf 33539064504365)) (lf 128108608659625) (lf 3326251)) (node (node (lf 14832345237) (lf 6862900449926877265948) (lf 14832345237) (lf 14832345237)) (node (lf 827477) (lf 122055723565076) (lf 827477) (lf 827477)) (lf 70926084202605) (lf 3506547)) (node (node (lf 1333096279248805926) (lf 9297969747952281223198) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1108003719927611542) (lf 140753461313646) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523833403) (lf 1134992877333479452)) (node (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 84665616908314) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590881) (lf 1008913530995081268)))) (node (node (node (node (lf 1106053) (lf 963877535526600768) (lf 1106053) (lf 1106053)) (node (lf 2023609) (lf 9298239982621621616704) (lf 2023609) (lf 2023609)) (node (lf 1843423) (lf 129749620228138) (lf 1843423) (lf 1843423)) (lf 141304224751841)) (node (node (lf 2080579607) (lf 9150287705672744402968) (lf 2080579607) (lf 2080579607)) (node (lf 106115557073053) (lf 12012879886) (lf 106115557073053) (lf 106115557073053)) (lf 16040943843) (lf 3506491)) (node (node (lf 1581215) (lf 8412499009715336232988) (lf 1581215) (lf 1581215)) (node (lf 1925315) (lf 15570599972) (lf 1925315) (lf 1925315)) (lf 2056419) (lf 702645114081869848)) (node (node (lf 59926403964941) (lf 8265096200508301541416) (lf 59926403964941) (lf 59926403964941)) (node (lf 794649) (lf 103358119936012) (lf 794649) (lf 794649)) (lf 114852675792889672121417788) (lf 878297596123529256))) (node (node (node (lf 2483134469) (lf 1035944475614822484) (lf 2483134469) (lf 2483134469)) (node (lf 4362543129) (lf 9298276029010826690656) (lf 4362543129) (lf 4362543129)) (lf 13134604257418382426148) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 8264952076524132401176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 393228) (lf 4228341791) (lf 4228341791)) (lf 132507057823917) (lf 3195211)) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 15838576688) (lf 16040845519) (lf 16040845519)) (lf 16712114389) (lf 1080971123154092056)) (node (node (lf 61026184060971) (lf 8855301941074556616748) (lf 61026184060971) (lf 61026184060971)) (node (lf 16846119067) (lf 1071941381091704846) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345000124) (lf 878307491996762156))) (node (node (node (lf 1269899) (lf 1117015862219309152) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 1466410) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 131407277777123) (lf 3359007)) (node (node (lf 51129237020685) (lf 8265105198911463276568) (lf 51129237020685) (lf 51129237020685)) (node (lf 70922862567473) (lf 14764703758) (lf 70922862567473) (lf 70922862567473)) (lf 110621361578709332567638062) (lf 3539303)) (node (node (lf 3154452519) (lf 9298185919634883772444) (lf 3154452519) (lf 3154452519)) (node (lf 121510330785941) (lf 122060555403356) (lf 121510330785941) (lf 121510330785941)) (lf 2023639) (lf 954848892238331932)) (node (node (lf 62125695672361) (lf 8265096203806836424750) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218653) (lf 8117261028144852451348) (lf 139103322218653) (lf 139103322218653)) (lf 2105473) (lf 954870335063883822))) (node (node (node (lf 29139004497941) (lf 1135039056821846128) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860061) (lf 1900663) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803301) (lf 3309873)) (node (node (lf 1302559) (lf 9297870667660967264284) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 90170288537626) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577380161132323242032) (lf 3408249)) (node (node (lf 127554691580068) (lf 9150422816960100646942) (lf 127554691580068) (lf 127554691580068)) (node (lf 712789) (lf 990873288056143884) (lf 712789) (lf 712789)) (lf 16980599003) (lf 783713205909569566)) (node (node (lf 93091568025198314593337364) (lf 9150620987438333214772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025162911) (lf 999883785980215322) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241) (lf 1135006071473012788)))) (node (node (node (node (lf 1138823) (lf 1035935129564659776) (lf 1138823) (lf 1138823)) (node (lf 1564839) (lf 9372081002112122585152) (lf 1564839) (lf 1564839)) (node (lf 17248821469) (lf 999902477677985840) (lf 17248821469) (lf 17248821469)) (lf 141303956119745)) (node (node (lf 10671562903) (lf 8264852997332330070040) (lf 10671562903) (lf 10671562903)) (node (lf 139100905971869) (lf 12012879914) (lf 139100905971869) (lf 139100905971869)) (lf 68726792478821) (lf 3350935)) (node (node (lf 1581213) (lf 6862999529118679597084) (lf 1581213) (lf 1581213)) (node (lf 8634058124478226382986) (lf 12616957994) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 9224480056518695862450) (lf 774702708119928856)) (node (node (lf 59927477755949) (lf 9150620980841263448104) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376104027) (lf 130849266073612) (lf 6376104027) (lf 6376104027)) (lf 139105067180253) (lf 1008913530189774888))) (node (node (node (lf 11074183301) (lf 1135023667417153620) (lf 11074183301) (lf 11074183301)) (node (lf 8120639513) (lf 9372063014101892137072) (lf 8120639513) (lf 8120639513)) (lf 134706081112293) (lf 3162383)) (node (node (lf 8043492070650799079562) (lf 7822257240352062128152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 14898937868) (lf 12953575599) (lf 12953575599)) (lf 139104127590605) (lf 3342675)) (node (node (lf 55528894341157) (lf 8855301932278463594524) (lf 55528894341157) (lf 55528894341157)) (node (lf 1974497) (lf 120958896275516) (lf 1974497) (lf 1974497)) (lf 16980549813) (lf 1135014318682636312)) (node (node (lf 25841409253391) (lf 9371954890327439704108) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555767837) (lf 130849266024462) (lf 53332555767837) (lf 53332555767837)) (lf 70927023726687) (lf 1026927928967725100))) (node (node (node (lf 9887652997285959254020) (lf 1135030264486920288) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1126004373065261234) (lf 1466416) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 131407143526599) (lf 3309861)) (node (node (lf 10478164998020038606860) (lf 9298167903037351002136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806492703664705568816) (lf 15972810766) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507192058031) (lf 3260781)) (node (node (lf 15503532199) (lf 9298275991627431346204) (lf 15503532199) (lf 15503532199)) (node (lf 1098999269653364884) (lf 140752253354076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284712) (lf 1008913529384468508)) (node (node (lf 11216124826914795126824) (lf 9150620984139798331438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9298167940976811344028) (lf 990873288056324116) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841345) (lf 1080959577409585198))) (node (node (node (lf 83418980732527781374738436) (lf 1135043458626453624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311901) (lf 15838666860) (lf 68723839311901) (lf 68723839311901)) (lf 1117024664621465828) (lf 3424565)) (node (node (lf 10551816850382935736334) (lf 7822176177757792567324) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 876635) (lf 13288816666) (lf 876635) (lf 876635)) (lf 17248952559) (lf 3539321)) (node (node (lf 90068884478223274941366282) (lf 9150593953745941037086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120967255) (lf 846761396367736844) (lf 8120967255) (lf 8120967255)) (lf 17114816699) (lf 954870333990141982)) (node (node (lf 103915996881045) (lf 8486457139288823463994) (lf 103915996881045) (lf 103915996881045)) (node (lf 9371954918371161194702) (lf 1044956070164529178) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926084087873) (lf 878307492936286266)))) (node (node (node (node (lf 1335435) (lf 1116999922857476160) (lf 1335435) (lf 1335435)) (node (lf 2023591) (lf 9150593983432754987092) (lf 2023591) (lf 2023591)) (node (lf 7181492323) (lf 999920076843630684) (lf 7181492323) (lf 7181492323)) (lf 9482770504547611443392)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401632412) (lf 15570722864) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429734148749317144620) (lf 3522881)) (node (node (lf 1843353) (lf 8412526031313100505116) (lf 1843353) (lf 1843353)) (node (lf 7449862223) (lf 1900586) (lf 7449862223) (lf 7449862223)) (lf 8121131061) (lf 878304192119652376)) (node (node (lf 130304812884133) (lf 9297942734051098345516) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376087579) (lf 693635708220506126) (lf 6376087579) (lf 6376087579)) (lf 141304224653501) (lf 1116999921246863400))) (node (node (node (lf 2617368583) (lf 1080981571400237142) (lf 2617368583) (lf 2617368583)) (node (lf 16711622837) (lf 417806) (lf 16711622837) (lf 16711622837)) (lf 1062977070778040484) (lf 3227925)) (node (node (lf 1286173) (lf 8486340027006813945880) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 17180917772) (lf 12819325087) (lf 12819325087)) (lf 8855504637150434525356) (lf 3318163)) (node (node (lf 125906229469349) (lf 9298113862040845713436) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698586323) (lf 130854501072956) (lf 14698586323) (lf 14698586323)) (lf 9298276040562678857908) (lf 783712106397941788)) (node (node (lf 15973343398) (lf 8264952088618760306734) (lf 15973343398) (lf 15973343398)) (node (lf 12839366271999406669852) (lf 130849266073614) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985919) (lf 1135014320024813612))) (node (node (node (lf 9961593105864873598986) (lf 1080989267981631588) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548349) (lf 1622135) (lf 1548349) (lf 1548349)) (lf 9076870068535266394278) (lf 3522857)) (node (node (lf 103914386186389) (lf 9150620972045170425880) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 9932505108) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9372026984762366017742) (lf 3285391)) (node (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 15839592556) (lf 1761367) (lf 1761367)) (lf 2056315) (lf 1080949681804935196)) (node (node (lf 483379) (lf 8264979113515059462196) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 990900779605524500) (lf 1826911) (lf 1826911)) (lf 70927023743073) (lf 1135014320159031342))) (node (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 95509714830349899919622172) (lf 16577839214) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1117024664621449384) (lf 3359031)) (node (node (lf 12819095707) (lf 8855193845887406506012) (lf 12819095707) (lf 12819095707)) (node (lf 1794253) (lf 129752707727386) (lf 1794253) (lf 1794253)) (lf 17248952553) (lf 3391869)) (node (node (lf 26941055131685) (lf 9298194927933650157598) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120885273) (lf 1153006175592333324) (lf 8120885273) (lf 8120885273)) (lf 2072701) (lf 1026927928028200990)) (node (node (lf 9002839869819446395028) (lf 9150611983537613340730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 990882084149346340) (lf 1843297) (lf 1843297)) (lf 141304359002353) (lf 1026927929907249210))))) (node (node (node (node (node (lf 155655) (lf 1135014320964337722) (lf 155655) (lf 155655)) (node (lf 1564857) (lf 9371900858127027437632) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 891816091318714404) (lf 15101321437) (lf 15101321437)) (lf 141304358904001)) (node (node (lf 7822230220957885309074) (lf 8264843990133075312664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115557138605) (lf 15570722828) (lf 106115557138605) (lf 106115557138605)) (lf 16040960235) (lf 3522871)) (node (node (lf 1302681) (lf 6862972507520915324956) (lf 1302681) (lf 1302681)) (node (lf 1925327) (lf 13288898596) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 3383707)) (node (node (lf 59926403964965) (lf 9150395800859894513704) (lf 59926403964965) (lf 59926403964965)) (node (lf 696345) (lf 3221569548) (lf 696345) (lf 696345)) (lf 68726792364093) (lf 774711504212951080))) (node (node (node (lf 7158066364012550996100) (lf 1008922874092453972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639449) (lf 9150593984532266614870) (lf 3825639449) (lf 3825639449)) (lf 7315693667) (lf 3383707)) (node (node (lf 1269787) (lf 6862972505321892069400) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 10334978060) (lf 4362592287) (lf 4362592287)) (lf 139104127639781) (lf 3293509)) (node (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 1958095) (lf 14764703792) (lf 1958095) (lf 1958095)) (lf 7852433461) (lf 1008889888743620632)) (node (node (lf 129754989961380) (lf 8264979109117012951084) (lf 129754989961380) (lf 129754989961380)) (node (lf 16846151899) (lf 84665616777230) (lf 16846151899) (lf 16846151899)) (lf 139104127525053) (lf 837764098019508268))) (node (node (node (lf 122891) (lf 1026943873429831776) (lf 122891) (lf 122891)) (node (lf 16711622809) (lf 11006271524) (lf 16711622809) (lf 16711622809)) (lf 13208400242012121219110) (lf 3293467)) (node (node (lf 51129237069837) (lf 8855392002071987912728) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 393230) (lf 1581121) (lf 1581121)) (lf 69826572574823) (lf 3408231)) (node (node (lf 8412526037914533249156) (lf 9150593952646429409308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241820693) (lf 15839314028) (lf 6241820693) (lf 6241820693)) (lf 2040055) (lf 878304192388087836)) (node (node (lf 62125695688745) (lf 9150422825756193669166) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103322218709) (lf 693635709696950292) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106302) (lf 878304193596047406))) (node (node (node (lf 14161191059) (lf 1135033563021803622) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 14899142750) (lf 33539064504349) (lf 33539064504349)) (lf 136905372803303) (lf 3178801)) (node (node (lf 14832607389) (lf 8264852999531353325596) (lf 14832607389) (lf 14832607389)) (node (lf 178127595274244) (lf 15570468884) (lf 178127595274244) (lf 178127595274244)) (lf 62129856946225) (lf 3539315)) (node (node (lf 128104447402149) (lf 7822257243650597011486) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553853078) (lf 693635708220506124) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8255266875) (lf 1135014318951071772)) (node (node (lf 1466515) (lf 8486511179185817124916) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 990876586591207450) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849) (lf 1026927929504596020)))) (node (node (node (node (lf 1138821) (lf 1008911878976176192) (lf 1138821) (lf 1138821)) (node (lf 1564851) (lf 9372026958916594040896) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 130849266073642) (lf 17248821471) (lf 17248821471)) (lf 141304224751809)) (node (node (lf 5838675991) (lf 6198817661073102192664) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472877) (lf 130853897093134) (lf 139101174472877) (lf 139101174472877)) (lf 16846282987) (lf 3522875)) (node (node (lf 1843359) (lf 8486285986010308657180) (lf 1843359) (lf 1843359)) (node (lf 1925339) (lf 129753378816036) (lf 1925339) (lf 1925339)) (lf 2056403) (lf 878287699444989976)) (node (node (lf 26941055082509) (lf 8486511172588747358248) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967193) (lf 120952453464076) (lf 8120967193) (lf 8120967193)) (lf 114852565098911132447113276) (lf 878300894658461736))) (node (node (node (lf 106501) (lf 1080980471888609364) (lf 106501) (lf 106501)) (node (lf 8120705081) (lf 9150621013826612281444) (lf 8120705081) (lf 8120705081)) (lf 130307766132963) (lf 3260685)) (node (node (lf 85232590957988797898440714) (lf 8412526029114077249560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228243487) (lf 12616957964) (lf 4228243487) (lf 4228243487)) (lf 139104396091597) (lf 3260747)) (node (node (lf 29140078370853) (lf 9371783744745506291740) (lf 29140078370853) (lf 29140078370853)) (node (lf 1974479) (lf 15972810800) (lf 1974479) (lf 1974479)) (lf 16712114357) (lf 1116976279800709144)) (node (node (lf 26941189316623) (lf 9298023798844391161900) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675162) (lf 1153006175592333326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212) (lf 954870334929666092))) (node (node (node (lf 1206980094170578948) (lf 1117015865977405536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94905178124558541550665754) (lf 974890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 128108608643271) (lf 3440927)) (node (node (lf 51131384569877) (lf 9150548914451132366872) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568176) (lf 14898937870) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 110621361578709332299202606) (lf 3178861)) (node (node (lf 6912548903) (lf 9150620974244193681436) (lf 6912548903) (lf 6912548903)) (node (lf 134705007206549) (lf 15571058780) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710259515448) (lf 954870333855924252)) (node (node (lf 62126769446957) (lf 8855392014166615818286) (lf 62126769446957) (lf 62126769446957)) (node (lf 139103053717661) (lf 1044919785877618708) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401) (lf 1008901983371526190))) (node (node (node (lf 46731190542357) (lf 1135039060579942512) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221977645) (lf 2023656) (lf 35738221977645) (lf 35738221977645)) (lf 132506789388457) (lf 3326257)) (node (node (lf 34636696870927) (lf 6420223628153316507676) (lf 34636696870927) (lf 34636696870927)) (node (lf 745551) (lf 10335109146) (lf 745551) (lf 745551)) (lf 132507192107241) (lf 3424633)) (node (node (lf 127555698237606) (lf 8265096195010743402526) (lf 127555698237606) (lf 127555698237606)) (node (lf 8120885333) (lf 127553281097740) (lf 8120885333) (lf 8120885333)) (lf 16980598971) (lf 878297595452440606)) (node (node (lf 93091568007182266614972436) (lf 9298276004821570879540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202833862815) (lf 127553683980314) (lf 140202833862815) (lf 140202833862815)) (lf 70926621089889) (lf 1135014320561684532)))) (node (node (node (node (lf 1335431) (lf 1080969473014235200) (lf 1335431) (lf 1335431)) (node (lf 1564823) (lf 8265105231896812109908) (lf 1564823) (lf 1564823)) (node (lf 2105569) (lf 999920069864292400) (lf 2105569) (lf 2105569)) (lf 9482770506747171700960)) (node (node (lf 14429659287) (lf 8412426949922274918424) (lf 14429659287) (lf 14429659287)) (node (lf 139100905906333) (lf 15570722858) (lf 139100905906333) (lf 139100905906333)) (lf 68727060930661) (lf 3375425)) (node (node (lf 1843357) (lf 7084360458003596869660) (lf 1843357) (lf 1843357)) (node (lf 1810637) (lf 1622058) (lf 1810637) (lf 1810637)) (lf 2007157) (lf 878296495538143256)) (node (node (lf 59926672416781) (lf 7084333445201925619756) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241869907) (lf 108864268107788) (lf 6241869907) (lf 6241869907)) (lf 139105067180221) (lf 1026927928699289640))) (node (node (node (lf 11007066245) (lf 1144030866671910996) (lf 11007066245) (lf 11007066245)) (node (lf 12953526453) (lf 9372081028500401651824) (lf 12953526453) (lf 12953526453)) (lf 130307766132901) (lf 3211535)) (node (node (lf 8043618172539944263818) (lf 7896044216647034552344) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 1900556) (lf 12953575583) (lf 12953575583)) (lf 139104127590573) (lf 3277149)) (node (node (lf 88255274378863047984037892) (lf 9298023790048298139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429406412) (lf 122058407919676) (lf 131956429406412) (lf 131956429406412)) (lf 16443547861) (lf 711654512359882780)) (node (node (lf 61026049810447) (lf 9150666019036560490540) (lf 61026049810447) (lf 61026049810447)) (node (lf 68725987057693) (lf 140746078633998) (lf 68725987057693) (lf 68725987057693)) (lf 115457138711704186634747966) (lf 1080958477897957420))) (node (node (node (lf 9961448981879698046982) (lf 1144037459983581280) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9224227824150620029082) (lf 2023472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 127008828350631) (lf 3375401)) (node (node (lf 10537361557) (lf 8486529178191163850776) (lf 10537361557) (lf 10537361557)) (node (lf 12953575613) (lf 17180917774) (lf 12953575613) (lf 12953575613)) (lf 140203907735759) (lf 3309933)) (node (node (lf 15503515811) (lf 8264898036627138740254) (lf 15503515811) (lf 15503515811)) (node (lf 134154714497172) (lf 15571075166) (lf 134154714497172) (lf 134154714497172)) (lf 9445854497302812360888) (lf 1026927927893983260)) (node (node (lf 11216124835161333678124) (lf 9298194936729743179822) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9298167940976811278492) (lf 990873288056373268) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808625) (lf 1080971124630487086))) (node (node (node (lf 83418980840616371454885892) (lf 1144050657881211000) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810925) (lf 15972810803) (lf 68723570810925) (lf 68723570810925)) (lf 1080992019110461608) (lf 3473717)) (node (node (lf 10551960982613777399830) (lf 8264898035527627112476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1486246157188972554) (lf 120956614574106) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 141303419347177) (lf 3187075)) (node (node (lf 90068884532267570048622602) (lf 9298167906335885885470) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510272537) (lf 990876586591076364) (lf 6510272537) (lf 6510272537)) (lf 16846250171) (lf 963877533244899358)) (node (node (lf 134702859460757) (lf 8412724206189379584058) (lf 134702859460757) (lf 134702859460757)) (node (lf 8265145767599913156766) (lf 8781650062872800903194) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 116061638510497148659695680) (lf 954870335869190202)))) (node (node (node (node (lf 1597579) (lf 1135012668542779456) (lf 1597579) (lf 1597579)) (node (lf 9076653869361316282518) (lf 9298167936022699835476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 1062971571138560094) (lf 15504023779) (lf 15504023779)) (lf 9482761497348356702400)) (node (node (lf 1261038683667218452) (lf 6862945483724127797272) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298010295745849426076) (lf 129754385449008) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788193594314407980) (lf 3547567)) (node (node (lf 15101075609) (lf 8486313007608072929308) (lf 15101075609) (lf 15101075609)) (node (lf 6375989263) (lf 15838576682) (lf 6375989263) (lf 6375989263)) (lf 8389566565) (lf 878307490654584856)) (node (node (lf 12617883812) (lf 6862999537914772619308) (lf 12617883812) (lf 12617883812)) (node (lf 14967087323) (lf 846758097832804366) (lf 14967087323) (lf 14967087323)) (lf 141304224522429) (lf 1135014319756378152))) (node (node (node (lf 13355901063) (lf 1117010364661170262) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 1466382) (lf 12953526441) (lf 12953526441)) (lf 1099005867797004452) (lf 3490073)) (node (node (lf 15944730714125) (lf 9150422813661565763608) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 9932275726) (lf 17114325179) (lf 17114325179)) (lf 9298240007368015970476) (lf 3342687)) (node (node (lf 125906229502117) (lf 8412679153700431380508) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698602707) (lf 140750105870396) (lf 14698602707) (lf 14698602707)) (lf 991351) (lf 878297595318222876)) (node (node (lf 15973466287) (lf 8486313017503677579310) (lf 15973466287) (lf 15973466287)) (node (lf 12839492374438441861148) (lf 127555965779982) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647) (lf 1144021519279570988))) (node (node (node (lf 1543675923) (lf 1117018065000661092) (lf 1543675923) (lf 1543675923)) (node (lf 35738222026805) (lf 14764703795) (lf 35738222026805) (lf 35738222026805)) (lf 9076843046387410583718) (lf 3162411)) (node (node (lf 121506572230805) (lf 9298194924635115274264) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 103364025614356) (lf 1630403) (lf 1630403)) (lf 8855513644349823500462) (lf 3309935)) (node (node (lf 26940786663461) (lf 8264952079822667284510) (lf 26940786663461) (lf 26940786663461)) (node (lf 122609976631495) (lf 15973810286) (lf 122609976631495) (lf 122609976631495)) (lf 8389615723) (lf 1080971123422527516)) (node (node (lf 417827) (lf 9150422829054728552500) (lf 417827) (lf 417827)) (node (lf 69825498701911) (lf 9445723839029763080212) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743041) (lf 878304193998700596))) (node (node (node (lf 117110136348821) (lf 6198808653873847435288) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115557187765) (lf 17181335680) (lf 106115557187765) (lf 106115557187765)) (lf 1925227) (lf 3408183)) (node (node (lf 14966579355) (lf 9150341751067296202780) (lf 14966579355) (lf 14966579355)) (node (lf 1925325) (lf 130852219371546) (lf 1925325) (lf 1925325)) (lf 1007733) (lf 3416479)) (node (node (lf 33538393350187) (lf 6641611585233067819048) (lf 33538393350187) (lf 33538393350187)) (node (lf 794709) (lf 90162772344844) (lf 794709) (lf 794709)) (lf 70926889558109) (lf 1080971123556745246)) (node (node (lf 516135) (lf 9150620990736868098106) (lf 516135) (lf 516135)) (node (lf 6510338141) (lf 1062939679261016100) (lf 6510338141) (lf 6510338141)) (lf 141304359002337) (lf 1080966174479351866))))))
set_option maxRecDepth 524288 in
private def p17883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda62a6836886c715341b143678a9a0d9a643c60b190d324e02280bf00c2324c02a4cb3843e028c0f98082995f0cac18a43a3874632ba36fc6bd0dbd32c62da84cc82d305a410f4caf87421452343c2030d3e1a1a656c47d08f6107c2304cab862e0cda315c6f90c55025609d8094985b078c6164ca99022208c2ec881c993f15cc2e4425783c60af412b427d859a09f2364c6f10d9119be34a866e99330cec28a46518d821942648c4f5066d1ba6279833686cb153404d83648c7b1ba431e4c5f82a606ea12ac1e304a91cce1cf8732985f1534648459b881e166a60bc4f50b7e138260ac56f04a92fb6171851485e710041df42f185e60bc45f646918daa09f436e86908c671a543194c138a9a0d925f6c24b02ed2fa61cf83f897cb013403285b097c70bc44394bd98a9a15241fa46458dba19122cdc5bf07f1164e2c9859b0a292ee609681a2971b065c439c85700a121b62c3819b01a2127c617805290d3079c0f2802690af30bc24f484d88a20bb2336c6bd0cd9207e0a784468daf1af436b481b860e0c3c1fb480f89ae134418a409981320d8a33ec549057e19f22e4c5490b91094e02681e304a51fb640f881b10e617ac4344653824e194a3b5c4fd066d1da664c880f18be2132399c40907ad1ace35982f684a70af4129450b86220c04090811507ae142c39987690ed603240638b8c8ed72e3c0628c128ed301345f447338a16319c086811b022a04843a9870d0e8a1ccc59887690c0a0e3c3b047698e6e1d4c188804d06120fe43b483e3182a2fb41258c0a8e671d942e68ca5193e0904640450b86020484188811507ae046c007801b05b60b64598850b0ea61d94436870d0ec21564296852f010a1d343a083b300e22f5a2acc5470ab1142e28582db16620c040908311022a0f5c086811b0e661014026800f00362e3c5f58c09017e2f5c04181f5050e30040c287a701521daa399c04d001e006c3bc87f901522f945b98beb019a2f1c04181f5050e2f8c0c287b08a170b6c59882d705b20c040908311022a0f5c086811b009a003c184801b03c619ec12d827f07f2215c285850301062ee460b88530eca1ccc3f6840100da2f6260bcb31193e0edc2ac884c977301345dc8b8f17d6305c5eb80f1017e1cda653c24b018a1d12652c86d0ec1156e2a3855a97d32fa45b980d117d5328e0dc815909b91b4637c86d0987f151c61f4ca1848e30fa64fc7530ba61da264ec473192d024e00f801d001e005418480970125093e0ee80a9049d326e0ee824e8e0b1c1c3824c99901e206a64bc547048a155a056c39d01e202b264acc8f00a1324e05686410c51324619d8364991f18cc34a86a88d3b1a7434f87028ceb1bc433a4c8d80e207b2344c7070d110b0616081b888d311a4645c15508bd32265ed81ec88e3151c23885569193077415680a90a7e08d404688c8990f151c122852908e6155a642c50f0b59320e16184de98db14c4636423f847e320615c82dc98ff14d40fe48c981ee080c464864e98fb033c5bb486d8ea617943b2467b857e31f2312c6250cf507b60ed81ec903f207c2f385e3102d207e43685f1103d1bce37981648cb71b8432d4c7d809a31ee0f1857504b531e60d2801d001e12b40a3819e98ef01cc1da80a9179921e634d86ef8de21bba42bc87910ae173c42948798bca176443c4c758a6216b2639c4d90379319e02681e318cd1bce32d86e10de531c60f0823703f531be25881a498db12ac2d54bdb8ce61bb2407cbdb10a6179c4074bdb8bca17cc40f4bc99792031c5ed4c6b8a6a16b2634c6250d39319e15982528d971b843654c658a8e14ac63082090aad318e2a3852f047a155a630c41f08bd19ce37f86728cfb15d42e446278c4e19f410146598de21962362c7070d8930362b4851498071a5c167463f8a8a132422546238c4618fa5fdc1e30a9215d428a4b938a86106422441f983c207e20fec1e103f92e1e0c38c0d03322e1a0c3c185030e2e4a126c56303ba09325c0cc03170206345fd4c5f8bda21ca62ec18d0906127a0dfc5690b8d06f60de8215037d316e04b80a482b704a40ad4c5986760d5a2d8c3a5016916be2d885030b5d28d62a6809706760d8a519c1e304a5110e281850f06a910f621e85050885282e5058a330baa28d262bc53708753156121816e8da71b4c351c6e90d45314e120855a91931bc434042ed85be0bb21adc547048a156a0b6c16d042e172a1a9c3530a0e0d6a0b8c5030a1e0d420b6c54906c6143c2e2409582da08240b84093812a024c1fb8311004d231646288c9119e0dac4694c5180fa0d5a627c2470ab5231646188cd06de2312461c3750702230a626c52b0aa9312e016818f00a231260ea862b0df219a20bac04b02e9197e37b865e8d6f18bc331c6dd0d6d18863108662988f0c64012801d064e121c18a46558d7a1952622c4f1090e12f2330c6f90cc1310e0d9805a986330c43304653805a194c028c04500a1310624281ad02e930fe294855880b7011c02d4c3d848a05aa61dc4e7093930e6241849c986f080c33887070cf930d632f86f70c5130ce31486358dee18d2320c6f70c81190e3218c318df218da617c6d70d7a18c2329c1370c5a1ba43294521876614842c54c2d857e15d412b4c2b8a92136c614c15908c1309e11181db026a09bc0f54c25812e0d8a223c419088d) (ReplayFast.packedGroup 6 0xfe26b1cd1303a934de2428d368487090c0b540fb81f6016a31cc50f0a060d5a2d8c06519660eac2d88cdf06a2021207dc6390dbe1332034c06901f602d26b0c0e305b60a82029c3bf0d6e014a6afc1ab00b5357621c84330a29348617e8d209ab708a40f74d598b0e120442b4d5783ba0ab4343423b847601f40524d55829e2e4a094c03503ea051c01081e5025230526a9c28f0b5d354619b83eb144d353e18c85a70826039c26083d7087210cc1d14d4d830201420c5c0490906062c12582f70d56191431080af001605e26a5c19700a1330e1df86bb99861aea6a4c4fb066d351e1de80549a8b0ef40294d0f815a18a265cc0c5015932be32d81ee944f0cac65c49af812e304a4d1c00d195d26861f782c50b95267e6098d0f06c51a0629f8235011a1a0237cc3630d8118de31b89af1346097c4d546378c6e269413489a08c6f098c138899e8c57039c2cf83d4815b190431a831f0df1000e67080ad0c6e000c31548cf9a8a289c466838b119d289e1c8838d144d35161b9837906f6234a67fc51d19fd341634486fa9433152c2a484dc942f031402948c5807e0bb2434c0350105018e031808280870c2c1888213008621a2321c8ed11c609a447240ad99c2190c05646c1918a1b0450b837706e2287250bca190706289a360c3890d820df450b4c91864e324265fc347019a34f41dec6b707790f6e1a283ba87ab0f5417e83da8cc3060c0d581d70cd2199c3308635197e34121f4c5b507d1215e42b80549a870ea407f83f69a830d1c65b4d3f830205ca0bcc48302f134f601580cd009d34ee0638cf08987050c0a2846d18c512ee25d82ff098534e61d480b68ad715ac2b683149a6f06b40bb4d358a06141c1f58363042e1722699c4d30b9534c615382d29a5f203c2e34d2d8162095a695c487097d34a62b485c89a4f13e4692c319066d0bce1ca82f2865b0e7c19683149a4706640284cf787a60f6c1c9857d10371a14367849e860f0c1c40d83f5058a171a32dc65b0ced213667b884c9a430c3c25e4d1f81b60e941e94d1d85ee346e33183ba9a33035c07f884c99e732dc1ca8cf29a2f194407b4137824e04da68ac02b00a1344e31a86669a2306ac31a865f188600246824d0f86520bb2686c48709c107e629c81f89187230c3554d0b8dae1aaa684c03308560b9a0fcc13f03f1341e0d9805c9a0b120c0c181749a0706ac680c48302e9310e1908c4299ff08a42a746598cb2059267ec3d707a614cc2b5851499f715d467cc2bf0b8d33de15e80b899eb1ad42c4435586760d52679c66305ed0d9e04d83669877120461d4cf1805e013a677c31d0d0933b611d81fa99d70b944094ce981be019405c4ce7873e0f42657c017028d195e313865702c930ce16f8cae80b30164619804e8d3f0af434f4ce588020eea657c487195d305e6478c1699c7063c02840878a5e021a372c0f10dc9338618f80f100b9337e041853b0109337620a83d699b7006c0424cd9874614542458314811704ac2278422810f08f42ac4011811600440434cd78756145266ac2bb0d3d334e1a580748c5718ac02a46e78c6218a431086350dcd3346004805a999f00b40938055186a16da666c33f07e20d8a665c57d09711b2e31480548d071b2c3414cc986760d8a663c48709de12f2662c39b015d32de1ca8cb68d531aa4661c633009d330629985ac997f002402b4cbd824e05d265dc511088132e622882e8996f0ffc1de4cb58b0213ac24f46b383561acc31b805a8d67011c24186ac8ccb05d433286b288ef114423b470982561c22659c0d7109932861ca86b2992704a40134c51819a00ac02a4c418752166a60bc34b05cd305601a8cb291871b7c265484d80ca02d240fc1970e0d028e05080a3043d1c26218844d08451c1e01780508dff120c0d581768dfb15d415f82548df303c4056800700b11bde24081b309991bc624186848dcf016c00481748dcb00ac64946e1865a305a2cdc32d0b3502b602480ac8dbb150c40f418782fa061a361c53b18a105b62a4816c8d830e3c4614173809605ca0bcc04b02f1111e2a184468893150c224444b8a86112a0bbc04b02ed16de0258c408a9f14fc2a745418a8216da057c049015d0176023805c83e3076c0f841eb83b607aa0f7c1db03dd015e023805680b3011c02c404f808a013a029c04500a5015602280548d3f078c60a469586562132347c69f0d1d197634f865c8d031bc434046658d2a199231dc6950c751ab637c86ac8c971b0432546bd8dc21b0a35ac6ff0df91936383864c8d271af434946b18dba1c22342c6f70d09140637385008d5f1b9428043398d6a0ce217bc6af05ed1ab635682f68d571ac417b46858d560bda101c68504051a0e34182028d031a04101467f8cfe080a645c547194111a62a58c8a8683152c2344099868202620dfc549037d11c6122847098cb118c6324c618a96318211fc607047d16c602685b0989f151c6274c4d8a8e3132629c54718a502de02680b68167013405940b9809a02e205dc04d01750ba616f82e88b8b15242e2425b83c6096a12cc1e304b1171e2a485c6816b013405a45578a8e155a2aac5470aa9172e2a485ca83f707840fd445f8a96117a614c54b185111862a5846088b7152c22d4c278a4a309a22ec54b08b90bae16f82ea88470b8c2114c258a9a30921b0c54d06c1)) (q (ReplayFast.packedGroup 6 0x28e251bc5f10bb628da506c5d70b9e283251bc5e7146d0aee10382d7057631fa6b1c02f1bb60152354c02f0d520b9a69ecd6300b52a0e69e80cd150533460cb81ab19a137962788d24809f00bc022839b009d378e1348bda809f1a14314804e8843102c648415782ae108422f412782fa049a1aac52d06a937860f680d30c9619e26cec61308da155a315c06d0c55196e120852b0c2a156232ac5e70ca9156e0f5865b02c5117623385550ab61414104845c973311b46264b75910e22e413388ac96d700d40fa8148953b2e645b580c316e9108e2448422953706341f4404f818e013a54cc52d0ab1079e284851303c2079c1a88088952f06041f443a5953a060454b432d81b60e9218dc48706360cb2540c18315012a3e5448181153124de49b81ad03662a2a49bca8f03562a6a492c93704d2249266cc1b715290e961d28d9c8b8310d466c45938b26187c30d85530b82087a6efc57d10e51ade29c851487871adc1e14ddd8916096a6edcddb0c59038618d80e09a8303346288a83950618ba128c25102e91ed63d281330f692a0e3318d4095032a0c540821e9bb71a8c1734dd9868a2db2642c0bf17e12f262838c848b4b2f2406280d1179903862d380e08b3316642d24da39b462bcc05f8ade99d314dc1a88511087d03f607280fc8b0b0e6c1e040ad818e02b2179c58505e50fa62428ce881e30c841ce80f107d1375e04385590a56051a6eac2b909c135662a5854708f533a60178d5883cb07840f2814297cb1dac2ac847c8d3f30fc2ac852d07b1037e5f28ce90d3e037a6b9c3251ae5374e3068086982b035c60a4dd1872a0c7c68e4dcf88a2289c46284dd19060d8c28785c898ff0a7463f82989b9b0c7c34244e58b02139217bc2f714df198c1e04a6b94de29ac10f4dcb88260c5c1eb4dc9819603445ef4dc785ea0eea60ac065182937162c180cb10ad370e017887289cb13943534cb38196015207ec3a500d2039401a804d074a32cc03280fc9b83151c2a4861c9b5316cc30d4d59864234060db86e78dce0142668c0510c6218a4310863519a23402365c0d11ab105ce12580c502e61b2a0d4c1a901da015a070c3a501c20f5a673caeb06962d4a3b5c31708221daa06fc0df1b51101e18b840719cd199633283628253038c0944c35986a05e25f4c40917d1367e06d8d9e9b7f0b6c06c81229b7b03941ea4dbb819a160442b4db9851e048a6dbc6d90c66114a6dac57d18b931266248d4a9b67039c1ea4bff831e06045ff48c3863a0122378c06706a11b6e24088c28ccb0cec0424127835a121409386648d5b1ab436d46bd80961bc2216c6bd085936c630081be9b5f120466a4dad8afa0f526d5c33b184a020a2e5c2b90b9509662bb8258997b04ac211449f8906060c24f4c3982ba051a0b4c2cd02d11a9e240849e892b12541dd4137826e1a9a40dc291028d19561388bda83170e6c064818a826f064436b8483026e060c61c41378c42195409b81c719791a4624084e7103505a60ca84eb0b061a4424f416782ce05a26d4c3a507b1367e1d280b6809301246cf449d8856064424e4da799fa0c52674c3a519d10efe1cd80c7077d369619d83509b4703140658ad89b430e6c1ca8af899b30c6c66c4d9f873a1a126cec1e703c602e2665c47f199528f627c84b883bf077c51e4d9b8a6e0d5a06ec06501ba00d40fa808899af0eb466b40fd81fa324c60a4d99802600940a14d978a06143421f4d5b8636169c073873299630c7465845b181ae16c26acc19b1ab135461918d508d3b179c34e46e5873a1b92667c181199d1bde27386f690db01144364bdb84522f6a413c0bd104d1afe20786be9883178c6bd4a178336285a021c21100851bfe0c186fe8c7f054431f462b8a3a356a20ac4150c55294e07f8c4090670a244194097812e30ba384c48d0e1102662a6809888e314ac23841df9496077c5294d95874a036c1eb41df805e077c61a8d4c814700d40514c839906137269fc39f08120f4a60bc02f182e34f2051c1f51926028c43441df83ba077c0d58d3e97cb037c5f242518c423612059c0d904a203f40594d9381fe0ea406c80b4989706cc6254d91848e15621e2c3c50629363e18a8bed85c22fb2374c3270dd1363629685549b170fbc2e44d19875234626b9c407066d33be19d836099ab0e546774285850a33525edcd7317b633fa649c2df0082324a59ac0cd01962cd26c4c5630b15328e29281ec86130c4c1848ca30379361e5ea81ab1741361631880509b071a243384d818b1235fe38086ef0a9d2da65e380c716d135f615d81b89af714642a74d79977207aa6bbc5ff066d35d629181ec8d3b08bc28c82630ac60b4c34e858886b711cc1ad4d738a3a07aa6b8c60f048230fa371cc690dc5196632c869a9adf14a42aa4d238cea07b232fc563193505de15d84e082e7197c320817702e60bd400580ae81f70c8407d4c8f805e348c6478d089adb14ec62c4c71847214e409e81fc90a71f2408a873c906714ec03f8c70904f20cc42983b9104d0c06188830108260f4a6b5c18d00a920ce6b583b5076e20ca6b5c74d07661d926b4c2df05c226ba689c5fb187d3206120860519011afe2e0810107f118ee31d86be80bb017468981d69acf075411581d699c7049c2db4453805a338a0adc16708a6056a2d2c5a50a2935961cf8325080e) (ReplayFast.packedGroup 6 0x10dc57d4125830200bc23f8487094e2bfc62281ad024a0942150c319017a02fc56c80e915ee0344579843303ea0674150829f097e0b5c6ee443395e202f405f8ad901d22bdc576818f063200bc6c286210db2109425c848715de10cc57f46d9868a2f7a351caf10d461b6457e459d8b3a07d40ce8d608db3105c2cf8d248d4702f405f8ad901d22bdc20b802f15f62b046a5862d0d4600bc5228a43068a3424173859f15ea2bb4212833705fe2bbc54d8aff0d2a114423b803f1906059a25dc19d097503a650284e301d22bb42098af1031e1b646de857d19ca2bf42158db709411b6650280e90db22be66728afc8db30d0c5768af1031e10ac5ef40e988261b642718c5d15fa03a45798af1032600bc0228af91b9615f457d84f315fe12044394af987260e7c57c8d051a632bfc2798afa9a0b0c743488583195f2c0427e8afa98bb3394502c4130db30c5c19b859f86462bd2074ca45148632bc57e80e903ea104c57886d909c613ac2738afb16022bfc20a859f05b6186c384834f17f60a6a36ccaf1148a290c6578afd062e2bbc24186d91b961ccc1c98af9005e28141e58ac08db329145218caf15fa2bbc2be8c5d0db218cc40f4c39824a30e2672c4f915f50cfe19f82ea99b3120c5774be3831a2bba188c4ef1a5502fe0668311017e2bda188c311017e01ac05e8da315820c5c0158be30e662be418f8cd915e11a16240868497c715f42cf8b0115e2065c2758be319b333445774311862202fc57d4311862e02fc03580bd1486368c5228afd0b4e13e46e5830b061e0c4425c4caf8b4e353c1878dca87470e8c6d3454d8a9a152c1744c9589f20c8c6924c8580e607b22e0c073076a37821d0c4a7096a0c52188c3a106220c142e04c45833a2daa3c3c2290f0d168e2cb85a317d930261ca858119c92a8629a81fa953f0854103816e952b0ab464d80f70ca21a32547c395063a3472280c487063213c4626441b8a3e157c20d850095130e541e54a87832e30ec36786d90c6a18cc62180011a952a162b1824e95030c94199831481d3019c01a80e903ea0d3404444cf863e06cc2da84ce94ff0c646224459808211641764a7389e21382535c00d05d50f2e0238dcc878b0f2c1e245578482155a530c2410c2a2a6252cc2b9193d2936291827103d528e62968d90942b0a5463541638a4a04cc6578162926f001402a417f82fe34da1edc2f507fe0f6a373c323066d144e1e483508a13142428983c706a106160c283e8836f06dc01681850dcd199e5068a391429139618b8d72874b199c1d28a9f09ca2a540c68a848ccf199c1d2c4f909ca0e94543466789ca199c2728211041e08141098a811511199e0cb8a8e89cb2954108820f040a084c27284fd14d513961078211040a084c5358a3f09f23024271893714f229fc5398a4d03c6078468886cf0cce13940eb8a61058e0b3452c80e7053615f462e8a3a951b053c2ad4937926e2a8466c8a8c98fb06cc1908d3c981313cc108820f040a084c5354c018c622f7c36b83431b5a12825ffc2af011a189a5fec3f1193d25d64fd80a912e92fd65938aad019a2b725efc02f192a0b9a5e7c2e105f60f5c1ac457b8af62fb25c4c2fb097e1102379cc4104661bca0bec17d1712063c0c08bfc971330040c28c0896ff14e42204953857217224a2c93b128a0ecc4a94b7381862dca0e1c1c30322060c5bf4b8397fe070a5bccbf5179e03345bc4b6d96da031c0618b7096db2e6c05f8bde82fb2e3c5c1817d1711130617d830d0981093e156824e96cf09b46c44a9d85f228da0d0c4930341288e13685a485f30be417e83f882e706240b945a58bca2cfa1e9c2fb06160f4a064c0c9144616940668c849447032454e492f8642120451140c9925e31f45b380c916d931f60608c7c925f032c2d24929925224ac2ec892e99eb0ee41db8828877f10142c083be989b155462685290971328e28d854e9913099c0368ca298af15c42e2483f885620fa34fc2410d3d282628e8cff19ea1bb21f6c9eb04be28221b3c3ed06cd2e1e281850d08811446288850506a12e0616f8323062911a623584688b4304cc5864595842a081c0b544a38b2a128c2d08d8e814702cc0514a37864a0cda507c53318b1276603080c100e920fe0cc8d628f6f14dc1ac851118ad16462b185891a0a326a10dc50d0a1e0da410d84608b1b163427f85908f330ab4126427784ee09ac4ec478b87220dec41f47878a3a322467f41c3970e2e020e0c78703821e2c0e18798838307340e087d48f0f1edc3c381c70f452786130827304de2782505ca0d141628dc5074a0d8b662832671c22d1a6111de27984768d3b0a8c34e46f786421bda219c17d19c504ae219812a9b3b09046ce484d80ca21326d2c52d1b4931061198c409443026c51040a381c6028a6a7c19d1a9d33f61878cfc9bcf15c418a4ddb87c22cda685c1811629170621785c0825704ac22a84229a0f12046858c3a9a03320c0dc4cc989ba320c64f4c91882e3242660c171198128961908d06944706346804a2187da3322503c207037128163148d4a9407280c5028a070bd62892502c5d10bbe2812501ca21140617545114bff832e2ffa40dc0870105051640d81449bb3136416185c698ff0d246ec4a39946e282c508ca37147128365088a0b146e2832508c5d70bbe17445084a398bd6))) (q (q (ReplayFast.packedGroup 6 0xb1c1a183d503b21de444a895f12ee01bc11385270ac60ee45eb8d750ce2189434487030b1e09344ad82519bb215c4219424d89c60aac1268661174107660ee80a903b222b446a807307722f320ecc06f179a2f1c5e98a91077227ac2fc82270a4e1c2c0f6866f0ce2076412881d6855f02dc09082b90c0e046c011801305f6020c1eb82af0b96171c281855d179e12f4394877b0eaa2154414806f015233d45e644bd87ba0bec1eb80130046020c05b84a1097a14f41c187128a7b0ed463b80a90e3601bc5e644bd8eea1c84110c0a90441128638783830e9d0abe17d83d70026008c04180b7098a134c26c82af094212f41c1870e897b0ed425e850f80e601bc38d44bd979a2e845ea8bd7015206ac3b744a1855e004c011808309421c4c3ba8bcf071e14b43c044a18026008c04184a10eb61c3c3a1873f0e9e150c0a88227179e099c29b86cd088e1d5a250c2fb07ae004c01180830152128425e87350e320edc5d58be703562faa25ec06d0fc62f3c1c7852d0fd512865e68bc7178a2e741db81ab0fb90abe0ee872910921dec3f2875510aa1f44046854302a20ab4113806d186e35d2150c5250266156a11fc10d02b20a3c146828104ba0ae430381c305420abc11f89df12da24ac5008227011a01b46ba867908bf188c04f44338c0e136454085ca850f150c143423f855e0ae430381590502070c090843308be145c281852d0a5637642e384c5094208fc4ee838313b508fe0908159051a0a0412e823f097a19c4362844702a2270c1c189c0897b089c0f68c8d00da249a11fc22703b6150c4f989c5191a054411f44a18a5a25a41c1896688bf181c12085588867090430382b90ab2140c29685c709a627e41c189f4855f181c0ac828102360a8445f8241024222e41bf85590a5a22d2150c11b02b20a040908391071622e2143c15117fd09460a68bfe847f2ffc3384221811a2a520acc2b90c0e08fc0e18c7905ba05642b985710a1e045408d810d0416048464082210b960ccc197825084cf02346ab425187ee0c5416f8c12844315a42b885730a06143c26b859f0b860c54011801301062f3c37c41598572181c0e1823f022a046c08686fd05ba08840908c81058e17246ec85c707ba34e4269859f02b209441508425095a31b439982af050e28ac4f6894f11ba25ec51883b704ce148c054806d1bc10a1e143843304da09a448f4433967e2cec2c085e517e225cc0548942850f25444be89d7050e237a133c26704d22542157c98f130a2654250845e82b30ae430381c3047e045463c811b021a1bf46ec85c70b3e172416e8221024232040ac82af18da10cc45f838d13f510ce2198391115110ce1c888b9110a17dc46042af898a10cc157895d12da25ac47288930dba04cc36386730c550abe0a78543098a12f44fe89df117e271c36e81db011a0aba25ec4bd13ba0e3c45444bd829e150c26281db097a02341c789f713861b74157c2af0d0512f60a78543098a22ec453871d0dba0abc40786cd07e21a1c04888b68867227c4c4838f1315056615c8607038608fc08a8c790236043437e8dd90b8e167c26984c50b9234e41ee82dd0442082c0908c810a9216cc1d282c7086605640d284b1095a14f45f6880f07e212f229ec5c90dfa171c2cf84b1095a131421983dd0a7a131425e8bfd0cd112f60a784bd055a07742a185a50c860234101865101ee02a449f8377128119a66198c2e8c87236c44488d111b217de2f28279167d169645782ad03ba150c04682030ca203dc054891906ee246a25ec14f0a861b743668d57011a024425e88aa8b3f12cc0d244bd8dba1b1c33981330a4a07ac1338b75071622320acc2ad03ba150c25e81590b3e23fc4c188a502a2023461b8c888b3f10942cf887f071e23da2cfc267015211e45f944bd91e222744c384bd12fd05660bd84e309422cfc59181d90cd6167c35888ff132222942fb80a9076e05622cfc45f11ee22844c084bd82a22322250c26704d2240463688f888bf05ec2718b3f164617940ec86690da2128459d84b1095a264a219c43312b2255c1c7888e886710cc22f84bd0b3e25e225ec4bd12e2167e25681a4897b12f44748c6d11da190c2d244bd84ce2cfc2f2838f112e31b444d445f92c6257c4b088e318da288c4b244338dba1b1c33984331122258c1c7895e8867149409981eb04ce239c475838f10f90a862e384d30b9234e41ee8dd904a20a844bd8899071e25ca150c2a1131e26541c788a285430a842198a2f11ae274c143894a88670ab40ee843313aa253c46e814d04ce02a4644808d152630da219c4331116099c05484f317e510ce219838f128510ce464814d071e2742150c9bf13da247c4588287829a2322128c8bd13fe0e3c4fc41c3846e0a1c16e415980da148c13c8de082af13740ac84e0804f055c22f82e3004d061e152814d0456195a0bac48709de1372002c197035633442418005000205d46188d5e824b04945c18b8b030e2e12092cb83038503a60928caf024a2be405e80bf15b203a457b8581024a138c578802f171a1204698412595e202f405f8ad901d22bdc3518b01024a2bf45f184eb0b0200bc66c8872824b1a8c5808af1017a02fc56c80e915ee034457982a10afa04945768afb068a10142cf84530c5e349c331840d1b420eea092caf115de067418c8125097a) (ReplayFast.packedGroup 6 0x110e130825f0f4907360e687ac886714ec1ab4423905220c4200c2e105be0e3c1ba8721135e20921f9c74b0fea09b441043f1924a097c138892c87ab039c1eb43c581b203fc69c43b5890e0c9c539435587a201fc1eb433d886e2ada199c0110de2020a197c15718c21372133c267006a10dc2128b4f156e305c57342af8c1e155a133c2af096a12ac37384371689096e12d8267136a175c4d942af8026003c25383c5086e0c8c5a242678bba17bc4dd425b936e26e42ec89b084a30c7c1ca86b28003139c0cb8c7d03660004624423f9b8e32d2118c5690a5217ec2d54225817e2dcc5c7420190f203520f8c7dd0bce1f620f7c33d06a1058e1138525026607bc0b186790402117a0acc08d054e189a07bc5eb03a20b42058c0b104b5035615282d081a70e7c1eb40718cbe034c325868c80df0ae4303806f0ae6171c52c83f10242046c2798c53119d01be639860702b20ae40e1825d05020a34147823f021a0abc038806f02360ccc19780f71b96142c07a80d50ee21e0c3b6871100da0edc6c340f79bce34ba07ac01b001e020a06ac071047e02a403782b90c0e070c0ac825d05020a34147810d055e02dc16c8121023607641da83b703e2035407b855d01ea023454c88ca81ef17242e384d109ae0fdc1aa882715010356303810d02b20a3414080b700de01c411f80a903b207c41db82ad0572046c147825d0386035447089ef011a089c03680f501ee13fc691864e81ab01bc038810d02b20a3414080b7047e02a40ec83b702420ae4303811b051e09740e1838f1166089406a850309e6171a112c0a916f107c620081eb97a602fc5be41d9979a02fc5bb40d5845214741c780d511360edc2f28d7f16cd0356114838f0a3a15241d280a90b820354542824f119615742e485c709ae13bc1f98c9907ed035628e82290d161a3433a86ef0c9607b467f80bf080a03520a0c0d3017e035207ac0a9152901c615c86070386056412e8281051a0a3c11f810d055e046c163807109a203d428185c90282094426c851709a2134c0ee822709e22a04429873703e21d620a0c4d10e822a0207ac2b90c0e070c0ac825d05020a34147823f021a0abc03884d909a613140378121023605044a9855d07aa03d44718883120a247c0ec82350462248464e88f083b3150c0a882670d9a111c48e838f1b3a248207ac60709b2134c08d8159051a097407a890f1116089c1c7894f1b3a32744a588fb029a0a8207ac159051a0a3c07a860709b2134c262810d047e046c12e8bb903ba0764440815103d608a4112888d193a21fa0f5c1eb0ce21b1422541d9844e07ac33886c5071e07640a88287088e23ac6ce88e883b3244c6ce8c9d03b10f563038493096613bc40785570e821d943b08ca51411050615c86070386056412e8281051a0a3c11f810d055e01c426b84d109a6048408d8549074a170c1fb83d5067614540a084ad0966108c00e880e8283068c3848cbd0282372c54087b70036020a1eac10d00e2134403782b90c0e070c0ac825d05020a34147823f055e046c1ea43f38e12068a1eaca810e1a0e0c3a640718572181c0e1815904ba0a04146828f047e0434157811b0b96171c2b8807104a31c3454041d9844e2434477890f036b04cc54640f58a4a148c28e894d1b3a2552038c2b90c0e171c2b885cb00de070c0ac825d05020a34147823f021a0abc08d8a810036003c04183830c721d32037c2b90c0e070c0ac825d051a0a3c11f810d05b2048408d806f0ea6221c47389491236076448580f500e206d449c41f1850e19c46bc41b595320e444a340f5844e0ab404681dd049a19c433986890c9a0a1c3cc894309a634cc22e83dd128e03e429f81b50cfd01be0ac82d90242043411f82b90c0e046c147828d050209740e1806f00d6004407a8779112a257c4bb81d9049a158c4ad867105561a2464d8a99072225d207ac2b90c0e046c0e18159051a01bc008834300d6048411f828f04ba0ab405481f111aa27ac428808d04a21924327868b01a603d407b824f063e0e542b38d1c84a3089c33a81ed191214745148b99145907c611f80a90572181c08d81c302b20a34037801100d6048412e8a850d1619d412888ad0a4635d40f882290866234a128c675047e158c15682b90c0e070c0ac806b04ba0b6409081dd011a2a541ee89531a66172c28184d9049a279c4de81510d0215644f4424d844e35d2037c121047e0564147825d0572181c0e1806f049a09441ea89e5143e089c0368523150a360c0f64251847e093405482b90c0e070c0ac825d05020a34147810d055e02dc090811b11aa158c542868d0c960fcc2598251017e2f4c069858117a1094606a825108850fce39386070572203c69785cb0ae20f7418a8a9507e60244466444389662dea219c52d1b3a3274468813311410f5611f824d01520ae430381c302b20974140828d051e043415780b7024202341ea8bc7066610cc2e585c707ba157454a443389b2134426b83150f9e2f140d58b9c87ab181c15c81c302b20974146828f047e04841268dcb011a02a403689eb0ac62a541ee844312a509462c08b7c849b01bc0ac828d051e0434090896f1b960d4a0ecc2b90c0e070c0ac825d05020a34147823f021a0abc128406f82f60ae430381c302b20974140828d051e08fc08682af016e048408d85b309c6)) (q (ReplayFast.packedGroup 6 0x190c4d0809f0a0636440c38c65035e137a0c3c71d09a60b3c17287d30f2e216c395883b030e1ff2167c7cd0f2620b439088250fee061e0e28543011e061a0b2c47102b2027c2818727192d056643182e5106d053622e85ed0de21f441ad845d0de21e540f8822b029a0714233846d1092211c5c986cd0cba0592046c07308ba17b40ac86f10fa21dec1ad8795011a07c61678847035f06bc0f8408d838a117437885fb05c60b8423388490a861cfc51c852d0e522fec04687fb030f07740c342cf884a1e54012801318c6051c2d087e482b301c419a815884070b84296810b0cbe0d420fbc82b070e1caa0f8c47108da14720acc07308ba17ac17182e10ebe12f43eb877f021614fc152882f107a1514172885d08e214ac3cd8d9117f608ac0a681c50e5a20040ee826302b2300a0d7c4ad0d8d042e17083c90cd103e63be82e50ee9024604884d309b213bc0a881f08123052c22e82e305be11842778151029e07c42ad84fe80e711742cf82c7066a12ca038c45d0bce0b1c0098023017a09d4039806b083212cc2cf85c10bb602440418cdf010a07dc40182a300e21e0416283ef1a66080a038c2e1015201c41d88350812302f422e84190b3e17042ed82c7096601ac13a85e705be042c3c08433054e01f404b87eb085a21040ed82231aea200c2a280910ce219cc2ba867d0c4e193434c8dd907ba03e416781af03e110ce0358275017a004c0118089106207dc1dc8803054602a40384419817a004c01184191472021c0444419817a004c011881a840713bc20c854308ba167c2e082c7096601ac13a85e705c60b841d8834f17f6200c0ee82a3085a01f4398822d00e202a43c085a51442136442081f1011e054422f8202885b01ac13a80bd0026008c3f58083044635d43388689150a1c4220cc54308ba17042cf82c70966179c170835102e214ec69a8dd90fd621040f881db044635d415281510ce2189c0488781013f0b146c54073817a11742f3830b05f60b7c0398419013e0f643a98830813f11742f38353013e10cc3f5409f88ba167c2e082c7096609d42f382e305c20b7c0ed82231aea19c404f8567012e21041ab85450a0614dc6ec885f03e20a9428b84ff068213bc38c81510c4d027e13a82231aea19e4311845d0bce167c2e082e106ae34d4420808f013d106603986fb010e02f4384835304ea11742f5875908ce11cc236858f0b0215fc1dc87e3105a1e4c41582231aea1064099842d0ced1d6616f882f0ea70ee45ee473f88ba1bc4414846d0e6f0b94423472788e211cc38ec85d05ca20ba37dc6fb00e62dba37dc073017a1c241a982df0df633d41dc80c7106e176c5e546fb817a1c242c7c2df17b901ce039808708ba179c2198447069220c2223c2e10a760d62219c0bd06160bec170843280e709d405e845d0bce0b1c18582fb05c60b8416f807307620f5c1ec8709096617043f581db0446148c0368567012e21041ab85450a0614dc6ec885f03e20a9428b84ff068213bc0a887190c4e1a1c33886fb0d9a1494215858f088e158c2628cf910051c66048871182161e0228bc2a5044604cc0e285250ce61a64167407384ea11742f5807306a61c442878d91189e145c295835b08ce0d2441587e30f2620b411181b480e7179c3f580730e270d4c418450f8a1e1f8c03687208e2320bc03987e88e1f17ec41188210ba62042385c0891472020a384c30b05f60b841ec852d06ad1bc6378886f0bea2152378c5eb0bda212a359c6b3195107de17182e1185a07dc5fd45db8616008c05c8643016917062e085e70bb621ea219c43307b11b7629982e106a11b466c9867c8d8f0b8c295846d0875142e01280130a160522253c6c7094e212a363c5f50be621aa359c6b310b2176c42746b38be6178443b46b1840a30fa351c46f087919fe42385f310bd19be1b6883a8cd70e1440e4145804a004c2368473028914fe17082df0a7d19a629683508cc30b8c29584408cbf117418582fb00260b84011876707b2179c3b18a39010e14b4315465186e220f22ecc5d910d5193e185852d179d192609083d6823f117400980230106022408f8a3909ad0ad615a8dd48c870fbc33e455785c60b7c2ab46398f3e21842d087ee8c57020c1ab44d589aa18ac42c85cf10a918ae2ec85e510f5135643a88770ba6213a110c77b0eaa1fec110872882630b8c16f84d5185104be3da812f02621f9a307c6fd0fbd17ee2fd887b0bc221522fdc5ed0baa21622fcc0870fdd167e2cf88750be621522fbc36f1071170e1bc880c8b8321dc2ea8874837f0b140df45a588ba167c2f385d5134221da2cfc5e70bda213a2b3c7310bce1c7a2adc2c318bd155e269845a8a7f0fac1b0453d8a9215a45f64525844629320f8c1f10f9513fe27f879e8a3b0b8c0128013098614ac21f450b88e2050a277c4ef10cd13fe3c885e70f3913be43285e7102912d625a887110d6176c40c44b3896621bc43585e71031135e26b884f10aa178c42544d789ae21bc2f7887489af17a42f2886a896b12d42ef85f110ed12f625e85df0bd621ea25ec8710baa21ba25ac8230bae2072259c4b31042178c40e44b38be217ac43a44a78be2213a22ec2df16950dce1c58373108105560aa846088971f8413487f484d733ac405426184d6098413187bc84d71eb413588208887110c3d682650fc1) (ReplayFast.packedGroup 6 0x9de41a8497105d027609f8276804f0d44412401f80da173418682fb05c2124c25c8435013a163200cc30d0026007c00c830300460b7c0ab802709b909de1718b7e849f0b8c17081e10d6d07ee37e81fb0895091e2a385490c31055617182df02a906d621181b507120e0c42741b58e5206d43984235846a1c941238720846b08d41238377105108d641c8383104908b611a822d1039093629185190fd5091e1b8836b0e5108de43a838b10a908ce11782d50d361bbc2a785190a362182113c2e105be0d92038c07100da2082046c06d011a21ea110c3e11089080e37a8c6903e107ee13882630fbd07c611582a304c603da0eec2a304c60b420ecc30f060d047e0cd811e836b0e04200417d8a4e32120b2c2331af5058e13982768177177c05d408b8862022a0adc24718b505461938de4828b0c5c69f40418082056a0a0c529055d04d61958458825f0ae46d8406d8afa01b2093c32b1b9d04960258126823f00ac6e24113805636ea084c2ff19f903f66ac8cac8177138c50840b9865a03f204fc4f31aa1024617182df08d101ce09787970f1e04d43c4406f8e6e20a2036c07108ba0c2c17d806d00de024440885e91032042403983d7010e02e2039c07100de01b422e8091102217a440c81af1026027c03980ba813f01c4036806f08ba024440885e9103204243f0809f017104260d78813147202ee172880a81731f8422e85e910321c7c05c8383101502e60d7881305c214b41ac8c9d00d6058c3c8409f80e201bc036845d012220442f48819035e204c28f808d1046027c40a830b05f60f4407380db147214b4616871f193a1fd4113879104d206d2048c06f00e201b4085808d104614fc406811d10160dc438f406f824201b4046830b05c20c0c16f806f042e083c15c82b7056607c416b885910121e141fc852f06d21fc442282691bb501be036824105ba02ec0098023012202e414681c30e160a34036864f035e0234037815881770c2c17d83d4817301b40d784c10172044c14480e30a1604943d9871701760e0c3d740bb85c214b41ac40b9811a01b40d784c10172021c14f40b98046051428581250f7e1b44084409180da02e422e80bb061a0bec25f8091024902ee3d985e90f7102e6036824105ba0a340e1811f0c9e0c2c17d83d70502117404680bb04ba043408d85590a06254c1ee80b90ff6158c11040b980460c2c05c85e909421fa4400882f18ee1dfa05dc8710bd22162048c0870a1501b622e806d0bca0234038815110462044048867d07d620341be811d0e3d024622e806d0bca01c40a88811021e01c40a8845d00da1794408811700460c2c05d80710ee61fd42b1874b07e6093c054868b0d1a19d4325814107620ee440580910e3e05943f08353045201ac6ba4091855a077404680711046117425980910d01054622e806d0bca0c2c011817d017a048426a84d7057201bc086811b0f661dec05a872904f604243fd81dd0ac60ab454282210d160f7434085cb1a66136442481510fa105f609081150ea90516159823704fe0b7204ec3b106b101b60468071103a21dc15c806d046e070c16e87bb05121d8c011830b04fe02e440182fb0242043442783d70f020edc0be80a903ea0762036c7eb00e22074036827903f501b6038881d0fd602740a28731049a01b40fdc1150ec50516038811b1039042615c8c7a813b01c440e808d10ee0ae418580230ce21a2404e87310212044c3c080b50ec62a1463d8802813b0274038881d0242213c18582fb0026008c08a83d701060e0c389408d80e211742d9814509aa02342e78121103907c6186830b04320acc2bd416585c21b0a046c165106a0514046887482cb05140a6c38510e9051622e814d02ca07c408581fb0406196c0a2420388ba05940f8810b0ba2053432d871c83f720d42e8882e83e307c42e885d3109507c643785dd10a905960d7816510c2053412082e5153220d20b2c1af08ba174c0b28847021620ac0f881f79ad219ba0f8c1af021607da0b2c45d0ba6053412082e502ca2a644144165829a021c08582410fc6009400982df06b6375c3c98133160d05362d9807108ba208438785d10216206440581af19d501c622e82c700e216cc2ea870f0b8212f408581af106a05161728860811b0b7c1c881450e6901c6046807110ea0e441bc87351ad2210a0a2c097011f0de4421408d80e221ec22e82e305c20b7c04684710a5631940d7879f17f6219c378886f045607440a788070a8614fc6c881dd0546210c39a808f0cad0236038845d10c20234378810b05ca20d2085c01305c2008c51c852d1532042c11e862a811b01c443d809f10ce218417182e1028a11cc3cf82e5106a14b45fd808d100d05160388c6310c2009400982e5106a14b464e81470c71027e2338556811b28e439a822d0bf2053c12f82a080e714b40a28c6280e3117417182df0bda01c4039808d013e1d542fd86f1185637640d788490a0615d44238c9d0ff61e540f882630456053c39f82a10fca051611e807f03f605140fe409f811a01c40398203013e05340ac853f1bb2140c6c881650e42061e1bd882482cb0b9439583711075053604f845d0bd61c7204fc45d0bd614ac6c881af097a20bc396853f0ca10236038807308ba17ac046814d0406059404f84bd035e056204fc45d0bd60c3418182df0a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea2054c209047203f2047c07f013a01e407b80a903f601b42e6808f02761bf43ef8563034204f207bc7e9061a0bec25f87a5093209cc59d40a980da173411785190a9e02a404a878e81531fa437a8c6903e2183a04ec07900fe01b42e6825d013a1fa412687e10fd608bc2a786f518d202a43c781d101ee07fc37940a98fd20b8c17080a90ac61f7c5fd8537070a1f8a054c25d00da173409e849309321e9409d81a2811f1fac3f4806d0b9a0b8c16f878f08f60744615808f0f85027612e806d0b9a109403c854905c6093c29c855d0aea16f42dc8131027205ec148809d027e124c21f847b02ba317c05487cb027a1f62054c06d0b9a052c40e88190fea20543a58519055616242c8870101521b243b9863f044e20320a5c06d0b9a04f44358865039213246028c0f0ca62e5209ec519045e3602098c06d0a92093c2dc85cd05c60b7c61581550262206443587d70f360714047413180da152412785b902aa0b7c1718c2b0aea04c43e587d90f8e1e341018c40826301b42a4824f0b72055409881c9038e1e42098c2df05c601b42a4824f0b7211840a581550b76086c2ba81310b862072098c06d0b9a023c401879d045619640f8408f8a3208bc100854e80ff01e42a482df10ea1fbc127807f00e212cc41085bb0b7a16e4098813d0436023a09ec25d10ea08bc29c886f05c6219c09c809d027e124c21f847b18be1f740e484c901aa1b8c27641318a720b8c0988139027e07e421f823908f504e629c830d05f60b8c25f8b89087604f423d41318a92093c03885b9104215d4403886f05c60b7c61584610fba08240e481f904c22c8a03fc07900fe0bec18180b18c120cda03fc45d0242135a03cc3a500f2181c08d806d00fe08cc058407f80f2181c036811b00fe02c639a839110e901fe03c811b074a09fc159838507221c8203cc33505aa08dc03c827104c601fc3f58307100501fe11b82d500f209c41318275016209cc098825d06e60e940ee845d05c2059403f813882cb15241278575065a04fc3d44139874a077422e806f07021ebc63987cd038a1e4c09c84fb034d02c62a482e305c21d0c3a3857517f6093c29d816480f308dc1d282d503ba04c403c824d0162076c116822f0a9e1bd463482d318e60a943e8422d85aa04c411b807901620e2c0edc3a503ba0934271884f0ec61fac1db822303b60b4c152835a83b7088c34d86990cea1ad40be85250b1616342af836a816308dc03c824d074a0b540ee854905c60b8416f82af06ee1fac0ed8223045a200c2ba8bfb0a6e217c05882d30d361a5c33a8525184e04cc3dd879d050631cc1a08d2d0fb221940888781050e1cc2058c2bf0aea0b5415380b10f0108b611182a30ac608b442f83590b1210ac29286730d320b4a1acc2230e0631a4169422d854611741d282e305c214dc28a832d025a149433986250d321c0c1168d890e620ec403d835886ef01e41d282d503ba0ddc67f837286ef0abc11b8079049a0e9416a81dd08ba152417182e10dda1bd433986b518d20ddc29b8bfb0a2a1574196858b025a0ec429283590fbe01ec151822d0e350dde37682d5055e0d0c11b8079049a0e940ee813106ee0e2c35a8673017a0b7c42387e5184e14943d9842b0b12158c2b087fb1a8a0a0c5cb43778d6a19cc12683a503ba138c2c5858d0abe0dac292838b0fc90dae68486d309390abe211836b00de0e2c157436b85aa08dc03c8423049a0dac380867506e6088c1a481ec86e71f941c587ea86d70e9416a81dd046e01e4098842306e61634249836b06ee0dfc3f243778caa0dfc427437387660d2c42787870fc90dae09686a3036a1e740e2835b98e61f62196cd9709ee2e1a03cc079065a0d6c037837f08450d963fb82e50ff90d6e170807f8a7601fa196c079046e0e9416a81dd08ba17f418582fb07ae0cb44278763060e200c157885f076e0a8c418851f1b120d94381873118d208b611682d2865b0e9416a81dd08ba17f4196830b05f60f5c1b281b482cb1d3c172875680f308dc1d282d503ba11742fe854906160bec170824f0b7601e41eb8165065a30941c5835a86cb01f4223435b86f220e20b2c84f0ec60edc0b2838d0e61059617082df184a210460e810707c21e0203cc3a505aa07742a4824f0aea157429c8237026205941ad807919da31c4148879d03961eea1adc8030546213c29c82e10e6208b416986990d6a148403f883082cb0e940ee8165065b0e441c5872882cb1524127855d00f231c419687010dde0e2c0b28794865b14642c583b1088e06d211bc3a505aa077422e85fd046d04c609882d590220e2c40e407f80fe0d5a0eec59f0a7a09fc298867f05ca20a42f9883082630e9416a884f026207740da42338a6214f20eec84f045e0b8c170827f0a6e167c42a8bfb0a321fec2a7887903b904c6427822f074a211c172851b105209fc2cf82330a9e07fc15286eb0fa21b140988b9310910c1e2a482e305c215d45fd824f0a760aca16ac38b071a0dcc6b48730859f183461f42b785c214dc28942b390620abe172885e855b0b9439542a18a7a0814689429f83c214d428a426f84de1ea2146c2e309561102144c4a7102220742f78818836b06d42118d69070217da140c2810bba175c42742818bb2212a13fc5330a7909ee2eb85ef10b1006617182df0032116a13cc1891645) (ReplayFast.packedGroup 6 0x1c400f860301da008c0a5855105f60c34012806d09720c2c170830305be0d741fd841106a205641f38c1e804f0d84013407f86da01cc03dc013003201c417082df00f6102c1b0407b804a0b9441d407380da023a011c01300da008c039807b05ca09da03dc025004601cc0fb882a80e7052c009801900e2007c2a8830b05f60b841a8835700f63372011c06d0026052c00c8071003e154412382e105be008c1b08c1304262fb42dd840b0c35008e036802500e6008c046849700fd0236036837b107901fe1bd883a80e701b400c8013027a0352037c025105a0b9442d406d8296004c00c84fd00e100960a5802508da007a012c013003204c4038401980fe00640368613003d0066012801300de21d404780190482184c54c406f8026009442a82e105be01cc42189af00dd01ce012801306ea2152037c38f0e69009600c8a61003d008e39684970e55006600f8019002618140368835013a046c39a838310a90066009808d0032185400f40198026023417d8303003e184c19b4013803e35c429482a100e6117400985290a8e0b8c1708559040a166436e8019066a06bc037401980e60b8c009854705c214a42ac82050b321b74122820704121174186830305be04ec6328b4109ba06ec058401385f60094294801905f60c0c01182df0b5e155464580870ab20914009846d0cc20cdc59283cd021603f4434850f15c1004e17082df0a5215641058c13010e322c00c85af08ba08c400983cd079e08d2009c01305c2008c041835707a60cd409d407385f60096181860d0c160cda00cc019066a007c2a385290c1a052422e810b004a14f42d1810d047a0904122813b096e01cc09c8b22821b0064167801e80e701cc40c879b03961ee2039c10d0f42177c3c840258032007c30686b080330bec1818d4900320094009830305be151c0a48d251a4e0e9425884ab190e050463185a3098601cc09c8c068293078c2b785470a522fb209cc4430fea09bc3ef406f80de04e4135413d90de20840e8879e827709ac38e85df02b104e62f08158803f007c09e801882630bec1818417066d04360e881cc81fb1ce43a581d10ebd02c65928345016103de102821102de0792058c793101607143e6401f8032007c05880f681ab0b7c59240b1803e0064058841701f902c617d83030c220cda00cc01f08ba006425a81210271006600c801f011a14c417184ab087611bc146845d066a1acc08680b1041a086416e828f01a904362d78d5301ab0a2c6cc40198032007c17d83030276035419b83c70822023206ac13b003e00940098335027a117404686b3029602c42a5820d0432087423c82dd02d60a3c14581488163007c22e86b3011a0c2c181813107ea043406a80b082970b7c5a2413d85be13f45a2413b8032007c17d830305be2d1409e8337082e04ea09ec4fd02771b74046413188ba04c409cc28110ee09ec438413186160b8c170830305be0e942cc810d07f20da4105821705b903f6144861d08b9035606a885904421e1206ac0d50ef60f7c3bb40d587c60f9c41c401980320acc19a81b481630b7c5a14019803e0564159830d06061c742eb80fd027209ac11782a90032131450c84e101620b9465186eb0dda1c1433985410aba159406a83650fc60a1461387ae8033007c0ac82b30e3a04c400c838505be20b42638c2082730acc07e801f02b21c742eb845d0c2206d2098c47d02aa11d207ec2b3003e056438e85d708ba03de30b81210c3102c61c2882a80f30ab4390401f80f20bec1818337003e105c04e40a988220d4204ec12100e1007e04e80f7013a17fc22e80a9003e01e438e85f1056502a605880a881ef142413f40d585c60b8414f40a980f202a2058c01f00f202c413f871d04d6180422e85ef024201ba058c07905f60c0c6bb807905f60c0c22e80b102420cda00fc01f046601e42b4820f05f60c0c19b85ff081a1722058c20f0ad2173414485c907d620341b78509101502a640e807f8242023a00fc2e305c201fc0f4809d024202c4054801f106214dc5fd82b70535007e05480b104ba01e403f809d024212cc1708787003e01ac6cd8834803f01e403f809d024212cc058825d015203dc11482e319fe2f6c3c386ed0dea04b403586b518d204c400f80fd0882035429b882e82630974212843d0926163460b8ab681fb33fc37a8c690dda1ad43c3806b17b604b417182df003e110429b87cd185611ec0a9811d0e42338c1608774803f0b8c1708493086a007c09e8bfb0ac61fda07bc2e31042202c29b8cff17b61e1c376812d00d61ad4220801f087d02a604e81210cd601e4054838510d502a603f8079013a0484058814d096603dc1c282230a4e09741c3873101fa1a6c34c86750d6a07b40be834b0ec636242c68803050602a207ec2d1054e041c3c040f7839207440e783850f761f643ce81530276090c1c3873081ab072406a40b180fe027409080f7104202c412f86fd100d03de09081e903f602c616f8b32815321ac24c87ba813b01e4047c30305f60cda03fc30300f20bec03f806d016201fc03680790a92027404787e1049e15d42dc87f5015204e41308130815314e417182df0151023e04e807f01ee1fac03f809d011e03de03680790a920b8c16f824f0a7216e407b80a9827e07e4054843e81ef1524127857500f204e4098827304c6)) (q (ReplayFast.packedGroup 6 0x18f43318d271886289453a8a7102d200e4003803d00760bb4175835d00ee34640928afd0736013c0778cc507820ce420d868f0d0e05843cc407786a62ba4066807500ee0e441c68133143a11ac4c64185805e017464a8b408307026c1a28aa90112349c55c40fb81960c942068001155a2c9c58280fb1a32349c1a28b2d024a20fa07dc345064a10346938bf5107e2cb2065cb2b043e2ada02ecb2716a2298c52f80508007105c55e4001800203ec02e84130006032c64a822101c1000e20980e5062e0c842628003005a05a4191833709c606641064169964a2d1c52e8a5b00a103ee02e80f1843e2caa001c02f01e1000602e8003005e032c18b841301c2000407d84f90dce088207dc321036d00066a586310c521b7c00040e1830a2c4a065cb0501572a5c58140018c6a0c8437b81db144a16cc0558000800701745868ae7005a29b45348b2b082606cc0c7805116ba032c59c8d5b01c22d5c05f800315f5032e0658ccf163903c65828b0f1492291c02840db83360152055c0ed1ac9026e02e8ab28113139c0f1405d956e104c551805d1a4e0c8c558405d956e104c18b8ab106460cdc3b5808908260c5c191833709c6153455c8aad157a12040d9805d156a16d407880fb154e00e405c8d951a3e283c175405d957a0c5c04d805d0e6615f435386cf1a222aaa02ec1b309020c8402380bd01ce036c5578aa70b060b340b486910156017204dc183155502262718321008e2ae45548aad090206440f18343069233dc0728aa480f700d4072834d00f6022451a836303e607d410b809b05ba048a03dc54d05d60ba400a844f00f506fe0df83f681e3100c078422999f6095c5f441bf837e0fd2000ca67159e29940008ae483b718d40ed4227872a009a112c4510656289c462836284472a5c58f4221952e2c5a10ec21d159d087e54b8b1c843b2a5c58d421b895226b2074c0c501d108461948210843303b417c421582b6187a109c0e71a7d084662c82ea8297066c0a5420d836e2d8a105c0ff1b3d08261d8822516d1074e10381f0816b103c0e9409981320d8c1d580b483172abc553818b157108165ad8a8315d506de58f8b0f090a06da0c5c18b1555057612a857702b9080e241886c84031af43148d6a800300040f541ed8736031c1de8d3a833306640f641ff832e2f7a028c19700020142078c0f119c1000631880010c5107ee066858118a2044c31782f514dd07b621581ec83f31af4367849e83ef37042c941d381fe36fa09bc2d905ae087a019c033026d0586165816103a507c614d829d033a07f20f6cc010e0d000633686df0c6a00020f5c1971a29079665c8629142d04de21581371a11078e240836a83bf21340be414f85d223140a741db83b6078a0a9c45102a5076e37b83e51449075e1ca84830795022604c8dab0111057e18f800480f70d3c1a6807a829f02643324001832e139c24081b306422a1c0008c430dee28946b384cb029e355401d82b10d05012e62b85c50ae601c2013c04b09d20c7401340f3836613a418e85b503be063c2298c4b0c6218a40b0815f0cda1b7c31a81d703b6133451282c90a86107422480f30d0503c631d80f081b3036405b411987a204641ec415d82ba28cc026807082ef09640bb4195860a332206ac19501a904ee59a813a82d715240b54139886e04e2011c67b0045078e023868483bb0e9425141db89d2133a0e7c95302dd061e0758186839b045432441cb841205020e4c3d106aa35b20b7c2b502dd071e4d182ea837700c40178aa4836b2db40f541af8ec21d341c4870c819f033c59f41a7830e2c8a0d0c1a1126a23f40e28910834306840e481c711e5068647781d1121105de37e81771465061e1f889151246098c48b417d806a01340328c93182905be0ab81b909c1028660c8b9101422eea0b5c533181905963b0875106fa1c32067cdc916e2033c5cd416382ca18dc0b189e304ca27c205dca0d0cce282c05d85e31425059616389e10c6d05762bc825482b3115421f4155858a34a20a9c135028102865f78c1b018e343c69d4063806a07d407180a100c504f66cb813d0b920cba0a6c39b018e351a0a5c02b196503e661f82071a5100860ce80f900422daa0a4c2971b71019e0338065075d051e2b485ff0b59050668084de80db01b42d6413d842a3184641413b95be03445714139833a331a098cb1501a22c62092c0c701d104360c6810b832e2c4a07ec0fd04f22c4a07ec1931a1503e60fa80e310d101f603e814681ab160c13e40c18326060460840b18b4e12ea03fc48b00fd02a659b8b9f1a322ea204ec061018201da048c395024a2aaa047c0d105e502361c9807080ff0e9c038401380260e8203dc013074501e6009831a80e7004c2b5407180260c52037c2b90c0234a2036c507075d009e24281ad0d5a32c2012c34506922f5a011c01319f60c6c33e401f8026327c6f385c880332adc0668ae68027008c0398013003201c4170801f0a5a02a2011c073004601b40128013003201c4186830305be007c38e80910c0601bc26e8159098e2d22011c06d011e052c009801900e2007c2a882e10152008c0128027020e03e2013c02500f2008c16f80270eea0d9c0c3402786e201ea011c06d011e01fc011814b00260064038801f0aa2154c036802505c20c0c16f8be50816009a011c0130032) (ReplayFast.packedGroup 6 0xc6401c8501005a04e416081b9042e081c052814900330ff400c83b106a606bc04680f081a3032c00284f1090e0c9c26e8157076a00b41d88a19096e04cc13380f70006050c075816f01a1050e0658005007200b419384f1090e165c0a181cf029d050e00284f1090e0c9c50c80cb09ba04cc25b826701ee165c6ae8157076a0a540dc8a9f002f050c00b833f188d053e2788487064e286426e8133096e099c07b800302ae03441da40f1956e00bc66140d187620b040dc8217040e2a7c052812307fa02845bc80e1067902861d8835301420d1407840cb800a13c4243832709ba115401c8501005a0ec401e80cb01a2067a076c11702a1034600284f10632121c25c832709ba115401683b100721404065843f0a72141c0ab83b506a635f40b781b90536033e10b820706c6029408b86c0819713c418c8487097200f41938157076a28640968439027e067405f8d7d02de06e403880bb041e335c0678187167d00e601c8004805b00b400284f1090e00e406581271681032e0168b4e817f0134075817701921d943ae87450ec21d042f18de280730c64648402d800a0c9c27880ee804f03341a383c318a10036241818d10e5002604c8695001a1144193811d022e053a002c175007200140ba8009004e00b4058c4f3007f0c9c0774027968a00160ba8009007e00145878b2d16a2063c1a28bdf16ba1094058400582ea002401380b1017e001411240bf8a0e32ea058c13508a213cc23b8c3d08e9009e01f8175000a05d40138b2a807f104c18b86e916ba05d4002803f02f9026e1ed8a88801305d40048039963e2d1c01c8b59081a02645ae4039863e00bc5968d4d0c5218d46af80390d2a2d7202bc581080a08fa013c02f1a9618bc3318629169e2d5c1a283ff072a2a2424a81fe801305d40178027081a02c40cb8d4b0c6218a436b86210c6a001402b8b41162e2d142418d030dd232d400482ff01362d2a02bc40d062e1ba45a24005805e02c46a586290c6a18c431086d7032e10340028099169e2c7424181ab1a0632d40048b6100ae16fc10c8420800b065c2068317073e1ba458e800503561bfc68182490012082c02b8afb01da0bc42cd8b3916c2039c2758db50e6502c6592840d1656026637484f305fe054a013c02f064e009c6a58629016213cc01f80ef16822c5c0eb8b42807f02c427983270d2a11440a98a27044a03bc0068039007e0bfc247850706761ba420b811d022e043c2d4814f0132032c1a480bf03fe24ec24b893c81632c740af8b56804f011c594831f1626120c52a817d164e009c0928bf501a202c20bec413062e1ba4595417595720c9c5558ab1156e1a54228813509e600e40a080ef155a0bfc5598251066e103455a416989e60c9c22882e909ba23146664153864e054a009c6b90dae32d2001c04d0006004a0b0c72f06f21c8a02ec30900b904e618c84f1090e29fc14b84b8826f06e42ca847c826714c420f843e82631d341c3870c825310d463281cb0ab103f65a48c9516bd03ee0008aba81e7068419a89331216071447b40f1927224c447a833503a224ea019c345006503861a281ec81972b8c572825115b5028e18b8145141e1cca04dc4f5081616fc37081a9153901460008b52805b2d045838345191d009e5938345165233cc593400387560eb46ae8d208003026c1a28003005e00041d88051006a00b401380bd01a204940f3804d00ca02c454b822114a2028c09840b180ca01345928a5701462c8a028c09b000600b45418add152e2b6a016c003005a032a013c6bb196d000e04d8051005a0c84023800100062ad45568345072a0ffc5558485004e2a3c67986ab157a18842ce8aaf04da05fa001c09b076200b42628c7f06a62ad41ca83ff155a06cc0de8aab139a009c001409b8162026c5938a97163102c6209809b0002014407084f9086e325405880fd07d22c5a070c0f10135032e10e8b2880a30144065822300a22cb2065cab900a300040168321008e120406583b1068a0384017805119e6335406886291a9629545fa8b251646295c092806300ca02cc0be4051805e014407940e181960d14240802d0642011c55a839507fe1aac68e86df0afa16042c38abd155e2adc556841709fa0b6c6d486f68197026c01780fb0196038404d40fb813600bc01680fb00a3299c532805081f700b404d80f3805e24bc60540cb9a9618c431486df019503be2098caa805b03cc20683251a4e03bc10f802c81e700b40778a97005e2c7c5278a4b00a103be077840d064a349c59540ef805a2cb4070ca9b1625032e19081da8157018c0944091861e065203bc319027101761938d0c809f0c641884041864e05d201ec3191a5500ee25781dc805b00041908047098a026c1d88aad0366103455b8325156232542a6834514762ae427381bd1556010401683530a223464553818b07361b6c0fc84450b0223141748abd026e0d7c27e81f6805b273c4e684fd080a2af2000c001008e00ec065803d009e00b454b83450156063c229808917be18a431784250cc608741ca83ff19aa0eec23f857d163e0c6451e402d961200b45a6805d168203cc64a841716a9013e190809b1552024455a403d955a0384582403b80020c842068325019603ec0d98183005e2a5c0c283451606063c229808917be18c4314862d0c5e18cc33686350c82))) (q (q (ReplayFast.packedGroup 6 0x46001800116a6001e00280030002104c07e4005800a00dc010857d000e00040018b6316a62cbc1a2881f0c5218bc331809b16b6346457f81250b09001e0008003005e29dc673801115d600645a98a7b03fe03340f58a83032e10a421386290c5a18bc01386350c7a198c1c683c100ea0bbc1cb839b0732001c02f805900b61abc0d88d16804300dc002800300022d242be83230002000c017801101de138c0068b20800b0014008c00100062d8a002c005002200dc010800300022cbc5a98b5f103e065c1a284fd0c6218bc5b286d70cc6015a010c029062e36540178003000200841cf80d3080e02f407380e5068633c400c8b5f0c6218b457f8b3d15d613f4349863d013a27640e68b6503d20e342c183ed01a9008619183171b2a0e94271800300022cbc57f8b5b16be065c0f286e509fa2cf45758db301ce01ec0cc8b108033000c0008b2e802300a40028037000600045b1802d0002000c19183370a9a0bf400c8345191e29e45978b1116be207c0ff86290c5e1094331801100720084063839b077e0f045b285870d7e2cf4031803d82ce02aa01cc35315d6033401c8497143e24f41c68111119500e650d8945071a044446340118002000c0088b5b015a008201bc00301f500b619180ee800b0014014c00300022d22008c00300020812002c33507fa000c000840d082e104c1918abb000a00540268121022e047408782eb02da000c0008019002203841ca8bf6800b0ff40008003081a105c2098abb064600141988121022e04740878b8100960e4c008c003000200641a280e1197e00a45fc8be1184616c405d8a0301020042014ccbf01c20d14647802595d62bfc58880350b61008653c8aff1622035c03481de8033000c0284005881a105c1fe847f08260012008c0110a5a36945358332800b000c000804716a62d8c5b28b5b068a16046e84003800a000c00c80210036003c0148529004900a6010800f003600640018005063213c424384b90a5600960a884171b22021c08b8082804300640018005064e0c642438071004201cc0a885290826103420b8d911ba607bc016801080430c64243832700e213c425c8151063213c4243840d082e31342318090803300142788319002e00140a880190042005434a800f0036000c08b811d010a33bc3c58160804300140a88005064e0c6401080730afa121c038801902d20e4c00184f114320ff42098417004a019c048844d005a0474008808503c214d40148cd715622d040928cc2805b035c071806c804300140a880050632121c1938071003200142788319090e12e42098425007a05ec0b48ab10db22d0200cc00509e20c6400b8018803f315403e4019800a054408b8005082e104c0018327063213c4243801914fe12e408e801f004203d40088071004b14cc0f740218526067a00fc03500423304008808518d6006c0394019882e104c19384f1090e047400c813d19d204d400881410a72056200cc327063213c401a8439066607d409f803d18ea05c466d80728007001418c84f10006005e2068a368007001418c84f1090e00e400180170032007c07c84b8803f121c2788127064e04a200cc327063213c424383b50082055c23184b9140e30fa00bc0050632000c01c848709e2049c01683b1064e005c0a8812107fa045c08e810f003229fc25c847d02f615f46948595033a014c1d88353003d00660a8867d090e13c4093832714320c642498437086a10bc01b8019004a12dc6948147040e07f414c40258cfa009464f8043040e335c0f880c8804b01c405b87ed03690066212801909b611940d080250d522ab200cc67d0122320c0388d290eca1d143b0869d0e91005e00280ed0072001424384f10006049c18c8017097200b41d883b5064e055c00c857d14fe05ec1a9815107fa0474027805382762ac2027c005064e0c64243801f826201c41c98053156100662788077026d005e00180050072121c2788127005a0ec41938319086e05440878117023a005c0cf804f179231d41b0856d00e615bc05b80c902c9005e002800302a2045c0908435086e13c4243832702ae0ed400b82bb0371005e25b8d7d03a606e2001cb45000a00e4280802d07620d4c18c84f1090e023400184b91a52085c10380a5002e04e45e480d0802f001424384f1064e023401c8319000612e46948217040e029403781550afa140401680190245000e046800509e200e401683b1090e0c9c50c801f007a15f42b48d2902aa01bc2988217041e081c6418a9f0586029422a81330a2a099c0018095142a005a04ac4250632048c1fe80a1041207040dd834505ce01c435283931a35007e0468005063200e4280802d07620d4c1938487012a02fc06580f101d60134038801f0756033a078c005005a0ec401c808d09e2025428080bf01960d4c1938487033a365c2e48217040e320c0528455087e141c068c1170df102fe25b8327063213c42438953056a365c00f81c3025a067405f40cb8a02032c0cf84b70cfa13c4243832714320c64096812b087204fc05f8071003e083c161815119ae0ff406480f3034d032e25b867d033a0a6c6cb853903fa081c2e4408d8072032c01683b1011a2f2400280d114fe13c4243832702ae0ed40cf81b9042e081c54f83631542071a046c0cb000a0ed40688a7f0afa13c4243832702ae) (ReplayFast.packedGroup 6 0x23402f8125005e080418e8009810e01b404c8040800b01b4004841306460c5c02f8085000a000400380ef011a013c04384e30902065c017881f10e618a42be88c31b2a01ca004c005010e001c046835300be003c04284e7068602240138001005e065c00686cb00aa2c2c59b8631006a07d40048b1a801f00041a9804f063a009c1ca808509ce0d0c0448069006e017c0338045005e065c36581251a0e01ac032842500c602cc01e8040801b0e5418e8481008a00bc6508daf05ee18cc350805509360b9a002c04109e601b401f800506a5001e020831909f201b40068487000e3244093400d80da325427c8323010a000420b80ef009e00e40438027044e010a001c03300cd0006000840d064a349c0204001810a010402f808d00223464000800f009600341a580030071003e5298086800300bc0cb800d098a120427386cb001e13f400080cd10ae15f40358325081a350c68c80b505b60852000c197064a10346a18d19014e0f7400080b505b6056c6ef861e801f10341d4832501fe0fe468c800d19f6003c1e2811301010046039801100be02340cb800d018e0e6c192802f068a01540a6883f0c5e101433183c10b0e01b42a680370082019c01c806b000a005a008c08d0096003402f8031068e01840618197029a01541c6862d0c7a0042007cb3f19f60362006c027001a0c943b58040801b009c02f800d00320e7c2048317004206940d180e70426372c007801b062e0c941cf81bf0dd20254467400f8a6610241928317066e0e94189801d001e00541cf8107012635941fb833b012e05ac4cf82110116115c20f801e804300ac086800d003210241cf8021020e024c088811b1aca372c180867b0ad214cc11d82990b55008620487b1071a1c5200dc01b03460a4c43480a2801b0c5c1928409073e01c4006848d066e0e942688d6507ea040c011400d862e1024192839f004a01c423f802b00320cdc27183a500421244282802f005a15f4006810b10e500b618b8733080e039462c4021862e1024192839f004a01c42868021013a008a015c0190119008e1cf832517b200ea00cc0190046017402b40238056356c00c806f081201440c98023041601ec0628047059a0e7c274802d022a1eac40b84f918de02543b4402d9b961d74258873a8057356c00c806f064a10240288193008e0b340168023073e2f6418b807100f201fc0ec848900ae13a401581150077051419d810880570c9418b839f00e22f6401581c909ca12940b1402b8076086a00ccd5b0046082c1928317003200ac026807900fe016402d807d018201dc2e3824b0572014a026c0191ab6013402e807c809b356c011820b0032013402ec40902a1013602c805b00ee0b34653824b015500ae00c8d5b0046082c6b2810100560174026807c80bb13c402e404d80b2016c03b82cd194e092c08287f2805700646ad8023041610241cf831700f2016402d807d018201dc12580c500a6045434f892880470c5c192802302ba0af46b240199ab60c9418b84c5037a013403f802b0032008c11480ff1ac900ae1928317073e01340388d5b08122f645918b3f09d206040d6802b1336266401d84f90e66267404a81150bca17b44e5402b894a139200cc20b098a06f400c80911662092c06281ad0056020c48340198312082c1928317073e13140de804d00e2006412580c500a604546e584a91205014e1cf8409064a2f6402989a7134a17d42f689a9007626aa029c317064a10241cf8071094a28da00cc189064a0c5c1cf8071098a01d40d682cd00a60064252899680a70c9418b839f00e210245ec8053007604bc2548d7104b5014e1cf8317039901366ad8409062e0e7c026809f00a6062405280a900ea13a40d682cd01421f543d187c918de046439987db106609a43e040a98312092c65387a70ff202a4055c1150fe502a62fa85ed0ffe31bc40240a584a619ec6b240a1835a0b343e28c670f91014e59184e9035a1f5427c8052813f01340488b3f166203140d6802b0e7a020e0728082813b040c6b2402b805606b40b9409b9a82012a04acd8d1ade101a000c001015102460008bae811b0004569408780022b52042c001158d020e0008ba2810300045cf407d80022f0203dc001174901de0008bac80eb00045d3407380022b02037c001176501b60008aca80d70004564406980022902033c0011585017e0008aa280b700045de405980022f0a02bc0011769014e0008bbe80a300045d8404f80022b3a025c001157d011e0008bb680870004562404180022b4201cc00115ad00de0008a3e805b000454540298c8e1914310862f126e05e2013c0011599009603881d907ea00861d3857100e1006627482cd1391005e03180e3064a0b6c27e801705fa1afc0b381bd0341004601580cd19a500260d684e70dae19b43108c3b03aa16dc2128c38800f0c64228809f00810016004840d0131000e0cb84eb03f500060028319000600040088b111576001c5a98345165e063c2298bdf0c5218bc5af8b49084a198c27c8c95081a2d6c5448ccb01350046008806b000a000c000812d157600bc5978b21035635345a486290c6a00645a9834516be32541fe811d021e07b401240198006000455d8a7d000a02e457f8ce102e62d6c6ad8b3c80230044002800300022bac55d8a8316922d6c5af840d1929)) (q (ReplayFast.packedGroup 3 0x2c27380088017001c0028027000601ac046820300bd0016003808d00be0214241800300d6002c025800f007210440a58629062e00040278005008200340248d1f00e5003e275811e801b0004027831d0162021a005c317000601ac02f8007011a02140cb8001009e001406f807301d20e741258029015e00bc0058c3501b5000e003808d0906017c0428197000a000c01c84eb001a009c2098db30afa370a006c007011a021400180390906017c0cb8001009e32d436a8663068a3022001c007011a017c04281970002013c0028415004e026c0038005082a009c006808d010a0374001400d8002013c1ca8007082e) (ReplayFast.packedGroup 1 0x4300be001c0468085032e00040278483000601ac0028027001200e4009808e8013001c0468085082e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17883 : (runProg 6 (evenMask 217) (s17883,get4 s17883 0) p17883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s17883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1374 27),Z5705,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2438,(R Z7506 u88 88),Z2438,Z2438⟩,Z3294⟩,⟨⟨Z505,Z4907,Z505,Z505⟩,⟨Z1528,(R (R Z6050 u70 70) u85 85),Z1528,Z1528⟩,(R u37 Z2703 37),Z3575⟩,⟨⟨(R u80 Z760 80),Z5086,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1893 101),(R (R Z6778 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2929 57),Z3876⟩,⟨⟨Z1098,Z5333,Z1098,Z1098⟩,⟨(R u44 Z2235 44),(R (R Z6947 u70 70) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3172,Z4244⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,Z5812,Z1394,Z1394⟩,⟨(R u121 Z2529 121),(R (R Z7792 u35 35) u52 52),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨(R u80 Z592 80),Z4945,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1552,(R Z6486 u88 88),Z1552,Z1552⟩,(R Z2779 u38 38),Z3632⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5124,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1974 37),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2952 57),Z4088⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5432,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R Z7047 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3201,Z4312⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4640,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z5960 u4 4) u68 68) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2592 u98 98),Z3441⟩,⟨⟨Z677,Z5000,Z677,Z677⟩,⟨(R u91 Z1596 91),(R (R (R Z6732 u4 4) u68 68) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2804,Z3763⟩,⟨⟨Z928,Z5172,Z928,Z928⟩,⟨(R u121 Z2106 121),(R (R (R Z6850 u4 4) u35 35) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4138⟩,⟨⟨Z1202,Z5523,Z1202,Z1202⟩,⟨(R Z2354 u38 38),(R Z7126 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3247,Z4370⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4688,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1502,(R (R Z6006 u4 4) u68 68),Z1502,Z1502⟩,Z2646,Z3519⟩,⟨⟨Z707,Z5054,Z707,Z707⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6755 u4 4) u35 35) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2856,Z3830⟩,⟨⟨Z1000,Z5241,Z1000,Z1000⟩,⟨(R Z2217 u108 108),(R (R (R Z6880 u4 4) u52 52) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3111 57),Z4178⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5596,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2389,Z7290,Z2389,Z2389⟩,Z3274,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1380 91),Z5736,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u80 Z2465 80),(R (R Z7572 u85 85) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3300⟩,⟨⟨Z510,Z4915,Z510,Z510⟩,⟨Z1538,(R Z6090 u70 70),Z1538,Z1538⟩,(R u101 Z2732 101),Z3589⟩,⟨⟨(R u80 Z809 80),Z5104,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1897 101),(R (R Z6800 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2934 121),Z3890⟩,⟨⟨Z1103,Z5356,Z1103,Z1103⟩,⟨(R u44 Z2239 44),(R (R Z6965 u70 70) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3180,Z4256⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨(R u27 Z1398 27),Z5841,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u34 Z2558 34),Z3372⟩,⟨⟨Z621,Z4979,Z621,Z621⟩,⟨(R u27 Z1560 27),(R (R (R Z6717 u4 4) u68 68) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2788,Z3641⟩,⟨⟨(R u65 Z859 65),Z5131,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1995 101),(R (R (R Z6824 u4 4) u68 68) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2973 121),Z4096⟩,⟨⟨Z1148,Z5450,Z1148,Z1148⟩,⟨(R u101 Z2317 101),(R Z7057 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3205,Z4324⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4656,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1447,(R (R Z5975 u4 4) u68 68),Z1447,Z1447⟩,(R (R Z2618 u35 35) u52 52),Z3454⟩,⟨⟨Z681,Z5026,Z681,Z681⟩,⟨Z1615,(R (R (R Z6737 u4 4) u68 68) u71 71),Z1615,Z1615⟩,Z2813,Z3787⟩,⟨⟨Z934,Z5176,Z934,Z934⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R (R Z6854 u4 4) u35 35) u68 68),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4146⟩,⟨⟨Z1210,Z5538,Z1210,Z1210⟩,⟨Z2368,Z7177,Z2368,Z2368⟩,Z3260,Z4378⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4710,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1507,(R (R (R Z6013 u4 4) u52 52) u68 68),Z1507,Z1507⟩,Z2680,Z3546⟩,⟨⟨Z716,Z5067,Z716,Z716⟩,⟨(R Z1812 u100 100),(R (R Z6761 u4 4) u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2868,Z3854⟩,⟨⟨Z1030,Z5251,Z1030,Z1030⟩,⟨Z2222,(R (R Z6905 u70 70) u88 88),Z2222,Z2222⟩,(R u121 Z3132 121),Z4186⟩,⟨⟨Z1307,Z5635,Z1307,Z1307⟩,⟨Z2406,(R Z7332 u88 88),Z2406,Z2406⟩,Z3278,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1384 91),Z5750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 Z2475 104),(R Z7586 u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3306⟩,⟨⟨(R u27 Z531 27),Z4924,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1543,Z6171,Z1543,Z1543⟩,(R Z2748 u85 85),Z3602⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5111,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1902 101),(R (R Z6804 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2942 121),Z4054⟩,⟨⟨Z1108,Z5400,Z1108,Z1108⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R (R Z6978 u52 52) u70 70) u88 88),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3184,Z4272⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4612,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z1402 27),Z5866,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2571,Z3378⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨(R u27 Z1572 27),(R (R (R (R Z6722 u4 4) u35 35) u68 68) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2794,Z3668⟩,⟨⟨Z896,Z5139,Z896,Z896⟩,⟨(R u104 (R u72 Z2052 72) 104),(R (R (R Z6828 u4 4) u68 68) u88 88),(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,(R u121 Z2977 121),Z4112⟩,⟨⟨Z1156,Z5490,Z1156,Z1156⟩,⟨Z2329,(R (R (R Z7095 u71 71) u85 85) u88 88),Z2329,Z2329⟩,Z3210,Z4342⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4665,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1476,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1476,Z1476⟩,Z2626,Z3465⟩,⟨⟨Z691,Z5036,Z691,Z691⟩,⟨Z1628,(R (R (R (R Z6744 u4 4) u52 52) u68 68) u71 71),Z1628,Z1628⟩,Z2834,Z3811⟩,⟨⟨(R u27 Z954 27),Z5185,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6871 u4 4) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3089,Z4158⟩,⟨⟨Z1219,Z5567,Z1219,Z1219⟩,⟨Z2376,Z7185,Z2376,Z2376⟩,Z3266,Z4396⟩⟩,⟨⟨⟨Z475,Z4720,Z475,Z475⟩,⟨Z1513,(R (R Z6017 u4 4) u68 68),Z1513,Z1513⟩,Z2688,Z3563⟩,⟨⟨Z739,Z5075,Z739,Z739⟩,⟨(R u37 Z1880 37),(R (R (R Z6767 u4 4) u68 68) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u104 Z2888 104),Z3861⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5292,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z2227 44),(R Z6916 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3142 121),Z4202⟩,⟨⟨Z1332,Z5661,Z1332,Z1332⟩,⟨Z2420,Z7347,Z2420,Z2420⟩,Z3282,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1389 91),Z5793,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2490 57),(R (R Z7674 u52 52) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3312⟩,⟨⟨(R u91 Z554 91),Z4932,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1547,(R Z6438 u85 85),Z1547,Z1547⟩,Z2768,Z3615⟩,⟨⟨(R u80 Z819 80),Z5119,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 Z2947 57),Z4068⟩,⟨⟨Z1114,Z5424,Z1114,Z1114⟩,⟨(R u37 Z2284 37),(R Z6986 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3194,Z4298⟩⟩,⟨⟨⟨Z88,Z4624,Z88,Z88⟩,⟨(R u91 Z1422 91),Z5872,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2585,Z3388⟩,⟨⟨Z669,Z4995,Z669,Z669⟩,⟨(R u91 Z1586 91),(R (R (R Z6728 u4 4) u68 68) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2800,Z3747⟩,⟨⟨Z920,Z5158,Z920,Z920⟩,⟨(R Z2086 u33 33),(R (R (R Z6835 u4 4) u52 52) u68 68),(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u121 Z2981 121),Z4128⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5505,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2348,(R (R Z7112 u71 71) u88 88),Z2348,Z2348⟩,Z3239,Z4356⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4672,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1498 u85 85),(R (R Z5986 u4 4) u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2639,Z3510⟩,⟨⟨(R u80 Z700 80),Z5044,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1644 80),(R (R Z6748 u4 4) u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2841,Z3817⟩,⟨⟨(R u91 Z980 91),Z5205,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2168 u98 98),(R (R Z6875 u4 4) u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R Z3101 u108 108),Z4170⟩,⟨⟨(R Z1227 u8 8),Z5587,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2380,(R Z7233 u88 88),Z2380,Z2380⟩,Z3270,Z4412⟩⟩,⟨⟨⟨Z497,Z4730,Z497,Z497⟩,⟨Z1519,(R (R Z6022 u4 4) u68 68),Z1519,Z1519⟩,(R Z2697 u100 100),Z3569⟩,⟨⟨(R Z749 u16 16),Z5082,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 Z1889 101),(R (R Z6774 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u104 Z2897 104),Z3868⟩,⟨⟨Z1067,Z5300,Z1067,Z1067⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6928 u52 52) u70 70),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z3150 121),Z4226⟩,⟨⟨Z1355,Z5688,Z1355,Z1355⟩,⟨Z2432,Z7395,Z2432,Z2432⟩,Z3288,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4504,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z1377 27),Z5721,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2441 44),(R Z7509 u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3296⟩,⟨⟨Z506,Z4908,Z506,Z506⟩,⟨Z1534,(R (R Z6052 u70 70) u85 85),Z1534,Z1534⟩,(R u37 Z2710 37),Z3577⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5090,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1894 101),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),Z3879⟩,⟨⟨Z1099,Z5337,Z1099,Z1099⟩,⟨(R u44 Z2236 44),(R Z6953 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3173,Z4246⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1395 27),Z5813,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2537,Z7852,Z2537,Z2537⟩,Z3337⟩,⟨⟨(R u80 Z603 80),Z4947,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z6713 u4 4) u68 68) u70 70) u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2781,Z3635⟩,⟨⟨(R u80 Z826 80),Z5125,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z6818 u4 4) u68 68) u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2953 57),Z4090⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5441,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2310 101),(R Z7052 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3202,Z4314⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4644,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1428 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2593 u98 98),Z3443⟩,⟨⟨Z678,Z5021,Z678,Z678⟩,⟨(R u91 Z1597 91),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2805,Z3780⟩,⟨⟨Z930,Z5173,Z930,Z930⟩,⟨Z2117,(R (R (R Z6851 u4 4) u35 35) u68 68),Z2117,Z2117⟩,(R u57 (R u27 Z3014 27) 57),Z4140⟩,⟨⟨Z1205,Z5525,Z1205,Z1205⟩,⟨(R Z2355 u38 38),(R Z7172 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3251,Z4372⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R (R Z6007 u4 4) u68 68),Z1504,Z1504⟩,Z2675,Z3524⟩,⟨⟨(R u80 Z709 80),Z5060,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6758 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2859,Z3832⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z5244,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z2219 u108 108),(R (R Z6881 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z3112 57),Z4180⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z5606,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2392,(R Z7308 u88 88),Z2392,Z2392⟩,Z3275,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4520,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1381 91),Z5747,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2469 104),(R (R Z7573 u85 85) u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3301⟩,⟨⟨Z511,Z4916,Z511,Z511⟩,⟨Z1539,(R (R Z6118 u71 71) u85 85),Z1539,Z1539⟩,(R u101 Z2734 101),Z3593⟩,⟨⟨(R u80 Z810 80),Z5108,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1898 101),(R (R Z6801 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121),Z3892⟩,⟨⟨Z1104,Z5360,Z1104,Z1104⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6968 u70 70) u85 85),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3181,Z4258⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4600,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1399 27),Z5844,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u34 Z2560 34),Z3373⟩,⟨⟨Z634,Z4983,Z634,Z634⟩,⟨(R u27 Z1564 27),(R (R (R (R Z6718 u4 4) u68 68) u70 70) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2790,Z3661⟩,⟨⟨(R u65 Z866 65),Z5135,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1996 101),(R (R (R (R Z6825 u4 4) u52 52) u68 68) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2974 121),Z4100⟩,⟨⟨Z1151,Z5452,Z1151,Z1151⟩,⟨(R u101 Z2320 101),(R Z7062 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3206,Z4326⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4660,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1455,(R (R (R Z5977 u4 4) u68 68) u85 85),Z1455,Z1455⟩,(R (R Z2619 u35 35) u52 52),Z3456⟩,⟨⟨Z688,Z5027,Z688,Z688⟩,⟨Z1617,(R (R (R (R Z6739 u4 4) u35 35) u68 68) u71 71),Z1617,Z1617⟩,Z2829,Z3789⟩,⟨⟨Z936,Z5178,Z936,Z936⟩,⟨(R u34 Z2135 34),(R (R (R Z6855 u4 4) u35 35) u68 68),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 (R u91 Z3040 91) 121),Z4148⟩,⟨⟨Z1212,Z5539,Z1212,Z1212⟩,⟨Z2369,(R Z7179 u35 35),Z2369,Z2369⟩,Z3262,Z4380⟩⟩,⟨⟨⟨Z459,Z4712,Z459,Z459⟩,⟨Z1509,(R (R (R Z6014 u4 4) u52 52) u68 68),Z1509,Z1509⟩,Z2682,Z3548⟩,⟨⟨(R Z722 u70 70),Z5070,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1813 u100 100),(R (R Z6762 u4 4) u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2874,Z3858⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5252,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u44 Z2224 44),(R Z6906 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3136 121),Z4194⟩,⟨⟨Z1329,Z5636,Z1329,Z1329⟩,⟨Z2414,(R Z7337 u88 88),Z2414,Z2414⟩,Z3279,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4532,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1385 91),Z5751,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z7637 u88 88),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3308⟩,⟨⟨(R u91 Z541 91),Z4925,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1544,Z6251,Z1544,Z1544⟩,Z2753,Z3603⟩,⟨⟨(R u80 Z815 80),Z5112,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1903 101),(R (R (R (R Z6806 u4 4) u68 68) u85 85) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2944 121),Z4056⟩,⟨⟨Z1109,Z5406,Z1109,Z1109⟩,⟨Z2276,(R (R Z6979 u70 70) u88 88),Z2276,Z2276⟩,Z3188,Z4280⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4614,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z1403 27),Z5869,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2574,Z3380⟩,⟨⟨Z665,Z4989,Z665,Z665⟩,⟨(R u91 Z1580 91),(R (R (R Z6725 u4 4) u68 68) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2795,Z3670⟩,⟨⟨Z898,Z5141,Z898,Z898⟩,⟨(R u104 (R u72 Z2053 72) 104),(R (R (R Z6830 u4 4) u35 35) u68 68),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,(R u121 Z2978 121),Z4114⟩,⟨⟨Z1158,Z5491,Z1158,Z1158⟩,⟨Z2341,(R (R Z7096 u71 71) u85 85),Z2341,Z2341⟩,Z3211,Z4344⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4666,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1494 u85 85),(R (R (R Z5981 u4 4) u68 68) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2630,Z3491⟩,⟨⟨(R Z694 u16 16),Z5039,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1629 u16 16),(R (R (R Z6745 u4 4) u68 68) u71 71),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2837,Z3813⟩,⟨⟨(R u91 Z967 91),Z5188,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6872 u4 4) u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z3096,Z4162⟩,⟨⟨(R Z1222 u8 8),Z5572,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2377,Z7187,Z2377,Z2377⟩,Z3267,Z4400⟩⟩,⟨⟨⟨Z478,Z4722,Z478,Z478⟩,⟨Z1515,(R (R Z6018 u4 4) u68 68),Z1515,Z1515⟩,Z2691,Z3564⟩,⟨⟨Z742,Z5077,Z742,Z742⟩,⟨(R u37 Z1881 37),(R (R Z6768 u4 4) u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u104 Z2891 104),Z3862⟩,⟨⟨Z1063,Z5293,Z1063,Z1063⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6920 u70 70) u88 88),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z3143 121),Z4212⟩,⟨⟨Z1347,Z5674,Z1347,Z1347⟩,⟨Z2425,(R Z7349 u52 52),Z2425,Z2425⟩,Z3283,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1390 91),Z5798,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2493 57),(R (R Z7678 u52 52) u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3314⟩,⟨⟨(R u91 Z557 91),Z4935,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1549,(R Z6442 u85 85),Z1549,Z1549⟩,Z2771,Z3616⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5120,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1939 101),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2948 57),Z4072⟩,⟨⟨Z1115,Z5427,Z1115,Z1115⟩,⟨(R u37 Z2285 37),(R Z7026 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197,Z4300⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4628,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1423 91),(R (R (R Z5954 u4 4) u68 68) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2588 u98 98),Z3390⟩,⟨⟨Z670,Z4996,Z670,Z670⟩,⟨(R u91 Z1590 91),(R (R (R Z6729 u4 4) u68 68) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2801,Z3749⟩,⟨⟨Z922,Z5161,Z922,Z922⟩,⟨(R u121 Z2093 121),(R (R Z6836 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121),Z4130⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5507,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2350 u38 38),(R (R (R Z7114 u52 52) u71 71) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3240,Z4360⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4676,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1499 u85 85),(R (R (R Z5993 u4 4) u35 35) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2641,Z3512⟩,⟨⟨(R u80 Z701 80),Z5045,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1648 80),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2850,Z3820⟩,⟨⟨Z985,Z5228,Z985,Z985⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6876 u4 4) u68 68),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R Z3103 u108 108),Z4172⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5589,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2381,Z7242,Z2381,Z2381⟩,Z3271,Z4414⟩⟩,⟨⟨⟨Z498,Z4732,Z498,Z498⟩,⟨Z1520,(R (R Z6023 u4 4) u68 68),Z1520,Z1520⟩,(R Z2698 u100 100),Z3570⟩,⟨⟨(R u80 Z751 80),Z5083,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1890 101),(R (R (R Z6775 u4 4) u52 52) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u104 Z2899 104),Z3873⟩,⟨⟨Z1095,Z5304,Z1095,Z1095⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6929 u70 70),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3155,Z4228⟩,⟨⟨Z1356,Z5690,Z1356,Z1356⟩,⟨Z2434,(R (R Z7489 u85 85) u88 88),Z2434,Z2434⟩,Z3291,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1378 91),Z5723,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2447 44),(R Z7510 u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3297⟩,⟨⟨Z507,Z4909,Z507,Z507⟩,⟨Z1535,(R (R Z6054 u70 70) u88 88),Z1535,Z1535⟩,(R u37 Z2716 37),Z3578⟩,⟨⟨(R u80 Z806 80),Z5102,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1895 101),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),Z3880⟩,⟨⟨Z1101,Z5347,Z1101,Z1101⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6956 u70 70),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3174,Z4252⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4592,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1396 27),Z5816,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,Z3339⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4949,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1558 27),(R (R (R Z6714 u4 4) u68 68) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2783,Z3637⟩,⟨⟨Z830,Z5127,Z830,Z830⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R (R Z6820 u4 4) u35 35) u68 68) u88 88),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2955 57),Z4092⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5443,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2311 101),(R (R Z7055 u71 71) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3203,Z4320⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4648,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1429 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2594,Z3446⟩,⟨⟨Z679,Z5022,Z679,Z679⟩,⟨(R u91 Z1598 91),(R (R (R (R Z6735 u4 4) u68 68) u71 71) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2806,Z3784⟩,⟨⟨Z932,Z5174,Z932,Z932⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R (R (R Z6852 u4 4) u35 35) u52 52) u68 68),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4142⟩,⟨⟨Z1206,Z5526,Z1206,Z1206⟩,⟨Z2358,(R Z7175 u85 85),Z2358,Z2358⟩,Z3258,Z4374⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4700,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1505,(R (R Z6009 u4 4) u68 68),Z1505,Z1505⟩,Z2677,Z3525⟩,⟨⟨(R u80 Z710 80),Z5061,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R Z6759 u4 4) u68 68),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2861,Z3840⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5245,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R Z2220 u108 108),(R (R Z6883 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z3118 57),Z4182⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z5618,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2398,(R (R Z7320 u85 85) u88 88),Z2398,Z2398⟩,Z3276,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1382 91),Z5748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z7575 u85 85) u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3302⟩,⟨⟨(R u27 Z518 27),Z4918,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1540,(R (R Z6122 u71 71) u88 88),Z1540,Z1540⟩,(R u101 Z2738 101),Z3595⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5109,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1899 101),(R (R (R Z6802 u4 4) u52 52) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2939 121),Z4050⟩,⟨⟨Z1105,Z5383,Z1105,Z1105⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6971 u70 70) u88 88),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3182,Z4260⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1400 27),Z5850,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2563 u52 52),Z3375⟩,⟨⟨Z640,Z4984,Z640,Z640⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6719 u4 4) u68 68) u70 70) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2792,Z3663⟩,⟨⟨Z883,Z5136,Z883,Z883⟩,⟨(R u101 Z1998 101),(R (R (R Z6826 u4 4) u68 68) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2975 121),Z4108⟩,⟨⟨Z1152,Z5460,Z1152,Z1152⟩,⟨(R u101 Z2322 101),(R Z7066 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3207,Z4328⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4662,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1469,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1469,Z1469⟩,Z2621,Z3460⟩,⟨⟨Z689,Z5029,Z689,Z689⟩,⟨Z1621,(R (R (R Z6742 u4 4) u68 68) u71 71),Z1621,Z1621⟩,Z2830,Z3792⟩,⟨⟨(R u27 Z941 27),Z5181,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2150,(R (R Z6869 u4 4) u68 68),Z2150,Z2150⟩,(R u121 (R u91 Z3041 91) 121),Z4154⟩,⟨⟨Z1214,Z5552,Z1214,Z1214⟩,⟨Z2371,Z7182,Z2371,Z2371⟩,Z3264,Z4388⟩⟩,⟨⟨⟨Z471,Z4714,Z471,Z471⟩,⟨Z1510,(R (R (R Z6015 u4 4) u52 52) u68 68),Z1510,Z1510⟩,Z2684,Z3550⟩,⟨⟨Z724,Z5071,Z724,Z724⟩,⟨(R Z1814 u100 100),(R (R Z6765 u4 4) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2881 u52 52),Z3859⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5255,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6911 u70 70),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z3137 121),Z4198⟩,⟨⟨Z1330,Z5644,Z1330,Z1330⟩,⟨Z2415,(R Z7338 u88 88),Z2415,Z2415⟩,Z3280,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1387 91),Z5752,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u80 Z2477 80),(R Z7638 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3309⟩,⟨⟨(R u91 Z544 91),Z4930,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1545,(R (R Z6402 u85 85) u88 88),Z1545,Z1545⟩,Z2758,Z3613⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5115,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1904 101),(R (R (R Z6807 u4 4) u68 68) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2945 121),Z4062⟩,⟨⟨Z1110,Z5409,Z1110,Z1110⟩,⟨(R u37 Z2278 37),(R (R Z6980 u70 70) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3192,Z4288⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1404 27),Z5870,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2578,Z3382⟩,⟨⟨Z666,Z4993,Z666,Z666⟩,⟨(R u91 Z1584 91),(R (R (R Z6726 u4 4) u68 68) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2796,Z3706⟩,⟨⟨Z901,Z5144,Z901,Z901⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z6833 u4 4) u68 68),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,(R u121 Z2979 121),Z4116⟩,⟨⟨Z1160,Z5493,Z1160,Z1160⟩,⟨Z2342,(R (R Z7105 u71 71) u85 85),Z2342,Z2342⟩,Z3219,Z4348⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4668,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1495 u85 85),(R (R (R Z5982 u4 4) u68 68) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2632,Z3495⟩,⟨⟨(R Z695 u16 16),Z5040,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1631 u16 16),(R (R (R Z6746 u4 4) u68 68) u71 71),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2839,Z3814⟩,⟨⟨(R u91 Z971 91),Z5190,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2166 u108 108),(R (R Z6873 u4 4) u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R Z3099 u108 108),Z4164⟩,⟨⟨(R Z1224 u8 8),Z5578,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2378,(R Z7221 u85 85),Z2378,Z2378⟩,Z3268,Z4406⟩⟩,⟨⟨⟨Z481,Z4724,Z481,Z481⟩,⟨Z1516,(R (R Z6019 u4 4) u68 68),Z1516,Z1516⟩,(R Z2694 u100 100),Z3566⟩,⟨⟨(R Z745 u16 16),Z5079,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u37 Z1885 37),(R (R (R Z6770 u4 4) u35 35) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u104 Z2893 104),Z3864⟩,⟨⟨Z1065,Z5295,Z1065,Z1065⟩,⟨(R u44 Z2229 44),(R Z6921 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3144 121),Z4220⟩,⟨⟨Z1350,Z5675,Z1350,Z1350⟩,⟨Z2429,(R Z7384 u52 52),Z2429,Z2429⟩,Z3284,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4544,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1391 91),Z5799,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2499 57),(R Z7782 u35 35),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3315⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨Z1550,(R (R Z6478 u52 52) u88 88),Z1550,Z1550⟩,(R Z2776 u38 38),Z3619⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5121,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z6814 u4 4) u52 52) u68 68) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2950 57),Z4076⟩,⟨⟨Z1139,Z5429,Z1139,Z1139⟩,⟨(R u37 Z2291 37),(R Z7037 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3199,Z4304⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4636,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1424 91),(R (R (R Z5957 u4 4) u68 68) u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2590 u98 98),Z3415⟩,⟨⟨Z671,Z4997,Z671,Z671⟩,⟨(R u91 Z1591 91),(R (R (R Z6730 u4 4) u68 68) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2802,Z3756⟩,⟨⟨Z924,Z5163,Z924,Z924⟩,⟨(R u121 Z2096 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2998,Z4134⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5514,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R Z2351 u38 38),(R (R Z7116 u71 71) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3241,Z4364⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4680,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1500,(R (R (R Z5995 u4 4) u35 35) u68 68),Z1500,Z1500⟩,Z2642,Z3515⟩,⟨⟨Z703,Z5048,Z703,Z703⟩,⟨(R Z1654 u88 88),(R (R (R Z6752 u4 4) u68 68) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2853,Z3823⟩,⟨⟨Z989,Z5235,Z989,Z989⟩,⟨Z2170,(R (R (R Z6878 u4 4) u52 52) u68 68),Z2170,Z2170⟩,Z3105,Z4174⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5591,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2382,(R Z7259 u35 35),Z2382,Z2382⟩,Z3272,Z4416⟩⟩,⟨⟨⟨Z501,Z4904,Z501,Z501⟩,⟨Z1524,(R (R Z6024 u4 4) u68 68),Z1524,Z1524⟩,(R Z2699 u100 100),Z3572⟩,⟨⟨(R u80 Z753 80),Z5084,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1891 101),(R (R Z6776 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u104 Z2902 104),Z3874⟩,⟨⟨Z1096,Z5305,Z1096,Z1096⟩,⟨(R u44 Z2233 44),(R Z6931 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3158,Z4232⟩,⟨⟨Z1357,Z5695,Z1357,Z1357⟩,⟨Z2435,(R Z7495 u85 85),Z2435,Z2435⟩,Z3292,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1379 91),Z5724,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u104 Z2463 104),(R Z7513 u35 35),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3299⟩,⟨⟨Z508,Z4914,Z508,Z508⟩,⟨Z1537,(R (R Z6086 u52 52) u70 70),Z1537,Z1537⟩,(R u101 Z2729 101),Z3579⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5103,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1896 101),(R (R (R Z6797 u4 4) u35 35) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),Z3881⟩,⟨⟨Z1102,Z5349,Z1102,Z1102⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R (R Z6959 u70 70) u85 85) u88 88),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3178,Z4254⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1397 27),Z5820,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u34 Z2547 34),Z3341⟩,⟨⟨Z618,Z4967,Z618,Z618⟩,⟨(R u27 Z1559 27),(R (R (R Z6715 u4 4) u68 68) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2784,Z3639⟩,⟨⟨(R u1 Z836 1),Z5129,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z6823 u4 4) u68 68) u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z2956 57),Z4094⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5447,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z2316 101),(R (R Z7056 u71 71) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3204,Z4322⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4652,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1430 91),(R (R Z5973 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2616 u52 52),Z3447⟩,⟨⟨Z680,Z5025,Z680,Z680⟩,⟨Z1606,(R (R (R (R Z6736 u4 4) u68 68) u71 71) u88 88),Z1606,Z1606⟩,Z2811,Z3786⟩,⟨⟨Z933,Z5175,Z933,Z933⟩,⟨(R u44 Z2130 44),(R (R (R Z6853 u4 4) u35 35) u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4144⟩,⟨⟨Z1208,Z5529,Z1208,Z1208⟩,⟨Z2367,(R Z7176 u88 88),Z2367,Z2367⟩,Z3259,Z4376⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4704,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1506,(R (R Z6011 u4 4) u68 68),Z1506,Z1506⟩,Z2678,Z3545⟩,⟨⟨(R u80 Z713 80),Z5066,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6760 u4 4) u52 52) u68 68),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2863,Z3841⟩,⟨⟨Z1019,Z5249,Z1019,Z1019⟩,⟨(R Z2221 u108 108),(R Z6901 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3123 57),Z4184⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5633,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,(R Z7326 u85 85),Z2401,Z2401⟩,Z3277,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4526,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1383 91),Z5749,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u80 Z2471 80),(R (R Z7576 u85 85) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3303⟩,⟨⟨(R u27 Z522 27),Z4921,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1541,(R Z6162 u71 71),Z1541,Z1541⟩,(R u101 Z2740 101),Z3596⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5110,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1901 101),(R (R Z6803 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2940 121),Z4052⟩,⟨⟨Z1107,Z5398,Z1107,Z1107⟩,⟨(R u44 Z2242 44),(R (R Z6976 u70 70) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3183,Z4264⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4608,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u27 Z1401 27),Z5854,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2568,Z3376⟩,⟨⟨Z643,Z4985,Z643,Z643⟩,⟨(R u27 Z1570 27),(R (R (R Z6720 u4 4) u68 68) u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2793,Z3666⟩,⟨⟨Z894,Z5137,Z894,Z894⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R (R Z6827 u4 4) u68 68) u88 88),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,(R u121 Z2976 121),Z4110⟩,⟨⟨Z1154,Z5462,Z1154,Z1154⟩,⟨Z2325,(R Z7067 u71 71),Z2325,Z2325⟩,Z3208,Z4336⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4664,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1470,(R (R (R Z5979 u4 4) u68 68) u85 85),Z1470,Z1470⟩,Z2623,Z3463⟩,⟨⟨Z690,Z5033,Z690,Z690⟩,⟨(R Z1627 u16 16),(R (R (R Z6743 u4 4) u68 68) u71 71),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2831,Z3810⟩,⟨⟨(R u27 Z945 27),Z5184,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2162,(R (R (R Z6870 u4 4) u52 52) u68 68),Z2162,Z2162⟩,(R Z3074 u52 52),Z4156⟩,⟨⟨Z1216,Z5555,Z1216,Z1216⟩,⟨Z2374,(R Z7184 u52 52),Z2374,Z2374⟩,Z3265,Z4394⟩⟩,⟨⟨⟨Z472,Z4716,Z472,Z472⟩,⟨Z1511,(R (R (R Z6016 u4 4) u52 52) u68 68),Z1511,Z1511⟩,Z2686,Z3551⟩,⟨⟨Z738,Z5074,Z738,Z738⟩,⟨(R u37 Z1879 37),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2886,Z3860⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5278,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z6913 u52 52) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3138 121),Z4200⟩,⟨⟨Z1331,Z5650,Z1331,Z1331⟩,⟨Z2418,(R (R Z7339 u52 52) u88 88),Z2418,Z2418⟩,Z3281,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1388 91),Z5789,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z7673 u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3311⟩,⟨⟨(R u91 Z548 91),Z4931,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1546,(R (R Z6434 u52 52) u85 85),Z1546,Z1546⟩,Z2764,Z3614⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5116,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R (R (R Z6809 u4 4) u35 35) u68 68) u85 85),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,Z2946,Z4064⟩,⟨⟨Z1111,Z5420,Z1111,Z1111⟩,⟨(R u37 Z2281 37),(R (R Z6983 u35 35) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3193,Z4292⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z4620,(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u91 Z1421 91),Z5871,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2580,Z3384⟩,⟨⟨Z668,Z4994,Z668,Z668⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6727 u4 4) u52 52) u68 68) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2797,Z3746⟩,⟨⟨Z906,Z5146,Z906,Z906⟩,⟨(R u104 (R Z2058 u100 100) 104),(R (R Z6834 u4 4) u68 68),(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,(R u121 Z2980 121),Z4122⟩,⟨⟨Z1164,Z5503,Z1164,Z1164⟩,⟨Z2345,(R (R Z7106 u71 71) u85 85),Z2345,Z2345⟩,Z3233,Z4354⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4670,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1496,(R (R (R Z5984 u4 4) u68 68) u88 88),Z1496,Z1496⟩,Z2636,Z3508⟩,⟨⟨(R u80 Z698 80),Z5042,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z6747 u4 4) u68 68) u71 71),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2840,Z3816⟩,⟨⟨(R u91 Z977 91),Z5201,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6874 u4 4) u52 52) u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3100,Z4168⟩,⟨⟨(R Z1225 u8 8),Z5579,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2379,(R Z7232 u88 88),Z2379,Z2379⟩,Z3269,Z4408⟩⟩,⟨⟨⟨Z484,Z4728,Z484,Z484⟩,⟨Z1518,(R (R Z6021 u4 4) u68 68),Z1518,Z1518⟩,(R Z2696 u100 100),Z3568⟩,⟨⟨(R Z747 u16 16),Z5081,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6773 u4 4) u68 68),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2896,Z3866⟩,⟨⟨Z1066,Z5296,Z1066,Z1066⟩,⟨(R u44 Z2230 44),(R Z6926 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3149 121),Z4224⟩,⟨⟨Z1352,Z5687,Z1352,Z1352⟩,⟨Z2430,Z7390,Z2430,Z2430⟩,Z3286,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1393 91),Z5800,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),(R Z7788 u35 35),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3316⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4940,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨Z1551,(R Z6482 u88 88),Z1551,Z1551⟩,(R Z2777 u38 38),Z3620⟩,⟨⟨(R u80 Z822 80),Z5122,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1973 37),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2951 57),Z4080⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5431,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R Z7042 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3200,Z4308⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4638,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z5958 u4 4) u68 68) u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2591 u98 98),Z3437⟩,⟨⟨Z676,Z4999,Z676,Z676⟩,⟨(R u91 Z1592 91),(R (R (R Z6731 u4 4) u68 68) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2803,Z3757⟩,⟨⟨Z927,Z5166,Z927,Z927⟩,⟨(R u121 Z2102 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4136⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5516,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R Z2353 u38 38),(R (R Z7124 u52 52) u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245,Z4368⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4684,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1501,(R (R Z6005 u4 4) u68 68),Z1501,Z1501⟩,Z2644,Z3517⟩,⟨⟨Z704,Z5049,Z704,Z704⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6753 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2855,Z3824⟩,⟨⟨Z990,Z5240,Z990,Z990⟩,⟨Z2207,(R (R (R Z6879 u4 4) u52 52) u68 68),Z2207,Z2207⟩,(R u57 Z3110 57),Z4176⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z5595,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2388,Z7282,Z2388,Z2388⟩,Z3273,Z4424⟩⟩,⟨⟨⟨Z504,Z4905,Z504,Z504⟩,⟨Z1527,(R (R Z6026 u4 4) u68 68),Z1527,Z1527⟩,Z2700,Z3574⟩,⟨⟨(R u80 Z754 80),Z5085,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1892 101),(R (R Z6777 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2915 57),Z3875⟩,⟨⟨Z1097,Z5327,Z1097,Z1097⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6946 u70 70) u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3170,Z4240⟩,⟨⟨(R u27 Z1371 27),Z5699,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2436 44),(R Z7498 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3293,Z4498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17883 ok17883)
