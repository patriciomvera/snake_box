import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s29555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1044938478380875808) (lf 57349)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 806241099718197260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9298226494919463764140) (lf 84671790792716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 147337511018506) (lf 3244397) (lf 999920069864292394) (lf 147337511018506)) (node (lf 34637904994319) (lf 139653278580836) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241820693) (lf 1153009474127421472) (lf 6241820693) (lf 6241820693)) (node (lf 2007219) (lf 6936642382528994508814) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635262088) (lf 15436636262) (lf 1062977070307311710) (lf 828750302635262088)) (node (lf 6936804533563976614036) (lf 8412580083304722071596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701855) (lf 127558114238556) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 9445723835731228196878) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140077751713934) (lf 1135014320964337722) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658630518499585720364) (lf 9298276011418640646208) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1892455) (lf 10738532384) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 8117288053041151606810) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597575) (lf 3424567) (lf 792723697592254500) (lf 1597575)) (node (lf 32438747504683) (lf 98967723868206) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925325) (lf 9529876494) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 6493992581253686394892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 3506547) (lf 122057602613296) (lf 1543675923)) (node (lf 1071961176731410574) (lf 8855392002071987912728) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967255) (lf 417834) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 8781343811501069385742) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684845205) (lf 1008889888743620632) (lf 12684845205) (lf 12684845205)) (node (lf 1564823) (lf 9298239971626505338924) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 846753704886894604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224522429) (lf 6936696429023057936404) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12953329817) (lf 1026937276360065108) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472877) (lf 9372026969911710318676) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789388457) (lf 122054918258730) (lf 132506789388457) (lf 132506789388457)) (node (lf 141303419248833) (lf 1071941381091835930) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 122056797306916) (lf 11074084997)) (node (lf 59927477723179) (lf 138550545711156) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738445) (lf 990890334245060628) (lf 14832738445) (lf 14832738445)) (node (lf 70926084186161) (lf 96766418878476) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268876933) (lf 3359103) (lf 120958896275516) (lf 10268876933)) (node (lf 97318524526761) (lf 7896161313535881281566) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 127555362750512) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 8191093037137563779086) (lf 991351) (lf 991351))) (node (node (lf 990879889287708812) (lf 954870334661230632) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8120639513) (lf 8265096203806836424750) (lf 8120639513) (lf 8120639513)) (node (lf 17248821471) (lf 990869992474640398) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 127553281277972) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 78074452795406) (lf 12953575611) (lf 12953575611)) (node (lf 8255266859) (lf 14765064284) (lf 8255266859) (lf 8255266859)) (node (lf 3326221) (lf 8707854079378573721626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 83572078723204) (lf 3277149) (lf 11811553322) (lf 83572078723204)) (node (lf 130304812916909) (lf 139650862661696) (lf 130304812916909) (lf 130304812916909)) (node (lf 131956429406412) (lf 738678303241830432) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175177905) (lf 8781641047976964751372) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642899) (lf 11678081070) (lf 130856782774366) (lf 14429642899)) (node (lf 483379) (lf 8265096200508301541416) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 16577691740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8707655914397899292686) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 1026927929101942830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001528610971) (lf 9150449853951027707962) (lf 138001528610971) (lf 138001528610971)) (node (lf 7852630117) (lf 1071938084302340116) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743073) (lf 130851816718356) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11745435815) (lf 94568200896536) (lf 11745435815) (lf 11745435815)) (node (lf 35737953509409) (lf 122054918258739) (lf 35737953509409) (lf 35737953509409)) (node (lf 13429788191944845590572) (lf 130857454076014) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293467) (lf 8191093047033168429088) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286727) (lf 3326251) (lf 129753110380576) (lf 286727)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728707) (lf 1062947927746248716) (lf 1728707) (lf 1728707)) (node (lf 62129856897071) (lf 8781343810401557757964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 43433863667727) (lf 3162479) (lf 1153042459476590634) (lf 43433863667727)) (node (lf 61026049810447) (lf 138554572243056) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364884) (lf 806241101328810020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023603) (lf 1044916486940033038) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033136959498) (lf 16644595832) (lf 9445804952201567518828) (lf 10404368998033136959498)) (node (lf 516147) (lf 7896161321232462676012) (lf 516147) (lf 516147)) (node (lf 105785658228184424664186910) (lf 129757942800492) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 114852675792889672658419804) (lf 9445732842930482954254) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293663) (lf 963877535526600768) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900734477227950124) (lf 8412679184486756958292) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 131407277777063) (lf 792723703497883684) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904033) (lf 6493992588950267789338) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597587) (lf 3391803) (lf 127554355019812) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 123156980039726) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925327) (lf 127555362471950) (lf 1925327) (lf 1925327)) (node (lf 140203773452463) (lf 1044925282898968588) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 3424633) (lf 140749300564016) (lf 10134659219)) (node (lf 26941189365801) (lf 9150548914451132366872) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885273) (lf 15570722858) (lf 8120885273) (lf 8120885273)) (node (lf 7852564533) (lf 6936696425724523053070) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607387) (lf 1116976279800709144) (lf 14832607387) (lf 14832607387)) (node (lf 2023575) (lf 7084360467899201519662) (lf 2023575) (lf 2023575)) (node (lf 6510338141) (lf 127552745177100) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 8707583860102396117012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079192) (lf 1135023667417153620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16980091061) (lf 9150666042126304673878) (lf 16980091061) (lf 16980091061)) (node (lf 9150666052579048063144) (lf 140746616209450) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 9482770504547611443392) (lf 1044931880908357658) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1105927) (lf 3293509) (lf 140748495257636) (lf 1105927)) (node (lf 59926672416805) (lf 125356808634426) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 1153002877058211860) (lf 6375989263) (lf 6375989263)) (node (lf 132507192107185) (lf 8707655913298387664908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925125) (lf 3473791) (lf 130854501072956) (lf 12147925125)) (node (lf 132503030849705) (lf 7084333443002902364200) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869851) (lf 1153018270221000752) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 846754799298101262) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 9371972905825460846638) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 1071934785767456782) (lf 15101304993) (lf 15101304993)) (node (lf 9445881521099734106302) (lf 8117360107336654782484) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 1080989267981631588) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 90169080700964) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 15973023854) (lf 16040943843) (lf 16040943843)) (node (lf 3293455) (lf 8707863086577828479002) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92369178402948) (lf 3211615) (lf 1062946276330831914) (lf 92369178402948)) (node (lf 130303739076749) (lf 131955623329876) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 846764694902824992) (lf 14698602707) (lf 14698602707)) (node (lf 17248952497) (lf 9445732841830971326476) (lf 17248952497) (lf 17248952497))) (node (node (lf 1253401) (lf 12483387450) (lf 17181769856) (lf 1253401)) (node (lf 1532083) (lf 7822203208151649861676) (lf 1532083) (lf 1532083)) (node (lf 1567305453124927572) (lf 1900723) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8523833403) (lf 1044938477172916238) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326799) (lf 954870335466537012) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004372998078618) (lf 8265096213702441074752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132963) (lf 792718205939744794) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 8707854076080038838292) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515811) (lf 123155503644696) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 15570370679) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507057873069) (lf 1153052355618406510) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178785) (lf 10737762336) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 8707854082677108604960) (lf 1106053)) (node (lf 128104447385737) (lf 102266124582956) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 693632411363393550) (lf 745551) (lf 745551)) (node (lf 110621361578709332567834702) (lf 6493974566855176880140) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961593105864873598986) (lf 3342703) (lf 129757942218794) (lf 9961593105864873598986)) (node (lf 105015240155279) (lf 139654889193596) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 16577232932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 6051225688587089690638) (lf 1859795) (lf 1859795))) (node (node (lf 12550660251) (lf 17047249022) (lf 12550660251) (lf 12550660251)) (node (lf 1564857) (lf 9150539918246993887276) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 1071986465699643500) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 8781713106670514438158) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207516225560) (lf 1080971125838446656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559227) (lf 8412724220483030745172) (lf 12953559227) (lf 12953559227)) (node (lf 1108016365787996326) (lf 999889286357303332) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141304224751841) (lf 8191093043734633545754) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 96768029491236) (lf 1409392645)) (node (lf 26941055131685) (lf 136351119769646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925339) (lf 1152999578523328526) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 846753699786473484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 3187075) (lf 8781641067768174051376) (lf 1220629)) (node (lf 62126769446959) (lf 7084306415907579953182) (lf 62126769446959) (lf 62126769446959)) (node (lf 991317) (lf 140754065293354) (lf 991317) (lf 991317)) (node (lf 16712114389) (lf 8707583856803861233678) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684894349) (lf 864777999202385950) (lf 12684894349) (lf 12684894349)) (node (lf 3825639465) (lf 7084387489496965791790) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 666610819303374862) (lf 6510338081) (lf 6510338081)) (node (lf 9335178535360133824700) (lf 8117306064141126238228) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 1080981571400237142) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 9372081028500401651824) (lf 4362592315) (lf 4362592315)) (node (lf 1117024664621449384) (lf 127555161096240) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3318163) (lf 8781496940485470027802) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 8781641061171104284708) (lf 10134560903)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695887) (lf 846761396367941658) (lf 1695887) (lf 1695887)) (node (lf 17248952559) (lf 120955675049996) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080579607) (lf 10201686040) (lf 1071984267280367676) (lf 2080579607)) (node (lf 132504104607917) (lf 7084360464600666636328) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967087323) (lf 990895280101228604) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 127552878624782) (lf 2039929) (lf 2039929))) (node (node (lf 18144022421519) (lf 878307491996762156) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 7084387492795500675124) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 81372987605012) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8781442893991406600212) (lf 2105473) (lf 2105473))) (node (node (lf 8412526037914533249156) (lf 1135033563021803622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9127780394) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478821) (lf 1062970467466182748) (lf 68726792478821) (lf 68726792478821)) (node (lf 3227925) (lf 8781713113267584204826) (lf 3227925) (lf 3227925)))) (node (node (node (lf 221195) (lf 3391845) (lf 127555965780010) (lf 221195)) (node (lf 1062946280693858444) (lf 131956428636256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 12013797408) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 8781713105571002810380) (lf 958515) (lf 958515))) (node (node (lf 88520954929289) (lf 14228217940) (lf 1044957174105358428) (lf 88520954929289)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101305051) (lf 16577822828) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 15570419726) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076303) (lf 1026927929504596020) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 9371900858127027437632) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705812644005) (lf 999883788799164442) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089889) (lf 8707863083279293595668) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 130853897306222) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091597) (lf 6493920523659648335884) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326241) (lf 1153009474127347744) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8781650066171335786528) (lf 1597573)) (node (lf 128105521160329) (lf 131952938975276) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246157188972554) (lf 98415820488718) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 110621361578709332299202606) (lf 1044923083875680268) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 927837190347636870) (lf 3482023) (lf 103365904662576) (lf 927837190347636870)) (node (lf 131404458745999) (lf 8264916047727113371672) (lf 131404458745999) (lf 131404458745999)) (node (lf 712789) (lf 1062947929356861476) (lf 712789) (lf 712789)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 10805797005) (lf 878297595049787416) (lf 10805797005) (lf 10805797005)) (node (lf 1564851) (lf 9150593961442522431532) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 720652915320291340) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 8707556838504631844884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100813471) (lf 1144021520621748288) (lf 15100813471) (lf 15100813471)) (node (lf 16980091067) (lf 9371954912317672259668) (lf 16980091067) (lf 16980091067)) (node (lf 136905372803303) (lf 96766150443050) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224555201) (lf 10335109146) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 172037) (lf 3408193) (lf 103365099356196) (lf 172037)) (node (lf 33538124898341) (lf 105565196386356) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810637) (lf 81367283351572) (lf 1810637) (lf 1810637)) (node (lf 1974385) (lf 127552744407052) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284720658) (lf 3416479) (lf 9445732861622180626480) (lf 10182981059645284720658)) (node (lf 62126769446953) (lf 7084333437505344225310) (lf 62126769446953) (lf 62126769446953)) (node (lf 794649) (lf 16577331248) (lf 794649) (lf 794649)) (node (lf 16980549813) (lf 6493992582353198022670) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832279693) (lf 1080971123556745246) (lf 14832279693) (lf 14832279693)) (node (lf 4362543129) (lf 8412580084404233699374) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 78074452721678) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747998) (lf 846758097832984596) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528357437477) (lf 1026943873429831776) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 16576307242) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 990895281242079292) (lf 7449960547) (lf 7449960547)) (node (lf 3195149) (lf 129752707727386) (lf 3195149) (lf 3195149)))) (node (node (node (lf 747680011046158471) (lf 3227993) (lf 9445732855025110859812) (lf 747680011046158471)) (node (lf 103915728511141) (lf 126456722931776) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079629) (lf 127553684004890) (lf 16175079629) (lf 16175079629)) (node (lf 16175177961) (lf 130851279847436) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671562903) (lf 11275427880) (lf 130856648556636) (lf 10671562903)) (node (lf 1080969475564880040) (lf 9150449844055423057960) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070931) (lf 1071960077420576828) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 96766553096206) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636696870927) (lf 1144021519279570988) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064422427) (lf 9298023803242437673012) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772442787) (lf 990873291009523732) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 120956211920916) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3154452519) (lf 1144050654123114616) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583857) (lf 1466504) (lf 70922862583857) (lf 70922862583857)) (node (lf 68726792429613) (lf 1062971566977810526) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162395) (lf 6493992592248802672672) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1269899) (lf 3457383) (lf 1900586) (lf 1269899)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 127554086658080) (lf 6241820693) (lf 6241820693)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 101715631349897) (lf 15033524320) (lf 1071984269427851356) (lf 101715631349897)) (node (lf 93091568007182266614972436) (lf 7084387488397454164012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16980353237) (lf 17181335680) (lf 16980353237) (lf 16980353237)) (node (lf 16846250171) (lf 8191345238716696985614) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 1008908580441292858) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977645) (lf 9150593972437638709312) (lf 35738221977645) (lf 35738221977645)) (node (lf 1062977070778040484) (lf 1153006176130039834) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 116061638510497148122693696) (lf 1153049057888829460) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1333096278779019300) (lf 136350046027806) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 106115288670369) (lf 1112477078286237708) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298240007368016167116) (lf 8781316788803793485836) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408169) (lf 8707655924293503942688) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 120957017227296) (lf 155653)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 12013633548) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9298240007367613317292) (lf 8191048000041778364428) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1206988890263601156) (lf 3260781) (lf 127558113525802) (lf 1206988890263601156)) (node (lf 61026184060943) (lf 138553901154406) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 1153057305031344160) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 81373390077966) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 16107266160) (lf 8781713150650979549278) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8855301941074556616748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451359) (lf 1062970470351863900) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492541) (lf 1044957168870866958) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919687724) (lf 9372062987713613070400) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13208400242012121219110) (lf 990879888079290400) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304358969585) (lf 8191075029336124031002) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1204363) (lf 3473719) (lf 11006197796) (lf 1204363)) (node (lf 58827831894059) (lf 102266258800686) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679499) (lf 12013649934) (lf 1679499) (lf 1679499)) (node (lf 140203907735759) (lf 90169349013516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 3252619) (lf 15570698288) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 9298113859841822457880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272537) (lf 1466410) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 9445426598155821203470) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832328853) (lf 1008913529116033048) (lf 14832328853) (lf 14832328853)) (node (lf 2023615) (lf 9372026947921477763116) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 9396355084) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 87970862596116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100813465) (lf 1035944475614822484) (lf 15100813465) (lf 15100813465)) (node (lf 16980123837) (lf 9372081013107238862932) (lf 16980123837) (lf 16980123837)) (node (lf 136904835899561) (lf 15570370602) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482770506747171700928) (lf 96767358402586) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 15570599972) (lf 10000375941)) (node (lf 59926403964941) (lf 139650057355316) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 1112510064172433428) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723052) (lf 8117360102938608271372) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12147957909) (lf 3383707) (lf 122058407919676) (lf 12147957909)) (node (lf 106114751783085) (lf 8265096195010743402526) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 1062947930162167856) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8781388847497343172622) (lf 1040503) (lf 1040503))) (node (node (lf 990895282853200020) (lf 1008898684836642856) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953526453) (lf 9150539919346505515054) (lf 12953526453) (lf 12953526453)) (node (lf 15101321377) (lf 999877191729397774) (lf 15101321377) (lf 15101321377)) (node (lf 141304358756543) (lf 1062930883167993876) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552483) (lf 1144037459983581280) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 98415821258766) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 14899282014) (lf 16040960235) (lf 16040960235)) (node (lf 3162383) (lf 8781641055673546145818) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92368171745412) (lf 3293533) (lf 990888681219162154) (lf 92368171745412)) (node (lf 130304007577741) (lf 117661971955796) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962574) (lf 1112479278651703328) (lf 16107962574) (lf 16107962574)) (node (lf 17248952553) (lf 9445723834631716569100) (lf 17248952553) (lf 17248952553))) (node (node (lf 10671546503) (lf 13087653934) (lf 140752387571806) (lf 10671546503)) (node (lf 417827) (lf 8265105207707556298792) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 14898937907) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 8781442890692871716878) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 1035935128356700206) (lf 88521357615247) (lf 88521357615247)) (node (lf 855787295844221082) (lf 9298023806540972556346) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693605) (lf 1153002877595156500) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743041) (lf 140747421515796) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11342766215) (lf 95667712540696) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 122054918463582) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788193594314358828) (lf 140753058726016) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326235) (lf 1044925284241145888) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 130852622024736) (lf 155659)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (node (lf 1859779) (lf 1071955127001006092) (lf 1859779) (lf 1859779)) (node (lf 69826572574767) (lf 9445426597056309575692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448981879698046982) (lf 3211631) (lf 127558247759914) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 139654083887216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184283796) (lf 846766893926080548) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056419) (lf 8707529813608332689422) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501148682) (lf 16912572540) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 417815) (lf 8265096202707324796972) (lf 417815) (lf 417815)) (node (lf 105785658228184424664121374) (lf 130857454428270) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 1062977064938602510) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 1008911878976176192) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900736126696718380) (lf 9150548947436481200212) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1108016365787996386) (lf 846766899026427940) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304358904001) (lf 6936714446720102334490) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1062939679261016100) (lf 1597603)) (node (lf 90068884532266470469812234) (lf 125356003328046) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695883) (lf 1062947927880466446) (lf 1695883) (lf 1695883)) (node (lf 140203773255855) (lf 8707601870102859120652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10403094675) (lf 3449251) (lf 8191345257408394657840) (lf 10403094675)) (node (lf 35737416622125) (lf 9150593950447406153752) (lf 35737416622125) (lf 35737416622125)) (node (lf 794709) (lf 129754385449002) (lf 794709) (lf 794709)) (node (lf 7852433461) (lf 87970459942926) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805747853) (lf 1135014318682636312) (lf 10805747853) (lf 10805747853)) (node (lf 9076653869361316282518) (lf 7822230230848925761582) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 1062926487001071628) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 9445453623052120358932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1335331) (lf 1144030866671910996) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 9372063005305799114848) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110461608) (lf 11812274224) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 9482761497348356702400) (lf 9445525683944693301274) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 8191345250811324891172) (lf 1543626759)) (node (lf 33538393350157) (lf 131953878499386) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 738675004706947098) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363561) (lf 9445525676248111906828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295670933) (lf 3539327) (lf 140750105870396) (lf 14295670933)) (node (lf 132504104607919) (lf 9150368779262130241576) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087635) (lf 12617932860) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 9529802766) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454295) (lf 1135014319756378152) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526441) (lf 9150620984139798331438) (lf 12953526441) (lf 12953526441)) (node (lf 17248821409) (lf 1152999579060273166) (lf 17248821409) (lf 17248821409)) (node (lf 9445881521099733975230) (lf 8191147083631627206676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 1117018065000661092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 98417297653796) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 17180983424) (lf 16846282987) (lf 16846282987)) (node (lf 3326223) (lf 8781650062872800903194) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3318163) (lf 1153018270220419114) (lf 1138699)) (node (lf 130304812884109) (lf 138552693194836) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 846775146974248992) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 1062977064804384780) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797333) (lf 13087752250) (lf 130857722298476) (lf 2214797333)) (node (lf 1466531) (lf 8264925065921484406828) (lf 1466531) (lf 1466531)) (node (lf 1567320846489067610) (lf 1900663) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114833147) (lf 8781496933888400261134) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365609119) (lf 963877534721294388) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 8855392024062220468288) (lf 1548349) (lf 1548349)) (node (lf 130307497681061) (lf 846761401468289050) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 8781641052375011262484) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11745419399) (lf 131951596797976) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 16577790088) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127639781) (lf 78074720927756) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211553) (lf 990879885126090784) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 9445723845626832846880) (lf 1138821)) (node (lf 101716705222793) (lf 105564659515436) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 720654009127665678) (lf 876623) (lf 876623)) (node (lf 110621361578709332567834670) (lf 6936696424625011425292) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 81605370723245044522893318) (lf 3375473) (lf 130857453862954) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 6420241640352802766872) (lf 131404458762415) (lf 131404458762415)) (node (lf 135254360342678) (lf 990882084149420068) (lf 135254360342678) (lf 135254360342678)) (node (lf 1859763) (lf 693632410759413774) (lf 1859763) (lf 1859763))) (node (node (lf 14698143899) (lf 711652313336627224) (lf 14698143899) (lf 14698143899)) (node (lf 1515687) (lf 9371900847131911159852) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 639588122027474956) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 9445795893325266255886) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1297089473536073758) (lf 1116998270033264704) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 139101174472891) (lf 8855446078252865290324) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108016365720846502) (lf 1062939681140604964) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224751809) (lf 8781388854094412939290) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483134469) (lf 3326269) (lf 8117360116132747804708) (lf 2483134469)) (node (lf 33538393350187) (lf 138550143057966) (lf 33538393350187) (lf 33538393350187)) (node (lf 1794187) (lf 693635709898276884) (lf 1794187) (lf 1794187)) (node (lf 9372026984762365821102) (lf 9395585036) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801155093) (lf 3219847) (lf 9445723854422925869104) (lf 46732801155093)) (node (lf 35737416605737) (lf 8855193846986918133790) (lf 35737416605737) (lf 35737416605737)) (node (lf 696345) (lf 846773490995847216) (lf 696345) (lf 696345)) (node (lf 16712114357) (lf 8781370833098833657870) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832377997) (lf 963857191004717086) (lf 14832377997) (lf 14832377997)) (node (lf 3825639449) (lf 9150422825756193669166) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329633) (lf 693632417067646990) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 8191093040436098662420) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1017911383462019235) (lf 1117010364661170262) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592303) (lf 9372081032898448162936) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 1062946278210371632) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 120956614574106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 9445723847825856102436) (lf 11208302727)) (node (lf 59927477723173) (lf 116561118134336) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040845519) (lf 12013748250) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 122055186694156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838675991) (lf 13087473688) (lf 122060555403356) (lf 5838675991)) (node (lf 132504104607913) (lf 9297969753449839362088) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853203) (lf 999902477677985843) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 1062927584633110542) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636831121423) (lf 954870334929666092) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 792714907404861460) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 9445525680646158417940) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 96766150467632) (lf 17114325151) (lf 17114325151)) (node (lf 59930565189677) (lf 1071977666720940124) (lf 59930565189677) (lf 59930565189677)) (node (lf 3277077) (lf 9445795899922336022554) (lf 3277077) (lf 3277077)))) (node (node (node (lf 352267) (lf 3359079) (lf 1062952873400696874) (lf 352267)) (node (lf 1062952877965025420) (lf 136354475212896) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 696403) (lf 990879885126164512) (lf 696403) (lf 696403)) (node (lf 1007715) (lf 9445795892225754628108) (lf 1007715) (lf 1007715))) (node (node (lf 88520954912905) (lf 14228676692) (lf 8707863122861712195676) (lf 88520954912905)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139103322218709) (lf 15972810803) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 129751902421006) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218043535) (lf 1135014320561684532) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 8265105220901695832128) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079461) (lf 127553684701210) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 8781650059574266019860) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 26940786663461) (lf 116558836432926) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557105825) (lf 130851011485806) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227941) (lf 96767761055776) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1062977066146562080) (lf 1138823)) (node (lf 6789194545579406164104) (lf 136350985551916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695949) (lf 792711603165724686) (lf 1695949) (lf 1695949)) (node (lf 140203907735787) (lf 8707583855704349605900) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927837191354310794) (lf 3359091) (lf 8707709976285125509168) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 9150359763266782461976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120885333) (lf 96760446189610) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 8191048001141289992206) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684894363) (lf 864774700667502616) (lf 12684894363) (lf 12684894363)) (node (lf 1466535) (lf 8486529189186280128556) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 738667313829806092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719037) (lf 8781343814799604269076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 106113677910169) (lf 963886881576763476) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559221) (lf 9150611997831264501844) (lf 12953559221) (lf 12953559221)) (node (lf 132506789404841) (lf 103363220308010) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250849) (lf 990876586591207450) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 303109) (lf 3440961) (lf 1044938478649311268) (lf 303109)) (node (lf 24741897609229) (lf 126455917625396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1941709) (lf 792714901700608020) (lf 1941709) (lf 1941709)) (node (lf 70926084202605) (lf 1062926485121482764) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 1062977067220303920) (lf 10182981059645083369476)) (node (lf 11215908654132681343016) (lf 8855220868584682405918) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967193) (lf 990888681219186736) (lf 8120967193) (lf 8120967193)) (node (lf 16443547861) (lf 6936714440123032567822) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832607381) (lf 1116979578335592478) (lf 14832607381) (lf 14832607381)) (node (lf 8120705081) (lf 8486367060699206123566) (lf 8120705081) (lf 8120705081)) (node (lf 8657838113) (lf 792711608869978126) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634747966) (lf 9932455956) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 1035951072684589152) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 135802302988339) (lf 8523341883) (lf 8523341883)) (node (lf 8255299691) (lf 999902480496836668) (lf 8255299691) (lf 8255299691)) (node (lf 3244301) (lf 130852219371546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325703) (lf 3178845) (lf 1071984265669754916) (lf 92919001325703)) (node (lf 97318390243469) (lf 131954281152576) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406412) (lf 1071941381091909658) (lf 131956429406412) (lf 131956429406412)) (node (lf 132507057856689) (lf 140746884644876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893319) (lf 13087604776) (lf 140752253354076) (lf 10268893319)) (node (lf 1080969475564863656) (lf 9298023796645367906344) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846151899) (lf 14764703795) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8117360104038119899150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 67623924883483) (lf 9371810779537410097204) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 999880490264281108) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 122055723565076) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 1114231) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788193594314408036) (lf 1071978766232567902) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195163) (lf 6936714450018637217824) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155085) (lf 3539303) (lf 15838576682) (lf 1155085)) (node (lf 26941189349391) (lf 131956697071716) (lf 26941189349391) (lf 26941189349391)) (node (lf 958549) (lf 135805256597536) (lf 958549) (lf 958549)) (node (lf 2056437) (lf 6051198666989325418510) (lf 2056437) (lf 2056437))) (node (node (lf 720660063086346376) (lf 15033983072) (lf 1153049062720667740) (lf 720660063086346376)) (node (lf 103916265447573) (lf 8264979109117012951084) (lf 103916265447573) (lf 103916265447573)) (node (lf 9298167940976811344076) (lf 17180917879) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 1044956069359222798) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 9371981922920320254016) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099005867797004452) (lf 738678308946083872) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002361) (lf 8781713109969049321492) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1333096279248805926) (lf 138549069316126) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 141300197695665) (lf 806234502648332300) (lf 141300197695665) (lf 141300197695665)) (node (lf 9298240007368016167084) (lf 9445399575458545303564) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457321) (lf 9445525687243228184608) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 122056528871456) (lf 286725)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 16577036300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 1044919785340747788) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3309933) (lf 1062970465587003434) (lf 918828891447050372)) (node (lf 25841409253391) (lf 139653412798566) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960574963860) (lf 98417296883748) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023651) (lf 8117234003248553295886) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 16107724912) (lf 1071986469256413292) (lf 50031738740763)) (node (lf 9002857885867424759956) (lf 9150449846254446313516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 1112518865097424988) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 8707863079980758712334) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342749209) (lf 954870336271843392) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658900736126696767540) (lf 9372081002112122585152) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1612353544697692198) (lf 1062937482117349408) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 141304358969569) (lf 8707583863400931000346) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335435) (lf 3522871) (lf 990882084149346340) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 105564793733166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695939) (lf 990869989521514510) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 8117306059743079727116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570207763) (lf 3375481) (lf 129754184122416) (lf 5570207763)) (node (lf 1071961176664227982) (lf 8265105198911463276568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991319) (lf 120952453488682) (lf 991319) (lf 991319)) (node (lf 8389566549) (lf 6051252710184853962766) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684845197) (lf 1026927927625547800) (lf 12684845197) (lf 12684845197)) (node (lf 1368215) (lf 9372062976718496792620) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 990868892963012620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527037) (lf 8117288049742616723476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15101075617) (lf 1080980471888609364) (lf 15101075617) (lf 15101075617)) (node (lf 12685058221) (lf 9150593984532266614870) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803241) (lf 129751499767850) (lf 136905372803241) (lf 136905372803241)) (node (lf 9482770506747171569856) (lf 8117360110635189665818) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 129753378816036) (lf 11074117765)) (node (lf 33538393350181) (lf 105565599039546) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 999880487445356564) (lf 1695823) (lf 1695823)) (node (lf 1657395039200722992) (lf 8191147079233580695564) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 14295441557) (lf 3408255) (lf 15570796604) (lf 14295441557)) (node (lf 132503030849709) (lf 8855446048566051340318) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 1112519961656279088) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 9445471634152094990350) (lf 974951) (lf 974951))) (node (node (lf 990895282853200012) (lf 1008913530189774888) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416622761) (lf 8855446057362144362542) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 127552879394830) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 1071938082556952596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 81372987678740) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 1900680) (lf 15906726115) (lf 15906726115)) (node (lf 3211535) (lf 9445723842328297963546) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309476966532) (lf 3342685) (lf 999895880608120874) (lf 756688309476966532)) (node (lf 103915460010125) (lf 123159530176596) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107962572) (lf 135800423792672) (lf 16107962572) (lf 16107962572)) (node (lf 141303419314353) (lf 8707863078881247084556) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429708439) (lf 12080734260) (lf 15839592556) (lf 14429708439)) (node (lf 417811) (lf 6862972516317008347180) (lf 417811) (lf 417811)) (node (lf 68725987057749) (lf 14899634270) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 9445525677347623534606) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521357582479) (lf 1080971124630487086) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004373065261234) (lf 9371810782835944980538) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7852564517) (lf 738675010411200538) (lf 7852564517) (lf 7852564517)) (node (lf 70927023611969) (lf 8191345242015231868948) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503532199) (lf 105563317338136) (lf 15503532199) (lf 15503532199)) (node (lf 96716463925156082222497824) (lf 15570370611) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132507057873125) (lf 1071986462813962348) (lf 132507057873125) (lf 132507057873125)) (node (lf 3408159) (lf 9445471644047699640352) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 140748226822176) (lf 286739)) (node (lf 101716168319113) (lf 95669054717996) (lf 101716168319113) (lf 101716168319113)) (node (lf 827477) (lf 1153057303689166860) (lf 827477) (lf 827477)) (node (lf 69826438324327) (lf 6051252709085342334988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 1062971565098647594) (lf 9961593097067773902854)) (node (lf 97318524477583) (lf 138555109113976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 11006271524) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8781316789903305113614) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426299748362) (lf 16913031292) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 93696104730989123072213014) (lf 8412670155297269645356) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 135805659840622) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 1071984264193359886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297071879269629976) (lf 1008913531800387648) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115557187765) (lf 9298122900026426048596) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266394278) (lf 11006967844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358772929) (lf 90170288537626) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7158066364012550996100) (lf 3178813) (lf 1071946878649974820) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 126455514972206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794243) (lf 1071955127135223822) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017742) (lf 9445471633052583362572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 3473785) (lf 1044956071640924208) (lf 10403111059)) (node (lf 35737416622121) (lf 9150666008041444212760) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967253) (lf 130853897093162) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 8117288046444081840142) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684894357) (lf 1144021517937393688) (lf 12684894357) (lf 12684894357)) (node (lf 1515577) (lf 9150395804158429397038) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 1071933686255829004) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345000124) (lf 6493992585651732906004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2885984291) (lf 1008923973604081750) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401697964) (lf 9298276037806919712880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117020816129425576) (lf 990888684172312624) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162371) (lf 103364428267546) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 1044956070835617828) (lf 2617368583)) (node (lf 59927477755949) (lf 136351925076026) (lf 59927477755949) (lf 59927477755949)) (node (lf 1827023) (lf 84665818234906) (lf 1827023) (lf 1827023)) (node (lf 16175194345) (lf 103363488743436) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230218758660702340) (lf 3309953) (lf 8781641074365243818044) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 9297942731852075089960) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255168603) (lf 16577429564) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 990869989521440782) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 1144021519011135528) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 9298194936729743179822) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 693635715602530324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881518900173848766) (lf 1044931880505704468) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526040113757855906) (lf 1135032463510175844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 9127223338) (lf 17114325179) (lf 17114325179)) (node (lf 1126030764565946594) (lf 999920072682881116) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3178773) (lf 1062977065743908890) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3342687) (lf 12616957994) (lf 106507)) (node (lf 846773498580074636) (lf 139652204838996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1112492472791433248) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 1071984264059142156) (lf 1007733) (lf 1007733))) (node (node (lf 3825475609) (lf 12886040640) (lf 140753327095916) (lf 3825475609)) (node (lf 1466515) (lf 8412499018511429255212) (lf 1466515) (lf 1466515)) (node (lf 1567320846287716436) (lf 2023656) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 120955809267726) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421577519247) (lf 1008905281906409524) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 9150539929242110165056) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081112293) (lf 10335879194) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525313) (lf 9445723839029763080212) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503581351) (lf 138548666662936) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 129754385678444) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104396091621) (lf 8117206980551277395980) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244321) (lf 127554086584352) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1044957170078826528) (lf 1204357)) (node (lf 128105521225897) (lf 116559775957036) (lf 128105521225897) (lf 128105521225897)) (node (lf 647179) (lf 738668407637180430) (lf 647179) (lf 647179)) (node (lf 110620845065368920025317422) (lf 87970325725196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938911367) (lf 3441009) (lf 140753058660394) (lf 96217938911367)) (node (lf 131403519221903) (lf 7822194189957278826520) (lf 131403519221903) (lf 131403519221903)) (node (lf 135254830145686) (lf 999889283538378788) (lf 135254830145686) (lf 135254830145686)) (node (lf 1728691) (lf 6493947546356924235790) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 878294296514854936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515671) (lf 9150548925446248644652) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 666609719791747084) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 9445804900524521013262) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1297089473536073752) (lf 1135014321366990912) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12685107373) (lf 9150593983432754987092) (lf 12685107373) (lf 12685107373)) (node (lf 136904835916005) (lf 1071946880395362340) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304224686305) (lf 792718200034115610) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 106501) (lf 3350935) (lf 8191147092427720228900) (lf 106501)) (node (lf 26941055131661) (lf 139649654702126) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925259) (lf 738671706172063764) (lf 1925259) (lf 1925259)) (node (lf 9372026984762097385646) (lf 990868890009813004) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182836929063844724740) (lf 3375485) (lf 8707863098672456384560) (lf 10182836929063844724740)) (node (lf 62125695672361) (lf 7084324430306089467934) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120868889) (lf 11811577904) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 9445453619753585475598) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607393) (lf 1008893187278503966) (lf 14832607393) (lf 14832607393)) (node (lf 8120639541) (lf 9297996778346138517550) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 720654014831919118) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8707601874500905631764) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 135799215906830) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 1071953477465129008) (lf 7449976939) (lf 7449976939)) (node (lf 3383707) (lf 122056126218266) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3293515) (lf 8707863092075386617892) (lf 10134610055)) (node (lf 59926403915789) (lf 117660629778496) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 990876586591281178) (lf 14966972559) (lf 14966972559)) (node (lf 16175194289) (lf 15570403340) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838725143) (lf 10604339230) (lf 15571058780) (lf 5838725143)) (node (lf 864788446912544936) (lf 7084387486198430908456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 127555965780019) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 1071934784022069262) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52229017165839) (lf 1008900883859898412) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 8855301945472603127860) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 846758102933405716) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 8117414150532183326740) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526040113757855876) (lf 1144046259834699888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 103366106611772) (lf 1581121) (lf 1581121)) (node (lf 68727060930661) (lf 1153042460013756508) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293461) (lf 9445804907121590779930) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155211) (lf 3408231) (lf 14764703786) (lf 1155211)) (node (lf 1062952877763625100) (lf 138553498501216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241820755) (lf 990890335050367008) (lf 6241820755) (lf 6241820755)) (node (lf 1007667) (lf 9445804899425009385484) (lf 1007667) (lf 1007667))) (node (node (lf 101715631349909) (lf 14362435670) (lf 8781650099156684619868) (lf 101715631349909)) (node (lf 93091568025198314593337380) (lf 7822230229749414133804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101305045) (lf 15973376110) (lf 15101305045) (lf 15101305045)) (node (lf 17114816731) (lf 130851414065166) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592719) (lf 1144021519816441908) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 9150548936441364922432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611234) (lf 1062934183582466074) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 1062977065341255700) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 31339370061861) (lf 123155906297886) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728433) (lf 140749501956224) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127590605) (lf 8117234002149041668108) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309861) (lf 8117360113933724549152) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1153049058694135840) (lf 1204359)) (node (lf 8560118009301034123428) (lf 138550008840236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679555) (lf 846754799298174990) (lf 1679555) (lf 1679555)) (node (lf 132507192090799) (lf 9445453618654073847820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 9445579739234849751088) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 7822284261949826400280) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167513) (lf 98418102239274) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 1044919785474965518) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832378011) (lf 954870333587488792) (lf 14832378011) (lf 14832378011)) (node (lf 1466519) (lf 9150611975841031946284) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 76974941093900) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653533) (lf 6051252713483388846100) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863954585) (lf 1008922874092453972) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 9150666041026793046100) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835915945) (lf 1114154) (lf 136904835915945) (lf 136904835915945)) (node (lf 141303956250817) (lf 127553683931162) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 8707709969688055742500) (lf 9463472261)) (node (lf 59926403964965) (lf 131953475846196) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679501) (lf 9932529684) (lf 1679501) (lf 1679501)) (node (lf 62129856946225) (lf 1071933684510441484) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645284720644) (lf 3473789) (lf 9445795912016963928112) (lf 10182981059645284720644)) (node (lf 11216124826914795126824) (lf 7822284265248361283614) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 991257) (lf 1112510066051481648) (lf 991257) (lf 991257)) (node (lf 16443547829) (lf 90169483231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607373) (lf 1134993976845107230) (lf 14832607373) (lf 14832607373)) (node (lf 3825541145) (lf 8855301942174068244526) (lf 3825541145) (lf 3825541145)) (node (lf 15101321437) (lf 846754804398522382) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634616894) (lf 990873288056324116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 1080987068958376032) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 135805658841139) (lf 8523341871) (lf 8523341871)) (node (lf 7449960491) (lf 127555966402620) (lf 7449960491) (lf 7449960491)) (node (lf 3260685) (lf 140747824168986) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001325701) (lf 3195229) (lf 9445795905419894161444) (lf 92919001325701)) (node (lf 130304007577765) (lf 136352327729216) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034073292) (lf 1071955127940530202) (lf 15034073292) (lf 15034073292)) (node (lf 17248952557) (lf 8191345237617185357836) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429659287) (lf 11543863340) (lf 15571075166) (lf 14429659287)) (node (lf 1466419) (lf 9371810772940340330536) (lf 1466419) (lf 1466419)) (node (lf 14967070875) (lf 14765416540) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 8191147080333092323342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882882575) (lf 1008901983371526190) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665770) (lf 7896161325630509187124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693667) (lf 127553282048020) (lf 7315693667) (lf 7315693667)) (node (lf 70927023808609) (lf 15570468884) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 2023560) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429734148749317144620) (lf 1153043559525384286) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244315) (lf 90170691190816) (lf 3244315) (lf 3244315)))) (node (node (node (lf 147335430619140) (lf 3178861) (lf 15972810794) (lf 147335430619140)) (node (lf 61026184060971) (lf 136354743648356) (lf 61026184060971) (lf 61026184060971)) (node (lf 696341) (lf 1062947929088426016) (lf 696341) (lf 696341)) (node (lf 2007267) (lf 666610812995141646) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278484) (lf 15301959780) (lf 8781713149551467921500) (lf 828750302635278484)) (node (lf 101716973625493) (lf 9297996777246626889772) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 17181892736) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8707854072781503954958) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104910) (lf 1026927929907249210) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 9150666030031676768320) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260004) (lf 87970057371680) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002353) (lf 9445804903823055896596) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1333096279248805924) (lf 94569274638376) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 7121298999747529801888) (lf 98415686270988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8855504637150434525356) (lf 693631311247785996) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522857) (lf 103364830920736) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 15570567200) (lf 155655)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 127555362455564) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826572574823) (lf 8707556834106585333772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 3342701) (lf 1071977664975962154) (lf 1171471)) (node (lf 34637770743823) (lf 136355548954736) (lf 34637770743823) (lf 34637770743823)) (node (lf 134154714497172) (lf 792723697793630244) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023635) (lf 8191020979543525720078) (lf 2023635) (lf 2023635))) (node (node (lf 10404224882845061103626) (lf 16644137080) (lf 1153051262549229676) (lf 10404224882845061103626)) (node (lf 9002839869819446395028) (lf 9298023798844391161900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105784551419033653416149022) (lf 1071977664975962163) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 8781650056275731136526) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53328528793625) (lf 963875882702389312) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900736126696767532) (lf 8265105231896812109908) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1612353545167495206) (lf 90169080627236) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 141304358969537) (lf 738675004102967322) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597579) (lf 3359035) (lf 999889283538305060) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 116559910174766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794255) (lf 127552878698510) (lf 1794255) (lf 1794255)) (node (lf 140203773485231) (lf 8191093036038052151308) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570256915) (lf 3408249) (lf 130853695766576) (lf 5570256915)) (node (lf 1450033) (lf 8855401009271242670104) (lf 1450033) (lf 1450033)) (node (lf 712729) (lf 15569674282) (lf 712729) (lf 712729)) (node (lf 8389566517) (lf 6493974567954688507918) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832328845) (lf 1080971123154092056) (lf 14832328845) (lf 14832328845)) (node (lf 2023591) (lf 6862999539014284247086) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 999876092217769996) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 1044923084412551188) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454617) (lf 1117009265149542484) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 9371954913417183887446) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117024664621465828) (lf 130851011412010) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 9482770506746634698944) (lf 8191147086930162090010) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 130852890460196) (lf 11074183301)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1071938082557026324) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 1044931879968833548) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136316053) (lf 3441023) (lf 129754989428796) (lf 117110136316053)) (node (lf 106114751783081) (lf 6641611585233067819048) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 1153018270220443696) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 792711602964348942) (lf 974935) (lf 974935))) (node (node (lf 990895282853150860) (lf 1026927928699289640) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416622745) (lf 9150611976940543574062) (lf 12416622745) (lf 12416622745)) (node (lf 17248821469) (lf 1062927586512699406) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 96766955749396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119098552453) (lf 1035953271707844708) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 81372988235796) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 15838806124) (lf 16846266603) (lf 16846266603)) (node (lf 3260687) (lf 1044957169676173338) (lf 3260687) (lf 3260687)))) (node (node (node (lf 92369178402950) (lf 3162463) (lf 127555160375338) (lf 92369178402950)) (node (lf 130304812884133) (lf 125358553464916) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 792721498770374688) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 8781650055176219508748) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429642887) (lf 13087703092) (lf 15973810286) (lf 14429642887)) (node (lf 1482931) (lf 7084333445201925619756) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 1900595) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 103363622961166) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282383) (lf 1144021519413788718) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126003273486450842) (lf 9298167921729048674362) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13134604257418382426148) (lf 84671522488346) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590897) (lf 1044956069761875988) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11745419427) (lf 116558433779736) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 15570722952) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104396091627) (lf 1153051256106778732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490079) (lf 792721498568998944) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178801) (lf 8191345248612301635616) (lf 9518673074317735018500)) (node (lf 128105521160357) (lf 98967589650476) (lf 128105521160357) (lf 128105521160357)) (node (lf 178127595274244) (lf 666610813599121422) (lf 178127595274244) (lf 178127595274244)) (node (lf 69826438291503) (lf 720652909012058124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105863866925062) (lf 3309935) (lf 1071978764487606314) (lf 9961593105863866925062)) (node (lf 131403519221927) (lf 139654620758136) (lf 131403519221927) (lf 131403519221927)) (node (lf 135254830145746) (lf 12013830180) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056371) (lf 9445399576558056931342) (lf 2056371) (lf 2056371))) (node (node (lf 10671579283) (lf 17046790270) (lf 10671579283) (lf 10671579283)) (node (lf 1515699) (lf 8855392013067104190508) (lf 1515699) (lf 1515699)) (node (lf 123710025195679) (lf 140753059078272) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 1153049057486176270) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297089471455674392) (lf 1026927930309902400) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115557187757) (lf 9371909876321398472788) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108013067185963174) (lf 990882087102545956) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224751857) (lf 8117306067439661121562) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1089541) (lf 3277117) (lf 6936768495413189017636) (lf 1089541)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 1152999578522771470) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017710) (lf 792710503452721164) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 8707854091473201627184) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 6420223629252828135454) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510256153) (lf 140746078707754) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 1044923084009897998) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378005) (lf 783713205909569566) (lf 14832378005) (lf 14832378005)) (node (lf 4362543157) (lf 9297969756748374245422) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 1152998479548645388) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 90169885884436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2886000675) (lf 1026938375871692886) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465768) (lf 999895883427070000) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227907) (lf 8117414153830718210074) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 8707854084876131860516) (lf 9597689991)) (node (lf 59926672416781) (lf 138550948364346) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958095) (lf 792718200235491354) (lf 1958095) (lf 1958095)) (node (lf 132507192074417) (lf 8781496932788888633356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 1597451) (lf 1062977068025610300) (lf 1237015)) (node (lf 132503030833321) (lf 6862999535715749363752) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 990895278289027123) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 999877188910399502) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165851) (lf 878304193461829676) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 9298276001523035996206) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 738671711876317204) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 8707655917696434176020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 1144039662764933220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 12013600810) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 127558113886300) (lf 1941613) (lf 1941613)) (node (lf 3195157) (lf 1071984264998666266) (lf 3195157) (lf 3195157)))) (node (node (node (lf 122891) (lf 3514795) (lf 990895278289027114) (lf 122891)) (node (lf 1062952877965025444) (lf 138552827412566) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8043744303020015894674) (lf 10737836064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 1153049057351958540) (lf 958563) (lf 958563))) (node (node (lf 84122774184073) (lf 13087801408) (lf 140753461313646) (lf 84122774184073)) (node (lf 1482805) (lf 9150368781461153497132) (lf 1482805) (lf 1482805)) (node (lf 1567320846489067604) (lf 15839158380) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980599003) (lf 122055320911886) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 9298113881832055013440) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307766132901) (lf 990876589544407066) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 1044957169273520148) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8486285992611741450374) (lf 95668115193886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 129751499858028) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057823917) (lf 5903624713299868942348) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277089) (lf 1062937480237760544) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 8707863089876363362336) (lf 1335429)) (node (lf 128104984289417) (lf 123156845821996) (lf 128104984289417) (lf 128104984289417)) (node (lf 876635) (lf 78068748468238) (lf 876635) (lf 876635)) (node (lf 110621361578709332567638062) (lf 8117288045344570212364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 927828394254614662) (lf 3457393) (lf 1153051255569743914) (lf 927828394254614662)) (node (lf 131403384938639) (lf 7895981166252251250712) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 1112511164757819428) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 6936669404126758780942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797013) (lf 878296495538143256) (lf 10805797013) (lf 10805797013)) (node (lf 2023609) (lf 8855446056262632734764) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 693631317556019212) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 8117261028144852451348) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805829785) (lf 1144019867797536832) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021037) (lf 9298167936022699835476) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608659625) (lf 1153011673688178724) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224686273) (lf 846761396367867930) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 8707655926492527198244) (lf 2483200005)) (node (lf 59926672416811) (lf 102266661453876) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634058124478226382986) (lf 738671710735466516) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372022478413690945710) (lf 999876089398771724) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 8781650074967428808752) (lf 10182981044251920580612)) (node (lf 62126769446957) (lf 9371720695450234617886) (lf 62126769446957) (lf 62126769446957)) (node (lf 991329) (lf 12013928496) (lf 991329) (lf 991329)) (node (lf 16980549845) (lf 738668407033200654) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684796045) (lf 1008913529518686238) (lf 12684796045) (lf 12684796045)) (node (lf 4362543145) (lf 7822284274044454305838) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 738668413341433870) (lf 6510321697) (lf 6510321697)) (node (lf 70927023726687) (lf 792714901499232276) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 29140078370853) (lf 1144031966183538774) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 135800423866400) (lf 8523358271) (lf 8523358271)) (node (lf 7315742763) (lf 12617580604) (lf 7315742763) (lf 7315742763)) (node (lf 3178765) (lf 15570518042) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8781650068370359042084) (lf 11208351879)) (node (lf 59927477723149) (lf 123158187999296) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 999883785980239898) (lf 16040714383) (lf 16040714383)) (node (lf 141303419347177) (lf 129751768203276) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 13087522846) (lf 129757136912476) (lf 10268893331)) (node (lf 1080961229026328744) (lf 9297996775047603634216) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832853147) (lf 1071960072789655603) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 1152999578522697742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 17044242358287) (lf 1026927928967725100) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 9150449850652492824628) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 9933226004) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 8781496937186935144468) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 1114163) (lf 35738356162593) (lf 35738356162593)) (node (lf 68727060930605) (lf 127558248104030) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326229) (lf 738678302637850656) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171595) (lf 3424615) (lf 14898937898) (lf 1171595)) (node (lf 8707709976289488437388) (lf 139653010145376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 761941) (lf 1112510064977739808) (lf 761941) (lf 761941)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094446217) (lf 14362894422) (lf 1062977070173093980) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980386013) (lf 17180917811) (lf 16980386013) (lf 16980386013)) (node (lf 17114816699) (lf 140747018862606) (lf 17114816699) (lf 17114816699))) (node (node (lf 7010483411371519295630) (lf 954870335869190202) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 9371909865326282195008) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 1071941382837223450) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926084087873) (lf 1071984264596013076) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10920724719606218145828) (lf 131951999451166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197728417) (lf 806222408020246540) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127590573) (lf 8707529812508821061644) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375401) (lf 1044931881311010848) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 9445795903220870905888) (lf 1335431)) (node (lf 8560118009301034123400) (lf 139649520484396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794253) (lf 846775145766289422) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 738667307521572876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 3473779) (lf 120958090969136) (lf 1204243)) (node (lf 1071953480082833550) (lf 8265096191712208519192) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 794711) (lf 103358119960618) (lf 794711) (lf 794711)) (node (lf 8121131093) (lf 8707556835206096961550) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094669) (lf 963853892469833752) (lf 10403094669) (lf 10403094669)) (node (lf 1564839) (lf 9371972904725949218860) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 792710509358350348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653501) (lf 720657307058569236) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559213) (lf 9298239993616737894484) (lf 12953559213) (lf 12953559213)) (node (lf 136905372803301) (lf 120955406614570) (lf 136905372803301) (lf 136905372803301)) (node (lf 141303956119745) (lf 1062934181702877210) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 120957285662756) (lf 10000343173)) (node (lf 33538124898317) (lf 136351522422836) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611405) (lf 9933086740) (lf 15906611405) (lf 15906611405)) (node (lf 70926084202545) (lf 1152998479011069964) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268876947) (lf 3539325) (lf 9445804919216218685488) (lf 10268876947)) (node (lf 11216124835161333678124) (lf 8855301933377975222302) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12691900407449786155032) (lf 127555160399920) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443416757) (lf 8117306060842591354894) (lf 16443416757) (lf 16443416757))) (node (node (lf 846764701211852940) (lf 1144001176099864606) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8120639529) (lf 9298023799943902789678) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490653) (lf 9530572814) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711701987074490430) (lf 999880487445282836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88255274378863047984037892) (lf 1117015862219309152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 98415687041036) (lf 8523341855) (lf 8523341855)) (node (lf 7181459499) (lf 1071960074534895676) (lf 7181459499) (lf 7181459499)) (node (lf 3293453) (lf 1044956070164529178) (lf 3293453) (lf 3293453)))) (node (node (node (lf 756688309476966532) (lf 3244381) (lf 846773490995822634) (lf 756688309476966532)) (node (lf 103915728511117) (lf 138551351017536) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107815116) (lf 1153006175592538138) (lf 16107815116) (lf 16107815116)) (node (lf 141303419347121) (lf 8707854071681992327180) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546515) (lf 13087637548) (lf 129757271130206) (lf 10671546515)) (node (lf 434227) (lf 7896161319033439420456) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 14764925020) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 1044931880103051278) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86441664369572614550798358) (lf 1008913530592428078) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 8265096207105371308084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778806309) (lf 1062930885047582740) (lf 6778806309) (lf 6778806309)) (node (lf 70927023808577) (lf 129752305074196) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11342766243) (lf 86871619387416) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567457) (lf 120955406614579) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788193594314407980) (lf 129757942448236) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277083) (lf 8117306070738196004896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1206988890263601156) (lf 3195245) (lf 17180917802) (lf 1206988890263601156)) (node (lf 61026184060967) (lf 138553766936676) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852499029) (lf 1112518861070893088) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 6493920524759159963662) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278472) (lf 15302418532) (lf 9445795936206219739228) (lf 828750302635278472)) (node (lf 103915996881045) (lf 7822284272944942678060) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 127558113525811) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8781641049076476379150) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 1080971125435793466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 9298239982621621616704) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008067021611172) (lf 792721504474628128) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002337) (lf 87971265249306) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595545776) (lf 135799081615372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9298240007368015970476) (lf 6493947545257412608012) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162411) (lf 8117414157129253093408) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p29555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5141b583e69c9701e40c1807701b205dc18880fd00f201dc06c8177075e05e427e890f10861b0c371873d106e1aae46188c083af23640c1807900ea05241da81d70ea246e40a2814106d602c406180c511ca23c419786ab05ee23f641c83e683af236404487591ea605240c1807900ea46e448781410a2203140eb88f491b300940098e4b1ff614fc04491b90eda1d643b48903121e241c365835522b21b6c2d2859f0d6623640e888fd11ca06ec8184ffb9c963eae46a8f5380f201dc7728fa7029a3b72772c07900ee053c0aa8e949c97060c03c8077233a05e429f80890eb2243a664c6c906a61b624aec4cf02b6042239fc135027623b4468834d03421ce61908404867b25741108954850f069420142858db6122a111c0a3021104168df807e811301dc7728cc920d6331c21a807900ea10ac04488d50e7204144708287050a0a2485f8199233a05e4487863309fa144c39f88f51182231c46188ab106e2084111814110862344069830d06820cf4199890711b2465c472484380f201dc06c80c302ee23941e583c511d2443447642238112235439c807900ee06640bc851311ea13d40ebc49911e105664598842820b022446a873900f201dc1e7829b064a06640bb408980f23eac03b8ee502b605347fd815702b233248358cc70112068c0d288d111da0ce41f4883b106e22ac461882111820c340eb828511c20a7c14d860507a21cfc487408980f23eac03b8ee502b642e40a68ffb029241ac03a8e4b0866108c035842b0a4220744748359213a04b47a9803100fa1f0441a8857011223848ae8460811302240828222a3870f4414d473980ee01e48e1873911da472e1e28405062a05da39cc0771dca470c7fd807902f213f4664906b1f5610cc2158519121e146c1db80e502ee0f2c1e788e911c20d6c1ac828904421ce484e88dd11820e9446188e5239320dc88651c3832e470a8e3c109238b447c3db51c391f212e446851c188ce124a8dfc7c1106a212a8dec3cf053646ee1928176a32b108c215845a8447088c20c515d80ee465228cc18300f2009c0128013003610ac03b91bb02f214641e9817722ba23e40c588d0a37723540c488f8a37323540c288d0903322ac40c48279186209a8dbc189122546d60c2818b126946ce2cd91aea36323b4483875f121d46be0f2858ea3530f0c8d451ad8ad21a5a8d5d19105ed46063648353230146a60f082c70535469e36485a30db1469635a85ed0e51468e1e28404a3371b241a986ad0b4a1b628cbc5a51135265e1a583c705a60ffa245c997091515c62b881d0932f465c4cb481d879a466a3d9c7b310390bde16f82f6a3431b2c3758746a2ff13dc0d2807900ea45fa8c9c8c3114922668c981fa8ff722643fd519f880a0c4c14d519d80f201dc28a8178a33701e417486f706d146662f9872e932f265c3ba89c2926320ec454c8ab1151061e0c38930a32f1d743af898aa32b189414f51938ff622644565191902e229a0bec0d9078a05da0bcc179064205f28c7c18f231b1ee48c5c8b30fd545d61e99174a3131ae4396483d8f6620f28bac07900ee03948ba4879913221e28c3c6c90d5e461418986d891371b2435983490db11ed63da889b0ced46162a9858e907320e440bc8b9102d460e37b874a903f1ed440f830c90e7230c43951818d5a1b6244bc899112d45fe1d18144a2fb1a3c195517b8d7a0c1a011c07900ea008c009839b019a05021f2c83707c945e636583d10e961d343479177851e0caa8bac519030145ce17486cb0dee1a5a181c2e706050c1e1738306a0d345c483482551c5d45c611d823d1c910d76170835ca2df40dc710916d84864082150c6eb0e910a7e14f831f0541457e54d84ad15291f4e4238733911a1f4a180c2e706011cbe399867b0e5d455e17486f106cd3a1636486af22bd2ebe35a87310d1615da5d6c2e906c515fe35b87308af31b248ab44078af219f42bf410188ee11f474240fb82020c5407d4403880e0c442014b7d96fa2eb43ac8baea2d71e341e3874aa2d3011488b43fb87f60fbc195516780ea09a4221804501094596440884591462112405c28b061a202c455882093b31b241a986de891727644df876513251216242867f0915458e33d868d0905458612d80848b2307942c8515f86a61b728aec0d901ae1474219802ca2b7031c243515986aa1b7a8abc3550db9455603b8098a2a700cc123807f22a30af48a7c7b91166204288bc075222d089e03982268fff22c43ff514d8f7a201e44688608f631ec4403514b8b8610da8a4c66108c11fd643587f4a28f113c22882a4a28b191c2e185fc900322cc40051438506023a88dd11b10014506228845ea27f11342a6513d889e193422f407f80da01fa89dc6590bf944e62de827d044d44de35686da811f01bc0475135803e005c899c21700c544c631e85dca25f16dc2ee512d8412018a895c7ff11621eda894c21100c5449e21d8647224b113c22f51238f6e1f0e45887c2a24303c4195511f91621f6288ec7db223722cc3e25119910a21ac3df5117887a02123f9c7bb09cb228c3f9446588a20262231c46308361192060c4e50d4a1c3205fc0bf018200b288ac4530c69444e22b809c83430d340d080fc8c531b2c314911183da164a887c21504060caa886c32f06da0f9a885c54f0b05071e0e181c70059) (ReplayFast.packedGroup 6 0x1f6445887e8930f013c4bcc03d00c51fc641a87f092db1b3c8e0454582d215124aac0770135250e1ed8192927f00fc032471b8a6a2e5a2a2c5450e3524f63a285209277010407c820d00d124d633e868b0e6124ce21c854908b924be32889298e8218ca490c6ad0e61247e37883649237102c34b491395ae0db4569490f869a0ff2485c52b09d5241e3ff887c9207152c21a4223882a104411148f58a961182478c27907aa0afa476c883070e20be446882e91d309341258e568f8320d43e047ef911a1fba472c811057d2376459885c91b321dc45588c691ab1b3c24948d186b2293a461c883100e13aa460c077009e025a442c41f08361b3c365851a8b1b0c6c349858c90ff1cfc05191c68fbf22343ef48578ca618ca38dc7410a411c4e389871b0d2d1e963d2807e9087148c431481d883a108c409c2ed05d600b23d2d1190bbd1d2e43588128e7f01b4018807c8dbf018c030835101f91b760b2816706551b6e0ed910a8a4721ac442451f8a46109c28f4623885210c428e461b8c46186c21b453f81c2124228cc6cb079a460a251c6cb0e95122e17380c3068e0c121b1c2e906c510d632884608857198c23043cb90ae10621b1c3cb06c50ebe36486da81131b2436f406b88e213ea009c013121602240c183a3080610ac04481830f020ebc035442b8112004c8bf890a875f10cc215852111b2146a044c0130112242a142d193118106263e2817d916621fa044c17d030606247fd8285086a01e403b843302f210ac28d80e502ee0f2c1d784fd0112122c25184b71325128e0c4843300f2060c03b817902fa10ac142851b01ca3fec0c584a3096e24a2251c0fd096e031425589a68917262c4bc89bf13861ba436084bd09621cf4490899d118203f406388c3239225b2044c17d030606247fd8285086a022421584230f1e118221ac751067a122a142c01312160a140c48079030601dc0bc85131ff605f421a80890f22241c83588d0886b1d448d8833d8d9244da142c17d121e06240c1807900ee03640bb83cb11d21ba4361801312160ebc191817909fa3fec07e82850e7a2304461883710850a163a880232361088603c8077237906260be818911da02240098433085608847a98525121e1d7c36791b9120e008c4854221927e24f43af893b0d92008c8dc418982fa10cc21581890a4201aa0c4c8ed23721d44009818300f201d403588d5121614fc1da8141028a0e643c880b1018a030c1b588e9120e23c4472833b0d3e44340c3c83905ed05f60c38183086a4674009817d0efe15047a9893c830f10d40c1919d237223b20bec18302fa4674365801311aa242c7a985110046241c25288f482fb022429d85191315008e1aa91368027008c0c3817d131614640c3802302fa262c0c18013232a1bfc2198079085601dc4e182210eb205e47fd80d902ee022428d83230cc61b743d2417d8306008c009919500f201dc0c4878b02fa08860c38023086610ac49a85211ea50626009834d030610141e38220830f0cf400980230dfe060c2198079085601dc0c381791ff603640bb83230e860f1439f851a830f061c0118433084610ac03b81890a42116c328829f125e14c485b906505123b720c4c1870046108c215845b0f0612dc49d4187804610cc211842b03123d4c2908913096e264c3c1845a8027008c211842b050a128c8ba818711ba004c19ec53b0111004e1428023094645d40c383c7103a060c012801312f224d47a9891b0e82100c481833c923701dc40e8979078e0094009829f1226100c19ec405073e0e6c1a581cb12aa0cf44b68943036e4082489c423085623763c5845a8947008c25189ad094e2482251c4a3093e247a251c285031614ec25d84a3011226cc3c38986850b008c0c1843300f210ac03b82850a3605e47a98933126a128c4894285850a088401181830866108c21588d90a423d4c49a891308b61e7425d893a91b301e403b83c501ca05da142c0230dfe060c2198079085601dc0c381791ff6146c36780e5050a1cfe3d287a70cc61b7639f86dc850b1b3c04482850e7f19fc2494187830e262c8da8920830f061c8db891a830f062c0c345d78b4a332221ac51911d908860118183086610ac04488d90a423d4c49a8757127d075e1e3878b080901ae0c1807900ee05e47d540238046075c47640238bae02240eb8183080642742028323078e0f040358221121e1d4c01189070d621b6a110c90308061cfc47088e9073e0e6c09d84f511ba2394478822101663cda035cee50bae060c074840303ae149c0ca87eb11661ee439f8435029a01d403c8dff00d600d403e443581121bfc03b8edb0e023b8403b843508460e7c2ff86591dbd42762eb8089069e0d347728f53120e23443a9890f0a2241ae25488f49dcb41ac46a490380ee0f0c8cf45d783ae23b43cf87a10f1a1d44835818300f201d446a890f1206241c7728f530d860efc371869b0a7e1cf446088c3116a05141b5870b0bae0e7c46e435f85c20d7a835c1d7030601e403b81790a2641ac47a88ed078a1e7c0bb890701b212a4468506b8306075c46c88ec9ff701e403b8e4b862a0c440bb48d980f201dc8e541d783062364044875903ae467448741d783ae235246cc75103ae23640c1807900ea01dc46a919d02f213f448786c30dc6392c1db873d11a2230419c88c3106e)) (q (ReplayFast.packedGroup 6 0x7c0e85273903e1fdc0fd49bf88f226fa938d11b012149be25584b3031d49b60aa853124d7498c0c792698fde1f1a933c47d137d498e2249262a4cb028c05b526382aa0232930c08d224601f292fc52b09cd49768df91e6a4b71ccc3de52598fa21f7292bc24700fd45863599160a4ab056c04152538892056c048525182d2115446051d788ae475a927c5c50d2d49360e581cf0ae60c1232fc65f24971c742ff5249847647be2de81ad23dd491e4268868a2c30d241d7510fa2c20a5404c816702ca1b7488783f905b120fe1e4883ea48b120405b52438f7201fa920c43f0e3a17e2481c7bf0f6e1ec43e18902a47f0024047523d806606b403f912b113948ee8908066a4731bfc2fc52378f6e01fa91ac7ab0f5248ce375874ea35b15b48d652318826089a917c41b085217f2186c879061948b68958226a457025c02a832a8c93170c32485fca453156c2fe512d8082013c896522789920432912c4c309d1448607c9120a417130c9055223909648863e0807ca43f1adc39647d98fb2485a90ec0090115486e2b181ad0bc2241c11351ff807247fa90cc7410a35485e0518108a42b037c071802ca4271f7c3e3808c8127024c88d8226a4231c0432085e28ba3174427647d98fb2479a907c01d00c148360d68226a41714a427452098e0219042ef520780de16dc4265205a3f2089a901c85b09d148068e6805ea3ff17748b291e6a3fb1f5c44351fb851206b42b18227120e17728fcc809079547de10b80f300cd47d634688d4a3e711dc20751f1842e0b628f7c289044d47b602791d4a3d7130c1e548cb8992042a415c82b119547a6018807ea3cf120420751e581e208028f1c47909d147861008066a3bf132441051dd8992476e051810ca3b30104104805ea3af0a548aa51c7899e020a8d9c4cf104145c61278080a2c30a5422b8954a2b716240f751398b6e09ec114510d8a42442e37b83cd06c92e5e0ad88b112bb001c046493d8b6a0a0c30b492f845e0b6a109c5b71041080610082130655247e23e840e9207023c004822690eb21d4444870c8137115c04d487f80e221fa041c0310105233622789028a8b114c2a248b988a62e5a45bc453125d22ce229893c916301c44ae46db8d8a1b6a455c23122e1228e35f915a914301d48b0422580e60892115c0730455227e362910a8b0b1b142c245878d8a161a2c1c6c50b0508b6039822c845301cc114489d80e644e2369c6c10da51cf6361873c8e771b0c39d410780e2041a086c0710219042e038810a821301c4084409180de0242179c2df05e50bd616f82f485f30b7c17c408b80de022a049c06f01250236037808c90a70ec4886407d80da01f2040c06d010120fe174891e905720fc415480d907e20323fec83f0ff920d645588528f5f22ac3d74833906a20ca404c83510111f8e41a87e28faf20d43eb47cb906a1f2a426c8b31099222645c88b690e322e44384829917220a2435c86b119920c64358830801f228c007485991462162410c8b110411eb645887ac90cf22c444448559162219a33bc8a10ced214e44e867690a3227c33b441990a61062427c8510831213642784189047215420c4821909a1062186c82306191ebe410830c801f1ebc00747ad8f5a003a011c6c9004546be36691aea34f1b348d9453f88d614fa150c6cb0541461e1a991a6a30b16548c349978d9a46123c5c78b132d45ae365916aa2b31b248ac45918d9a164208ac0790229444e03b9112813b01dc04e47478d961d1a1b4c2e906d10d9e17483668e9f1b2c3a747498d961d22237c40908dd1b6636486d88e9b1b2c3a640af85da02ba182c2e70609163e366858ea2231b3488845938d9a164a2c5c6cd0b1506ce17581b2812f01dc04b446580ee1192042c0750109123e367848e89231b3c24844958d9e125204cc45701311636344858ca3371144460478f8f1e466a742c5a31d09020e03680a3238e020a26ac0412259134e26a84d2a3ab03cc01f8060a3a70a34195488f90d6223a8e8c7370c2d473602891cca39f0fb414982d8a39b014c19551cb803a017a034c21700cf019c0088068a39310e42a3846083ab1c1c27541cd83aa005c0e6409980ee015c14b809889a7134c34b51c184320caa8dec3550f51462e3d887e0904b0c3441f882492431e9c49087a88fb722cc3ed485da31621728dcc5b10b5e154c2c951b7808208440ea48f1884223c2446c24f11191ee645987b8a36b10f422f51b18a861172839c24f046a41ca8cfc66308c5223611b8e3090c321844468846a33b1bd425151978e0e177a2a2c545083e2e5a8cad14f057d464e2a18462927f013c49f50bf878a42fc0bf48c38826104438388c2a3070d64522517f887a11828baca6114ae1d7452e409b81361894290515d8a7213aa89bc3591fdd42fe18a83fca13b1c0c383901289271b3c2048492a0d71fbc0c6502187b60afa43bc8ab10ed205641a88149187230c2ef486f803e073a3f3c86f0fcd3fee13c814912a9105620a80809f5714dc2744f5381b21b7a772c53d08b923c63d388f10c652e5e2a084348f9f22cc3e74ad78ca2118a569c32107f9270e3de87ef032926fe07580b69367193422d49ad8a361b3c072849293271ee445987eb1325269e05d87d191461f423ecc7d9116221024cec1e10539264e0c684b912850d9617483649317) (ReplayFast.packedGroup 6 0x8f470d53cf8412073a9e6c1a705b50d7e373835ea7970f443a653c98eb21cf6371873c86d30f241b453c7879218ca114c7ff223e08a41128417001a0432938c44b24e247ba99dc03526751fce03f87f303814f162648109238a02029e1c32505494f06374873ca77f1ba4280873c811b023408453bd878a10029ddc3490d660c0a9dcc07f071220be41787bca76f195497a408d882202329dac27905b14ece11e85bd0512486a9d8c6550c654ebe121807ea75b16dc3d2484f908a213a9d5c409265523e647d88f900594c461e7806100c64c447a980f703c20caa9d4c41f08b94e9e2428a64a74b45644ec8066a7471f2c43653a189920d649bc918b25ed4e7e1a8832aa73b0e7c20152d181224b4415f539b857a0cdc15f5399835a22729cbc03324ad4e56268844d0a7a14828d8c44d23614e4e96882bca72301141328084a71f13241ac9379001a3fea9c6c42f0c6d4df61ee937ca5ef16f497b538b868e0c029c4c0eb031d4e1e23c8a2690df00444374891901222429c2c23b249244ac8f45383809e11929c0c03d222d4dfe8a88080a6fb1c141c3537b8fc21ec4115537986b204329bbc14d03261fac3f487db0f8602440458411000e04229bac34506014dce17f81ca83ff07fc0d881caa6e34534040536f84f6023a9b6c20905b54dae2b9856b0d2d4da622a8096a5cf107c9735367866a0be29b2c70726c716d43d2536183b64d7e2a78584a6bb19649adc43b08bd4d6611a807ea6af01c42db824106b2106441187df0f62043400692faa6ab013c7a9919aa6a710f44505351899204229a7c52d098607527fdd11f0ffe042c7fd8224a69b093c03f534b829a4872998c3e326614d2626984faa68f218427353458ac601fc3dd9343908a47ca9a0c56f0bf54cfe275933da442219299dc255020a4b1299cc43b0a82197422d5337a62a01fa99ad1c500f9081e1f8820705b54cce98a808096db2db425884ab16f12db65b484b716d92c6633385b096172c6425a8b0aa66314ec0ca532fa5d20be2996c34d08014cae06e88d490e321c44535275802249d2994d27500bd4c9e07589e6a64b0dbc51c52b388fa02ea867c6810cf21b748cd509b84a201fa583c51515fb0f4c3a643418d820d0406887ae95ef2bdc848825720e12bde121823f219d2bce5798b0715ee0db457e4af3a1362be41ba8af2a1370dc41bd8af0830303640c0503d9de2056c7db40d781b6035c0164b97a23e1f0c2248b96a06f494c88e87c50006490a817c25704aa40ba714ce292136094481b4e298496091c81e4aab81be00b2554ce290ac639aa552caab25662a9425b8aa8a56712f425c8ba49557127c25284a7155522fe35092b28f671ecc45f532391522252990c6cd0d9618b288ed253223a22c221ac44f08694c7e23c931690af1d0442b531d82e2466a98dc24f0c7a177a98cc4b9016d25764ae8108a62f1cfc98ad14d09d14c4e1e7829ca43b08dc13d82bf1022203c40087c3243a4af2988c0e301b20182987c03d25514c36228845ca6171cdc28552178992485a984c47924154c1e43084ec906720cc43253058fc62192981c35907962024114416f82de24fe0b6893ea603058c04b52ff82c6466a97ec23504494bee2db822a8ba3174420752a988864aa297cc1cb039e167c44d46038e9a1d1c188867b075d17ee2fd84210c0545ae375851122d51bbe016881303ce0caa376c6ed0dde10da1dec3bd0e750a6614c816712a94bde13e8228a5eb10e42a48460a5e7187c3a6461b8c361d22245c3a909154bc62e185fea5df1bac251524f8cb210ec22d490b8986242a88ac4d108a610da414c74122291fe641487f888df11bc92752ed8092025a975c5b30dfe17fa450c0451141188e21486230a360f4c3a452e98ff6206a972c1f725ca159a887c64f221d4b9e21885fca5cb21c43fc52e380aa0fea970c6d312620f9a90cc45324314b7e26484e8a5bb106496dc80709cd493e30185fd0dda493a96cc00f0f754a9622a8169012d1f9e90584c32549057e3f3815ea5af053404641bf835a06fa96ac17d0bb94b4e88c807ea5a31f0c40752cf84f61f0c3ff914300124af2966c7c301214b2e2e18632a59303a406652c7849216d4963929ca56f01c42db83cb0fc6202495b417382e6025a95bd2b702114b1e2918822a58b00ec2b1840ea58713247d552c190b63eaa942c7b525094afe1418090a57b16dc11b8226a57709ec95cc5b7044d4ade0068226a287112c8a152b58e0214e427752b3866a1b4a958c32505394abe42a885aa55b028c94043cd8dee0f343a452ab91121c2a954c26301094a9e0aa852d24d54a964038418a5471f140be9130a4c7489493192a18f9621927a9cf5300c13eae23b8faaa53f07a42ab81b2a53b158c898493f809e474c10080f7127d4a6e0728494a26316d489851c1840a470294cc4c9250214b488f9202a52f1f0439f5295806a01f2949c44710414a36018928d0e7d474e04b91d322a94a461a383048faf1f5c432528f87920d924c7c40d131d4a363dd87d124cd0a5e14b829906554a2e24e818ea51305cc0ba832aa3a70f3c8e9446b88d62352912c52d24494a1e26884faa50b22d43855283862205ea940c14f24ff133c084527d8b7a089a93dc05500ae0caa93cc4c9029a04244c5818ea42713240a69213021149de07b91cca4eb))) (q (q (ReplayFast.packedGroup 6 0xc260b7803506110c2e17282e1006a32cc1858c4f00fa1efc3db87b1223e043420b8671a862326a185c103134e50d2184d43f00fd05860c187f306160b9433a83090ce20b8416f85cf006a333c125807f0f7e1edc418911f11823154083810d07120e0426783dd02c21c2444487e4918300d4667824b00fe1efc41882e105be058c1c486ff282223045ef49a788fa269a623c2e505c20b8c01a806d046a4d6489587bf0f6e16f43d887ad188e08940248279222530ee61d9419197551066279227197544ae17082e3006a08d48959358a7730b8416f8035277150d6627811718754ee612593b8995f17ec37f816f05c20b8c16f8035087e1c742fe85b3287e01fc3df87b1106208ac64d8c9f286a32baa1fd43f049608d464f543f996608fc64d4c73806a333c65d8c73287b092c94e882f00fd4f7e23b84eea65b1fcc01a85b3182e08fc9ef943082df05bc3f9932d178150ee22a816912a950ce00c802b039550be17282e1006a4cd4083541d81560452a08c41b08521802915c6dd24554d0651d86071485311e6839419188d474636780e5065533fe33d868b0af5309e08883ac870b0f7c1c2439d888e47421c9c45126b905be33087f3265a05bc1c98c152822309a1c9c7f3265a0e4c1ce8c1c97731cdc50f43938cc205bc393843f0bfe10a4a06416f8fe630841c9845102dd0e4e1c987f31771324e649856f19fd0e4e1c99419244e1fcc9968c0f02423042996c45128190e4e330839319fd2ef606c80fc8727085ca0e839326810e7601a807d0f7e20c417082df04a2505c1c4822d8ab61bfc2fd416fa832489c17082e3009e05bc1ce91550b7a09e41164bb9806a333c612926b1a0e3294996823f27bd24fe17f81cc873b013c04b9155079e0b746268bb9127e30e21c9c2e105be0b6c1c9839d146d05be027809724d60b745de8c4702de316aa0ec2e105be324c652823b141e0b6c1c68a10a6cb095c9b247d980721f6290dc23d2435026e03b809aa3bf01c48ef52e185724b82938c28924e14e8611993a0a4ab133c92a52678072499a91ec235247924f631e893ca8230974a17462b866a18aa47ac43d11e94de62649378a7af095c040502f849e40ba9e4c669239144e611b9138a3cf00e48f353c188865042415c3c5105507fe02081fea6cf0edc9e4533987764f0297ec6a126cd461e22693388533115c14c4ce3873a4f5a65ac7910045122e35c848a991b03744b6453f8d9e14fa637c6af230d2f2621485fe8fe731bc64687f304c22f223f9c7f3191a2f265e992fd17991fce646941d17be50ec6468cb50ab615bc5e687f3179132d632d8c8d18de50742fd872717bd323665a8c8d19c64bf465f4ce3991a329a65acc8d05c20b8c65a8ce30b66170ca198cf2a877338c2e18cf30b660b841719433994e0a24116c22d0f621efc94a4ce398de1c9c21f82610cc217fa65acce3191b323465a4ca18b7a08aa646cc6f04c2196ca198727285e17ec2ad8ca1191a1fce01a82e305be08ec3f95257806a495aa1cca8f14c21da4548543787e60b6a637cc6f196944a60209128996b32d497e8ca0917b1fec45e543587ba0e0a637cc6f19cd4cb62de9430a25744ac1154ce3a83a33fa637cbd70cb64cb4117825d286650342319127089a15246798c8d1942338c637828902aa49c2a19d41d19b550be10b865b008215bc0e785fb0e3a007ca178064a82f00d4128941700fd50c617082e3047e08aa996c43b0cb6085c033935d05ae0b6c23193cd08520f0c99687990bfd45262268543229147168e28106a85f008c2d849a7806a0b9416f89a725294bf601a92fd22564d62a16c3e3057d50ae31e8614a4af495c12394178f7e1fd4a0b54278422019aa0fc87d0bc1141e2618506a83b01bc96c8049252a1efc3d88bd7284e00fc673941d283d50a60a48114a84f506461e54258e024b72a11c23b24095086295930aa83f44cc65a51f38ab647ca94ec24b2539507697e8ca0a83708d461c5227a52a471417282e1244d4b6617282e3006a4b6494a53cf80824f3a9e6c0690cce085c9e68462a83300d417282df0e7e12044d35373808e4dca92ec03524ba1cfaa0bc2e305be00cc0e052fd85c20b8c13d92fc934f269c3dd54158fa21fb2a09c48125894f7e3d893dea53b0b8416f83db07014796124929ca3c3478403091e500c54786029805122424782a08c26b01094c5e29684c3262d503e00387eb0f9e02daa06c43b0cc2117aa05c0f323b1502623e92c4a80f10e489e54058872117a989d19b26264e0aa01c28322a550061d793ff8cfa1abc9fec5930b554fee1aa83ae82b30564445511d85064472272c4e51005452621d9148a7f311dc90553f78f6a22d438653f5886e246e204891a9367113c4d953f38c8e17f29f8c7b511694fbe32a9124a7db1454251523184f648c49b753eb889a11829f4c53d08b54f9e3338462a7cb119c24753d9833a0182948c4c3252549ae02791d6a3230554935482b83364cb21cbc397107d18d61dd86e906ba20ac39d462f8c6a10a4317462ba7b2464445f46278c4e18ac21b46bf8dce1c3217bc6a905ed031e35f80c725214f8e0ee8609113d4f8619f86d2a77f0eec9df53df8f7e01fa970c3370d421dcc97053dd83b207da9edc6a705ed27662d289d8a7b31a8417a53d786864f5635c8302a7a71e4c1a7833ca7a3) (ReplayFast.packedGroup 6 0x2a464f52578e021e9291dd3352501489e1f181948b771904a1644cd8b761334410520389ae04528f9c2850e7545468a8934ca3a70d0c195516d84aa45b2815c247046a40aa3ecc4c90fb12eee2238bbaa36746cc9829216a38b210c2f151b38992478a897c8d50a4912362468524a25716f46d2511384fa16f40d69204a043470491d4fe3899e341e426888a842701cc109448b8f020a82063c4270836031c24584fa99af078410e4cd587860ffa669d1650bc1331e2da9290997f1c1c60b498b994a262c45d47798c821c0c3bc4cbb88fa4992659c0eb032932be52d8a8b0e9b0f1c3a64ca78df20d9a652c35905c5327e055817a993716dc11b85de861301cc1844c8b87b6322a64ac1f103a123b61ee88ec992716d42ef4c8b84fa08cc15f4c87831e027c9644c818e621e8a63cc7b1187131ce612884898d3158c6124c67900e4b0a1d2c3a503a1318619092b098bf1ffc95e4c5b84fa28ba62cc5631fc5315e2db921a98ab0dec3154c51815a00b2627c2e705d60742625c00326a1311e17382eb0d021a4c2ba81d0988b0c7c0bd4c4181b20caa61dc24d204122ee0a78942906b20d42ef88bb0e1930e62db823d241930ce264935695e316f45784c258492148c2db8c1b18393086126919680d711540b8806b0229307611b912e98371ec43fa81bf055e483260bc19510ba13ba60ac8630a464842476c24d0c821c0c47685de920f09242db890698270f8c29981929823130c29684812405303e0568114920f241c5db438584fa08dc1c24907920e48325efc23306b24bdc8c582e297a7148c2f04bc982fa20425e0c48124492eee03891b2870b0e1448391e497731374a0e4bb78ac609242ee4bb582fa4792578c27d0c29269e1e283fc929f04940bd48c18a5a4d3c42e8942905f14e43f9c3df03251f9617382eb03a50bf617e81cc8f5b051ca0e81448ceb00d433a8709a29a01fa0b9c05502e519d626484ea8ce3015c8e94291852225522b9c467090515ae26484c31ae1134e23b847d18810e6623e8f3c8713098439385fa870b06b493e438388362f22185cda3047e36f2184c4c30b7a4a4a171c4cf029e042a16ec04f02df00fc899400f801e1fcc610400f801e08bc17282e105c600d4036807f0f7e1edc3d887ad009205bc112827908c905be1c98ca682cf19642fc400f82ce003c3f98309184a152421d816f18360c2c60e824b176a0b7401a932d00fe1efc3dd8831108a0e0c300855b24ae103c60a84710ae615ac9a4438385c20b7c37f871d07060f74617430b82ce1fcc0078309026a3092184c7f3001e059c0b78c1b05ca0b8c01a806d2832303c185807f0f6e1eb402491d51781059e0b787f3001e306c17282df006a304c1848c1d02ce309421f8727070a304403e87b70f76447c3e88af1017604ec60743858fe6003c609816f18360c2460e8167025230920b3c7f3001e05bc60d816718250c2e11a8c16861300d4a1e4167a44e506494a8c11181e1efc418929d024230720b0c07f105e0e02035c01d012d003e035845102c24bd4323865d02de0e2418582e505c200d400792a5012e05240b181670e9a0c241c2824b238a01fa1c2c16f19a650fc66b8bb921950c266288c5f18b6315c1258bb882c301ac228816f09a605842ad9257118201b41cc416182de1144035838909a610ec007809702c60e1430081610dfe489c9dc8c50801f0e2417282e3006a01b4024800f0f760c22269c06d28820e660b192ed25b10e2603584511266253a1c2c5b3194901ae21d82dd05c20b7c01a806b0cea0e14338855b24ae01f43df87bb106221141cc840f0ae615ac238870904964a741c08389176e0f7437f84d31902151c27d47098ab6495c3f24671870a19d4035843b08a201dc17082df006a32bc32e807d0f7e20c4338824b253a0e041ee8c808ce300d403e87b7223e0b9416e82e1177619c430087150e46246c21b84c109ae0434628467580d605bc01a8c73070a01f43dd884523e600d403e87bf10620b8433a8c6904964ee49be86ff190219742fd4675806a01f43de88070f7e20c421d929d0ce217f4300865d0dfe432c29c93de8ce316cc8958c9e8733322c94e8c60870b05bc0358cb318ce4a543df87b110620e6433a843b05c20b7c2fe86010cba1bfc1c28cc6873316cc338406b887605bc01a83990ab6253c39389a724ae04a4035856f00fa1edc3dd911f108a103c3848c7915e311c417282e12502043426084fb027614f423e8c4480d700d46308c4b285e01f40a787bb192a211429e84d100d6103a4d3c129189e50bc0a4919b17a5253e1cc855b02de2f7c92b88c10732156c0b78bdf24ae10ec228807705c2324ca0c81211872311c11a912b022604442d9894f086d0e6661d83990e4e31621cccc3b08760b8416f8c87193631549139419189630cc17f89a7046a44ac57885b30732180264dcc3b252a1efc3d88c9b2832316417082df073204841d4941b15e1315601a807d0f6e447c17282e118aa043420b8ca5a256269a64dc43b05c6329411a912b113a16cc9f98d06990f30ec17082df048e31641cc83a915e1316621d85fb0c0219642d9912b194d30ee0b78c3b0e4e17ec32c8cbe987705bc5efd441024230ea4d3cc4d244e3292460c709244e324a3f2cc8b0ade3352384cc4b0ade316233ac55b196632fca0b856f190d)) (q (ReplayFast.packedGroup 6 0x8ec822522f8cb648ba969c44b099e056c9855277807e018c93b8066a57b0d5407e521ba2c20ebc35781d0a3f70cac14782d920b70f1c319428f851e416a8f0c54108c5474e1f591cca37f1b3436485aea2f300d4996517586520c5c07e510f85ce0bac0e5508187ea193a82dc2930655415e2db8da6a09b0fc416c503b88724fa2816c2e723a53f8e22693e89ecb09649b945718ea618aa2a9c73522ea1d7c3b28a72818f154c2b880c70bc64d242a98dca837f158c61c84e5037d320633c86830d9632022d3c6790d0a1b242be85a69df3138421b4665861248da327c20b0cca0b6a2a9c0c70aa6193c9358dc48c9f031c22889330aa63be49c1912d04f2193c82d909321f216dc380921a8c9f031c77c92ff08a244b4928938304f2193c2a98933006a3d9438090d49df3154c6e2464f80da0954121864f204e3e1c2da863b1df13d9631d93629df3111c7f1839c99271c0c64947f58ab64fca327c255048640b22a9c751018e193c33385e30aa6118c2a18dc3287a37222a9c66708a2154a327c0c708a2199c2f192f51b81154e2a984212279154e14a943b05324c842a986328bc7199c8cd8069033a118a2a9d10f0d1e128a063c553018e15c69a490e88aa7031c9a4866708c61fd46e543f3a3d246fc8f340c787e6031c32a93b708c6149c2a1855321aa1c042b882090ba3068c033457180da11dc6d18dd71a8a16dc261844925b9154e063865508c6149c1f9864f1d86154c380904308ee4b4c96294170bc1154e1f980c7276e4352063c3f30ae2193c1f98553018e174486a40c78a92031c31c8462818f193c2a489331b8a010410484d500ce03cc063855b006a439c7ae85b508fa17748b2840e818f007c0e8886f04b2031a2a9c3f30aa615c631d90e68aa70fcc2b884630c9e152477c87011b7616d42a992d30bc53be682690f90ac616d431d8cdc8ae30fcc32786390ae217462e88dba9d87158c8214dbb8e0250422b8c6390c9e0fcc2b8904d0ac643e42da8cdda5a617722b8c1350ae217462da90e68ae300d403f87bf0a461e942ee87030ac640ea2a9c56320b50fce327866708c6149c2a4854307e6082c2a9844f27de473c21093210ae21c042e887f5834601a22e8c06d1b86367426185b71d8610346dd92dc8ae337040208cdd23c1154e33384630a924d241f9820b25da150c293864f006a15c42e887f487e7199c23185430a92193c9a485cf00da0fcc2a98dc11b861c046c685631d8616dc6ce4ec38986178443e88211b77112469f43f38cce118c2a185490a4e193c2e7807b07e63be476185d18e0200d403692bd1b76376c23b844909864b742e8807e9b7700d431d9365287a36ea77cc3f30cce118c2a4864f0b9e00d403d87f51d8709d49e647f59ba616d46e98db90c764ee21f9c66708c6152429383f3082e16d42db9087205a1c0423b934725890fce1f9866708c6150c293864f006a01b48408ec30fea1c0477c91f104f2486ca2490570c76495a77cc70100da51246c893b31bb51fd6761866708c6150c2a4864f269200d477c8f6500d247dc8f880f101f2121413c917923f641447b587f5109250228fdc63b0e6e0e745d0888b081a4b527b2cdd31b1e18ec8fd4ef9a09637343fa91f7109250247b24ec38cce118c2a1854926924af403491f723e203c407c8101090a09e48bc8ef90e02486c761943d1d813be677f8ef90c761cdc5d0508187e6199c23185430a92149c327934900da51148408701288247dca2394498892130c23b92dca88f423c8138f3f0c76158c8ff54419b4e51046d050819b3e4204843806923ee47c439b863b01e203e4242839922f22e82a22ced51d9e50f476652bd9a92350ca1e8d408feb1ec43fa8563257950f6223943ca8871c046494105820a502257bc57d0b59193e12b824304aa08bc2e794430c9e19548218af71b460824976464f8c9e4f346cd464f8c9e0fcc9e682db0416361aa21c2570486510c83882572692432c1178667279a118c2a485431b7e34f46dc94411b75510e1f99443048641e2814c24304aa40a2a21c255045e4d2433393cd08c60b6c2a485430416363c6c88d371b2a365ca20c4492879106620c943f900e13b2a1ec7010b6a01b429584c325224b7443e840d0bb52fae5f58be7065550d607480bca86312d454645db8b6a18ec2ed462f8d9618ba9dbc44f276d50be3808a88a2ef109c20f845e8aa7113c333821708c6019c9f780f101f2069c21091f1264245dc34083af0aa550b623b90da8ae3199c1059135008244a4231893b00ce014c0d382d9054a0c8c8dc91610ae20ebaa0ec4c31b75506e23b8f58a83318ec2da93b8a57b30e495e81bea82f211c20b92daa82300d43d24c938c76324a9f9c259127d4ee638187a4a5db0fcc976534f912e2142969c03525a545de8e79176a69319a498253358e6a1e9a996c44b26230a24481c90300fd4c162a58462a47f01fc3df87b70f621f0c91f92b8a5db096416d52d98aa61ad42d845538b6216bc2a9857ca5930d641149236a57b07c49da408b84f2052404544358872151c21a4c13829e304a2e8c4170f7a201c3dd88450ba14576380915c990f4a040a78c869e4b11dc79252b18d861b14308529d9ac212046e95293807e4a2e02793832622466a215c4390a8e10aa943c4390a7a4a1a24bc497251549f60279128993f) (ReplayFast.packedGroup 6 0x396439b8a6c8733199c9a49158830310ec0c08399120f031c87243998d2a03cc31c843b087209e4570847d23b211dc7a48f31120e0e62570c1810d2a03c424a843901e6121456f91590ca2397414f41818d2a03c424a843901e61214333864d003e2b7c0c092ff053d2b7e5ca849f096e2e2a561c015003a018a560d02f1c510606331864d0c061a5401191610b3e2ec40788495087203cc2428e5d003e06045608ac317222e645708b5f170e06ec28290409587127c5c48adf171e2d745c6850103761d5c82c4ac19586127c5604181879e060200fc47d2835005e00f801700c539760cb919a9767093c8e34bb18d2a03e407880f3087610e421e841f083609e40f8805b03c20b2466b86630b4a19345d882a3079e0f442908495090a18e45d98e5d216642e46fa8e691cc542ce7a490b308fa39a285cd37f2157091c127904e9cd314bc5ca4e5da09642ac8a98e5c976711dc5ca85350a5239a485c915320b12e565c384a517292ec620d8aa5a92a0a7234ac06703c20b245d886950b4a193415192512336059424a8aa48d2b2ec45d98695062a125492894b69beb11f46fa54b7a96e019a34ac6cf00ce335c020806100a2473434a88d4a96f07845d882c905352ece0338bb30ca227645524bb39762019c164899c97630f0c1e781a896fb2ec45d98b7ca96b52cca1c4bb397622ecaa59cb8116fa2ec4a594b818eb61d8c3aa8b8097671db45d94bb18ee61d7c5d854b38eb61d4c5bf4bb18ed22ec2a58c3cf23a152be25e8a9499ab0c7434a8490964b0d2c66a4b2396422c14589cb1309622c92582c75b0ec62c12590cb0316421d64591526b806a49ac03f54ad849e4dfa911c0352446103aa55c04f05354e4e9c9808e99af0b2466b53898a624e22956d2ad01461f743e8926685bb0b7439f526388a224ca910d22524c621940009220a47f093c13d923e937f001c4df54a98f86450aa53c27d046a1f8c1f19194a94b04341e54c218b6a18f46104ee5889a3b923d3c3f50f4d50be320942ea94700f49e054a1849e02043df87bd0a46201c904841722b9445611b827b24122f265e485ba892714f4268817300ee4e0c312861d0a36124c88a482d8c8e11821c0c82d0701155e0f485570b1d444e1189112a93f0d3c357879f075d31563b48c54a93b0bd497481f8a9371a543408482a0bf094411d905e81b7036406d8096a9331d4c52f5497848645e2555c1b315560caaa4ad155079e025a994c0412651524e21e93eaa44f14e4913549188a21182a47c6b1075d52365038a03056227fa3f1c235010104363f188090219522e1e383c10df9202e069880aa913001444e492988a624a2a43c23522f15216660823519510b5615282d497ff08dc5ff5483981208d46554cad995a09f41418c18995b30b413d8caca36f099c2b791b6a9030f6c477495187b62542a3fca39148a0dd452f547d8486321263ec25518f907060d68037038151ee11f9178a8f309749c5c2092715319e63387bc80d71374035418786da061c4294665847e1992a0ed41d1b7151de3f4818ea8eb1bfc3d2547384ae324aa38c7bd100e14dc277546fa29a13baa36c7b7275d51ae42d84ee8bfb082c2b785fca4d749ac3dd52978e0214e4277929710c9420612c9080a8d308e468e54678e3a17ea985c14f255a133c985546586ae0452a31c14f238d518611c835923b5517e264915c8bb71c042ed41f7867e07daa2ec70709dd516e22891b4a8b309647fe5457a21e09746235455a3d20b7616e87bca13700cc84d542380e616f40d69422a8a713dc1c1545190fa1772436c7e310d9513e8ef885aa88f017c1898bbc8cbf10a420d865ea6f7037424a51db835a32822f1c4cf06b206b42de823926f6476a0e0c2f10381041e8c58106820b041401e804f00c64e04160938285bb201c984417388aa05ca082c2dd0bc6041216ec2dd020906fe01d823d037d04160828e5497ff2ffc5fe832aa7170104887530b8fb621a4285526b908a103a896c391028d37d623b8df4a0534e2c0334c27984e0502792c4f5019931f6655823b1931207663e8c7f06551a1623e8f24851b03640bd4105809e01dc8969447270611441468105007e018c03082c908be107440e92930d0a06cc05f4105a88e0b74228940d225a40a482190e51eba00d40825029a0524c2a16ed383051a1144a06919b225a49ac16e82170cce019ca2680d9257a46e21c8c11507220e5416d544d8d921b3433c868515ed512e98582550486408a8bec68322f951261a680fca88f013c8ea9251018e44b48cd8451281a4bfc2f1814912664c2c8808f751f9a43dc2618082a88b041c085800d082e08aaa20c3df286b14ec0c951d988fa510238dc72f0e0a1c6a177c20910de07348ec82ef2869510623b8f68a87b0e4408a543b899213b2a0bc325062603f232dc43b0cb617e465a8b18a45f196c16b922f070615a465a86efa22216ba0f5c6ef03d60caa9a7c313282d192600381068b8317049a745fd8cb617ec2fe864905b60b5c2e293d3222216a2a0bc311054950062088413021b0434006822aa7d3085c32d8261286d4ede2a48462a7670d5c5dc4709806a1c249b1c70512152e9e2978737174d4d461e082d8a643118c8df84390a8e44f4a0091b8a2f316f48bc52e78e0a13ba8fdd32123f511be973846ea65b05349a8530ba0f6)))) (q (q (q (ReplayFast.packedGroup 6 0x55c5558a0882af0a9c16082cd0b2228cc52f8a830ee60774304858682a3010c88b813725524d4c9dd8a41205605440ab8a09059e0b047428a89146629fc2c89043150618242b1910482af0a9c0ab41fd8376410a0abc0b103fa477a0a8d353026e4eec5208043087a047c88b8139054e04ac05886671512117c231844d02a229fc2d1859514122a0c0ed854d0ea21e1454886070b0d0546228844d02f227ec3338a8905be0a9c0fe8a0905820b342ce8a3314be2a0c1d9832f0d8a077430493e310f62034412828b02ae05440ae8f8283fb1aa419881bb05f2206c3fd81fca40b010c88b82cf1412199c555d2a926a6410c5558a410376477e2038a7e9557030c25e89ec905711348da40e3823e010c1b58bad149e4d4c09580e323be297a071c2e1222e4d4c153836b00ea0b4416182cd146628240ec83b902ee038c555846502f2202e2a0949282ef2a240bd81772926021c2a085150a264ef44158a9114de0cb44f686c30c16202a8efc36b06da290406580c3277629aca1889ec955724341b58315063a0c9419480e308022aac52f867d06da433e1818a408e4709bc88b410d821a221a38ac10d10c9179e38a85e70e464fd228fc44d0a8605a40b9895508c2147c86788d4a3af18cc31681ed0b1d470e5cb8e28a357053c8c79294a2fb08f48f7516f887a46c2416c43b105945b62409316a2a703ac93250cf8d1a136457085208a3f147428f84db15c1161e322858710ee225285ed3230c8942e6345868d09220c942c94345868a4f52859c1e1296141ae173834506552d461e2819f02fd0dfe1e8923286ef0dfc1bb8b50a0d31a848d588be92630f9c49888bea0bf41a48b74b5386de0df41bc8b52a0b3091c82f482d889e20b281dc24f22d9081e12c8206927b112c49e502f84624e62815c43d27dd3b9621c8ee48ae7113481d446b8d6215ca070c0e108d539a603992049cbb1bcc21b4e298f6e4a525d9c53726652ec68c69294975309ec4814ba584f611240ad92b69747150ca494ba1889201bc4104b9d81320a649154b9b8a82430a5ccc44b23be1edc03e80010006484a42bc45310ad2e5611a8d9a972300040029230971f475c04c92e2971b00ec8f28563268622025c0c3e321952df62da931a96ef10a42fc4b7188ee51c494a4b2584aa2c8e01993449627113c4994b0d889e193497a4aa188964afa34ad06b0f8d15e612193108733151c23143538cc64c1214dc7010e0e432a0cec43908760e642a18b0d0af2067448380c7279a08bc556419d887215e42428b0d073211642a1854b087610f420d829b25fe466c027949502ca22cc0a4819d0082019c0f083530d2a007c5508b13214632dc65c91c096272e1c3208aac95432a8425e8b9c955b437c7af945521ad1a567de8f63215243b45d990e286a70d4c86783ae8537108420d8aad0ba2078434a831105352c3e00a920e8d2b078434a832105351a568d4811b03c22c9424a8b7d043a2e0434a4b05960a2c3c5b8876d17452c3e3aa876316dd2c165cf8b6b0eb22e8234ac1e1043a2c9424a848516ee0a7c31685971646512c5898695160a10345874b87849e40aa5bbc3ab16ed2df610893a516fa46bc33e868b0e522dde5bb8b22964b0f448be84a296473ef47b190a91dee43b45af90e2955b12142e881e123862c945c6805101e201840208b8704ee2b043978b2315592e3624a8b25170e1cbc5bb8aac970f4e945c0c59d16fb18b414f4b77a9662dda556cf6321b6432c8718b8728a915e6586839908b2150c2a58527087610e407991d5007e019c00e804f00a6014455684950af2069409681170e5e2df48e18b8121b6432c8768fbd0e0e2e1c33a4b8197022dda5bed1f7120d2dde5be8b83094a2dda5c3c257049642f2586c39908b2150c2a5843b087210f45868b8701e6019c09682c104e52e1e2938df51caa396c7298e511cae37cc38084c309ce217c422940923ce388c2ad80411276084400b921b0b612c361cc84590a9610ec21c843d170e12146fa8b8d161a29a25c6d3cd1ca92e2e0d38066970f0e6422c85430a9610ec21e80f323aa00fc033801d155a15e472a93cd161b390472d86411cad2ab68b08353291e0332553c481262a47a2459d19b009e4f6234ac485163a12c458645798d2a12942bc4695a3aa014424a80f30af212f4553457981e647545568051094e12545d443998302118a164c24f20c106060c082c90d2a016c0f8843901e61214078843b087a107c20d827907320f3c1e894950a4212542bc8adf13b2194414f45798c7211f423b8f491bea52b48ec43998d2a060416481e11cba0a6a0c0c5790302010421c869501e61214078841f00c6013c1cc829f0ca24e945c383cf11662e2624a8b5c970f014ca554b5f849e49521d2c3a5039d0e660c08041002e15e421d84390d2a03cc24282c507324f3c0e586bd0aea1a449958b5d95be2bde255849909622e922bcc1810cce49f4326829e83031a5407c843b083e106c5d881810af2198c3268b5f075e2d748888af696bb1a443458b5c96bf19fc33d8b5da6562b8428d457983021a5407880f3087610e420384850af229b623b90d48af329b446a867f0af22d7476190e496bb2e6c25b8b9095c318941e8874894db107c20d851b15be1e0c8ac41818d2a10e40798485087a06046fa8e550cc619349e58e531cb6) (ReplayFast.packedGroup 6 0x437a1f7cf0505163c4a1f4c4c921ad042e1f4835902161f843d891db21ae1c148da86690caa44221f4d353209e4154382828b20b908961a08043255204e408f80cf025604dc88b822f02ee4d4c1ae837f194a447c42d822527f2413a112c531194a1f6c434911f10b61f843d884cf029e0d640d691db044a08ac13c84130b66142c39a93f9276243f21bfc43d210a1c14181909686bb08bc83d835d035a41121aec451089a0dfc1dd835d029a3c121ddcfc902aa3a7a1bfcfb908a21134227835906ba43cc82a91031e0a232c8c591ee86bb0d642278ca50fc21ec465090ea82ef0d747c2817720221c1480f86691016405c1bf88cb223e0ee642d93f886ff056c75881051b090d769a98707213a3fac7ef8f810cd2202c2db81ad06b2403c11584cf100a1f7c085815b1d5a04146c14341826e04ac7fe8139026e430409b80432552431c08f80cf1f5a1c0486586691016430c0a790c51b6e04dc9a99039008641b40d692a9218e16dc6668ccb0cd2445c1178217020a46d489992771dce111402483ef276a024a196c80b21950c0e334845e85f3144c94d42f78d221a2c270428b8cd2202a0c3d43f110505de86391371f09055e62c901a82a319ec345857c81cf1e7c2a640e3805606cc348868b0ab23be206ac155029a3f1a067c43d023e010c88b8139026e4aa49a982a7025602c403a80cf0e5e455c3a8866901aa039c0a887310dd6038c4828a8715161bb43c8844d08a229c4525817913ee14049dd90c306da28f2071c2a70e5e1d440a887310cd208bc0bb82c101c5054635a86ad0516293453e832f030d038e39786eb0dc21a2c07183b10766288a071c75102ae05440718a8e82af0bdc0ab8a3105e628b217bca8f150a0bce2ce91ae82ef0f543978669054e0b640bb828b0e62038c4848a3f0dda4f541898311228d0a2e35686b9147d05de3978751065e05dc39886b50d5a293453e818790a60db441c82f682ef0cbc13c872f0ea21b840bb83b110a60db441d8837218e206441382f705e60d740d692b90b6e1ffca0f417781c629320a8c60702a1039e06a83d5027204dc02192a90e5e19a43a8843d023e455c9a982a7016201d436880e705b2061c1458177140222fc45688a7112e205c32292fd0c0a06ec5248baf0d6a1cc434586ee851702c48ab818706760a2c1d883b7146e294435c86eb0e610a2e39787510516239c17c87310cfe1a6433e86d3115a225c32286050b9a0c0c23084370a821382181c605089a0dfc888934085f3239c34586e10dd61bb4521844f02a244443038a3a85174f541898311228e117a142c6052221061e3978751149624140bb8a3d0d724f5439883130622451c3764177867605da073c0d5067604e409b804325521cbc3348751023e455c9a982a701620d140738a4b147a05de350818681cf4d4c09b83450086445c16080d502724aa439786690ea2047c8ab82a7016205dc19d80e7050a41a41b68a510c16288a142ca210c16290a073c645112a224c45486ab0da622fc3368a21077a290a06ac139026e010c954872f0cd21d4488b9353054e035416082cd068a289452d8a3901ce297445f88ad112e19143058a6102ef1dfc23140e78e5e038e3c8846281ab04e409b804325521cbc334811f22ae445c9a980e301aa0cb419f833127aa28fc3c98a3881c71cbc3a882a71406281c50087810586282c4ff83bb02ed035609c813700864aa439786690ea2047c8ab9353054e04ac03a80d514b6291416c80e314ba0a1445288ad0d56225c07386450efe0f4430294932469039e52d88ef0ea229843d483bb0dd215040a8860714b24a7c99c80e714aa14144f88179079e025464f802c81cf14fc01680e709290a1645f86d314721a7c0658a5281c7296c3978751087a1dec3c88a612926118452b8921089e11443458179222227c452c93bf0c0e038a06ac139026e010c954872f0cd21d4421e811f22ae445c9a9812b0f020b0c3cc8ce30f26524c230844f08a205e406a8a8713f22a3c5188a730c1614047838fcb029a406206ad493087a047c095846108a205e406a8a2313de28a45108a35277e080e14288be81ab0a9c06a8a51149628dc30590bd117d03560ec9493087a047c095846108a205e415382e10772035453889f715164efc4638341095a27ac0628a6881ab0ee40ec80d502ef1ba40abc60b02a31cec071c645112e232206aca43113222fa067c043222e04e40958151151a055c3338a8901aa033c3a887710b0e29d206ac33b067e297c1668a08819f055c3338a8902a22a343608043023e445c09b82a70256164445288ad112e191430280e314be0b0c1668a3314120a2c17c860b03b2293c5418a9105c20ee41e3881f019e05dc4fd882b01aa1d3c85c8a6e81c70a9c0ab86671512010c0a88a8d0b2222b444b86450ff6445c0718a830c1228cc1608a0903b607ea071c2a702ae199c544804302a22a342c888ad112e191430288af107a047c88b813726a6080c51982c122220a2c33e8a4f10a60ec452083e707d2030c18189ed06220614071420387aa181454482a704f2182c16c8a91040608548858593149e19f442990ce8b231b4c45f869f1482032c53542f983ba182417c45879056153217cc645112a21dc45485830cde1b4a071c0e313f50a2e5d683c926a1055e021911702a22a3481592051512)) (q (ReplayFast.packedGroup 6 0x300c8158cf4858b32dca3c82091191087e65b831d020a0c640bf805905d20bb48bb8115043e30b48e18c5c843f328c11e8279224e087c117823b04864e2c64c423da7de1084227805908c61a4c34783190c6218cc251878d05b2085c8d7421f85da0ba418e8105063205fc02c9177022a308c81b8c5283a71d04490419f833e025a02cc2c503a6087c6618cc100b208bc11e8c89193a090c1208c01213201143f285a1221d08f60e982c5043e330c02c823d1939087e162867f03a7016410f81d30462196465441d3843e074c32c9042843f074c02c821f049208dc642421f83a601641658c9883a7074c8b38659058a0164a428c0683a701640e9807b0b19074e44b821f00b208bc18d8319061e0bac18e82e7115e16842bb81d2915f0164117831b06320c3c175831d05ce072c2bbc04517fe302210fc2c500b208bc18d830f043e15da44bc059045e01048878211058a016411794852702301a2c6c24f29050b2e1188caa858b016433082cb058a1634604823d17f9163602c8661058a06d463e42c58cc2016411782c519324e2c5f642c58596016411782c527162f3c165805904862efa2bbc6930d020b9c2ba81cc8597199c9a990430596199c02c823d19510b2e33386611a110b16a3e8bfa80b301643338059058a041444b42c5915e01644f586930d1e1a0418c830f1226199c33086690b1a1d2436c82c5271615dc6848d0f1d862c6c58f8b1d0c1e1d7c57682cb16010b1602c86670cc2342402c8667115e0b14614828919510b1602c82cf05a20b1448989eb0cce0c6434786690e92198447086930d0215dc761830f0d021b6459c8b4716921d7c687491380b2199c44b48e18082515a457c0590cce27ac68548998a5a141a0c0c4512706060422e405993d6016418c831b053a4e0c5ec48958a1e4c3202cc059196d1cae96a888a8cff1964660405980b20c6c4f586930b25016618d8319061e0c7402c867f0cc62faa33fc059178627ac656805906360c644f582a317e22f9c32c8bed0cfe1cac5df8bcf13f20e145e5472ba92e2f3a33fcbed17ea1a3c3408319061e2f541ff872b11c1016602c867f19d11a86340830f075d19fe4f58cf50cb2323c651838519dd15c644a938080b301644f5804113ee443c2f78899188e06d418d831905461a3c340830f05d20b9c331859f07fe1cac2b8867f15922ca45988b3b167e0cc435388ae8cff0ba41738913066e27ec5978b35169e2d341b686a10cfd27ee19b82e905ce27ec5a58b33165a076c1b886a7293927ee17482e70ed231548658371164d244e5638acb18aa2b322b8c571055a244c66c8283183d15c618c868f0e920ba4173857117062d6c5c28b6516f62b7419f869b115f0dd433fc1db293915c62b88a5f03b20ba4173867f16ae2d8419886a706ea527233fc69b0cfe1d4c3fe88af27c115c617482e715a22b5456c8adb06ea15c244cc05913ee010488785ef0ab609944f58639113230b46158bf7183216f466e4899994627ac31c8899181630242de92cf28a122664f58639113245e4688405980b233a23f2c04504ca1f924fcc43d272123861ee8703167d166e141844b272501664f5859b0b42198c32c89f904220c6c18c82a3063a0bb402c8cb7195a238c47081c7141927e618d83190d1e1d241518cf513f233bc2b18c8e93f329e4515860f1501166e2cd858c93ef0104627491385d20b9c48982e905ce0dc41bd8ace93db30740c4936e93d7193467448cb8ebe2422464c041188d226660e887d110e1f0c3ff87c117224d3244bc31b06320c3c18e8bea912b04c4137489394820db4527488d8dfa246a07fc0ff01f9214e1e182cb08091bbe3778853048e08d48124853a06608ec831483d8d7a15f241cc3c709451e1e1e3878708091f363e187cc904f16dc88a482588ee299a406d05f04922032360c0310d81206e21393a8903342ac72f82491c49203611b8e1e886710cc216802c8fc31cdc55b47a9a7a238323c2cb8720bd1d3e0ad91b28ce30c9c33846ef9c8638941188e348da3107421786008d831cfc92d80bc895b12b448445018a020efc39e469d884a4e32305c64527d50ef630583bc8d172234863467f867e07640fc466f888617e2322c41b083e1482304c23f259116760d881ce8af3112c2da85788403199c6e240ff81fe080493b45958ade16c22c8c3c30d9a07b481640c3818606822c3c147240604fa0f1c3c106c9077e0f181de8ab305345cb94768a7f1c04485450582aa49b4a079388892b51d4943446188a24bd2209c65d218d0fbe0aa8aa081b7115c027809900c2018ca4a80db273d0d160e2834483bf077c01643e989e612121bfc69d0da50d762a08ad686831bcc3a3422580ee115c8a54177812e015424a410ba556229a067c12b00864aa409b8139222e047c11780cf068205dc08587030e0e08941f483ef20ea445c117835d06fe20aa1aec35d21a50fbe9a9902520a63afc334880b2096133c224935687d30d04067810b0e0e1c0c09c945b06ff19a486d435d86b232940d6918b25f508961a080cf02161c1c09c811f1f65042e0958043255204dc09c843d023e445c11780cf068205dc9a9835d02163f0438283031fa5042e02192a90272047c0678341025604dc88b822f02ee4d4c1ae822506fe08bc1f4810b0292053486b870507de255416290ed1016) (ReplayFast.packedGroup 6 0x25464ed875913ad1d9e3b489088ea7187c2c545118a22123a344c32f0d1118de21784250efa0d2c42986368da31d4c484457b881600ac00c92f90d5e15ea321c42f085a0d3ca458400897712ec48245c18b821d8c3b689dc8b8327543ac89d2897724243b3890c859f055493041cf9b962b2c72d80350b8242a40e79049272e1efc16790ed0ac6309483f42cf9596396c564900d0b8212ec67e8cf9059e10bc20e8a350bfe196487441cf959240345658e5b0b8212ec67e8cf9039e43b4368856f21d1073e87482cf1596396c564900d0b8242a401a934d0f76211425d802b003208449b981cf1ec6156c48f45c18032008489990e88977294485482cf1592432c20189508943102448484bb0942234c99588f6859f2b2c72d82cf19fa33e456480192516372a167c2cf21523bdc11780810f6e43a42e0864d0cb243bc87692cf20fd17062e082cf21522b6411780810f7a201c56a841d0c8643b456d90e31fc6436c23b8fab099226947de81210909190e77b8cfd19ee33ec67c822f01021eec42287bf0f6200d456a836b085e10742048267146a17e4824907f13a6156c8d681ad04f6103c370822708ee11ec23985bf27ed170616790a91dee33f467b8cfb19f208bc04087bb108a1efc3d8803515aa10bc20e863915ba43b41338a350bf2412483f855b2492103c60d864308f611cc2df85c095bb18e416790a915b208bc20e8adb21c63f8c86d8b7108ee17549354adb9dee00d4224923f20fd2b66564900c95ab432c564900d15aa0b3e00c8021156e199c16780631bc52b562018ad495af07942c94ad19202181c4884acb9b962b448658137027a2b2a568cac9201a2b249c08ad1273a2b56a4090a895a34e0420e842515a20b3c22f4ad1804200640314acf91ce0db44754719885e10741308718959b06b42de8e6895932b246e54acb890a23cc23e84771ed92b2656381a3003200840304ac7883a109422e44ad895a23e255bc41d084a117a046c00d0012447c3e1808c8e730c5439c4aaba4d2250a544c43b0cba2a22046c14d01192a262a59490950b01042b78dc494a3432c12590a88b3718f4127859b050600048a8435186a2294240fc4f9243d1df61a582d303ad14961ea863905725232257d15f095e12ec58842a18efa0a820e5c20d0082019c00b834703950ed603c805118a103761a683c30d260cac06e852485eb0f141e18954855303441da881e836f1a9c0db82f525d20aa21d3c79d0bad0d161d383448c570e5408842cd86960b341fe41bd837a18aa154c2a927b9186e72e861a813b49ec04e4a838d5206eca4e49a79c96269a540c62d03da18ca53fc25f2701155e2ab858f081600b253ec3b303b20cdc93942c984860b2253cc53925cd29ce29880eb251a001c8c84a718cae519a455c24f04f648fc2db80050002089c88d936e901b4e0c0f093128f0b20343c28e3b115638aa406c785101929be2678ba494b311dc9354a5183c21a4a527c2670bf529363308462949706ac64a4a49a29e16ea175c47105d506060c08462948716d44104a418cb2118a51fc0c7218d28f69a69123228528ee21d913a82ff0c54188817e8beb17ac2fa84368e3328d42ff46d1946a099c3684335866a41a2387c70f0e32246a51ac7170e4a246a516c4c30e02497a0fbc1d9055e07da44fc1dd0c1e227a515c4c3088e4b7246ec48109d2216c42f8821108a16cc91491e6909b237442692eb09d5282e38091c50a7d2826127913110fa221c3e187c1228600049a64a07849242623d4c7a91c1d280e11789ff1c364e046c244d9889a136421b4a01972e216a36cc43b0cb215b436c85fe93ff08d47f449fb8ca247224fbc44905061cdc30c49eba92a05ea489c43b2289238632b924a9193130c90887010a564b6c44148af887a44f206bc0d701f9225e2db8241232d0e262ad8388905710ec8a047e5846a52249ac478d8e0e4cfa36cc7170d2d17f612e85fc8337066c5de46b3869e1b62350c34f0f3e523a349c3cf18811a26353837b05e90ea635893fa86c70ea48c4411182220d8a33fc6b306920c1a32fc6a903764cbc0fc458d8cbe4f222bbc341234217fa279c0cd05fe05121fac3f500a6014481043f580c2018c1029120879708bc175c55b24d50b2e2798482858b028c93c423d837e2f6210fc5b508960f2a0f8c23b22f106fe10f823d058a32dc08282cb03e230a482183f519520a240df82ea87eb0414614844b2086328c2de8c0705db0a24019823b12050bae9878d08859732dc18c821f0c0a0c6c08282a500b20b5c11782d9047a0c3c2318067034e0b2c200825f180e30a48bc8ca8859732dc02c8463034e45dc082830f063a0ba41fa85410a8e03f45a880cf0f5908f61628cb7043e181402c831b06321a2410b823d08c650348a382cb23710b1665b821f0c0a041402c831b06321a2410482c523720a9423182cb85b21e7c350423d8d261a042be8cb7043e181402c86930636085c9fe421f847a087c65b844d281a33ba11ec21f00b2464c02c821f196e15cc174823d05964e2c104822f04b245dc23180670a4e03a43d68149180600d403f87bd0fde063c63842cb996e087c34986810b9e15f4165823d00b215cc6038d01164a410a165c0590d020c3c10b8463163215041d7423d80b220ac10fccb7043e33d49f7819d0479087e6728cb7043e))) (q (q (ReplayFast.packedGroup 6 0x6e620582f2836f2434069c1d901a612ec0e740d383b203441a480d3085a102421281b706960b4c3be8739080a276c1e2912f09220d3a0dbc1d901a20d240db82a9069a075c33381b8836f0764068834901a6276c0db89670666214a0dbc0d303ba07644a681fb12ea276c19f805901a20d24161834d060a101420082d106d606dc4ac4305860a1aec25889aa83f7034c0ec89db00b203441a4842f085a0c1c35e86fd12360ca406182c283bb076406981dd13b607ec25e892d191a0d3e25289b686670d34161c4bd12590776068834903b207741a682a9921212f446941dd83ae2cb41e386550e9a1d24772916283b3076456e81dd03fb0aa459641dd83b22b74068834f0d920d2406981dd0c86100418c83c712361abc0fd41dd83b22b7406880d303ba527c0fd41dd869203440ec834f0f0e1b24153823d0e32077456e81fd05862cb4357916115b107f636482a7047a1c6416b825915b62cb20eecadd165d07660e7802b0032008401481dd01a20d3c0ec81fd0552016436480d10692034c217842d03f625d43588307111907f60688349078e10041cd88e683b303441a7834910a60aa406981d908e210340fd8961078e075c3be840105a2251c1b581fd12ad0766068834f0692214c15480d303b20ea40fd895b078e075c3be840105a225041b5895303fb0cc40db41d981a20d3c1a4885300b21b2406981fd074e246c0ec8643125a246448a836b03ae0cc40db82d1122d07f6154834f0d6207f44d041d9866603441a7834910a60aa402c86c901a61acc1d3891b0b32190c1b588db03b2273c4b081d7036e0b444ab41d986662a0c0ec81db12c50d2606881a5158d0ce620486b109110776482876b11f1034606888ee830b077447140d3830a034c36881ce860f0d0c1e0838d08010c16217842d06460f0444642e18812228a0dcc01900420b82069c1b91352061406989d685c3018c6e241b9830a12c44eb4185839e06e4170830515ba0c1c19c949f03090ce60e782e1060a2b743aa81b9293e2662183c9a90eaa2692182c3050eaa1d5c4de430593a61d844e042e185520b844e681b9069e1034a4789a885c30aa40e7875705c226e456e89a1060a4eac24c430585522b741d942e1839e1d5c0dc834f081a0b84a47899e85c306e41a787350056006456e916112d20b840d3915910a6276490d85990d3a256c4a089a30c1e06ec82342e195ba0d3c4b481fd8056006401089d92436250403281bb1b1906e639a80d1039e26544c6875515ba26444c282a9131d03460e783d501a21cd43ac898d12a2170456e82a91352061620689cc81a712f40c2892a81a3034c06889d7097a129449593ab1369061664684a51369034e06889dd039e102c204818518de1abc8c282a9129645cc4e8877713a60cdc15c81db13021b1428893fb05c20ec44da892b01a649ca0c2c0d1039e27340c2877715ba10344d4418581a227740dc89d1139a102c20481fd0b4a252c20689a90d6245cc0c2898083fb034444d89cd0056006420689a90d62175c0e88972837316643a94185875224ac19c8a3503b60db454140d1839e102c3b7876701a206144e287770c522b8415489bb0cf61bdc4dc85d712f625140dc8371066e076c58d8a8312de0d240658305074a0c1a0c2c0d10ece2b740c281fd03f61444570867b27f60f9448e84a713350f962068925093a26ba0fec185039e1db44cc4185839e1db435793fb055217044d289270a222b2a068c767039e1db4068818515ba0f940fe85c1055207ea0fec1cf0eda10bc21285110a322c1c58e867b27f607f48c282a90c6107f64cc861f0af610344b08947138e24944d781fd12f915ee4ad8941134624744cd897703fb0ab436280d303f90f9663781fb163a19ec58c8cc883f7273c20689aa830b073c3b7877712be27640e78777128a06e419b81d9055a16642cf89bb13724d7c43d87fd03f503463b381cf0ede06143bb895f126e27644a280d1037306e44dc82a98bde0aa2068c2ad039e1ddc4e2840b081216644dd86c516360ea4358892322e603444bd81fd85c229f20dcc55b128a00ac00c889b03a207f44b741858ece06144ec876715ba0614593822f05520df41f28599037225844a38337036e45844b841b98d461764206895b1282268c155833703b206e42a792e487cb1d9c00c802122b201946e243b3934212cc49242a998de167c2bd41858ece073c3b6840b081217044b2893915ba14441d989a513621b1c20689c918de1abc4a493fb22e60cdc0ec82ad124e25fc0c282e106e20aa41f24b27964e1d9a597cc6f165b23cc594c40d11fd2c9e56e88df11e6103447f85ef8bde15d256ec40909ea2b7258fc097053d2c761e993ec9637073c3bb899f0b3e10344dc4b1998de16944ccc9c9081a26924c6c9c5133226543ab898c8eef2c644e9877713812c663b6876f137925464a887690ebe2772576c6cb0dd6016448d457588161abc2cf8574893312644d743a5805600642cf85a507491d9e3b381ce8a2310242884add8d62120a56dc40b0d5e15f256cc40b0aea15f42d1943295ab1ab43758728959712744d84ac9885e1094528c3c320b5146628a85188ea7102c3a94973929627340fe8972833f0084212819e8c43102c3109110938b27144ee8765138127163b78759138928d68b0897293ab2694165c6b70595) (ReplayFast.packedGroup 6 0x1d7c54640b9817a000c05c41c984e62a620e2c01907a207aa0dec019233a397425141bb80a607ba0c2c253140d042e1ed89c281a71c343d993da81a343dc856863d21f1030618a8ad28053392c5de40278d360cec08586d280434b148b28bb68033006455b802703fa0084013c029158d008659680d30032073c4658ab701821ad40684019958e0064060842f0816102421287510f2a1e443bf80d30042160431681bb0676061417386b9037a24144888ad1076e009c1f3836b038a1c3c34b86e10de21cec47588c706de22a446f837f056d071618b8cc51a1a4f54105864f039216a2013c8370d5620ec45480d3076e06ec19d802101822b1c3ca87510da619b434f873b0c0e009a0dec18501a60304563879500320aca0c2cac701821dfc48881bb004216040698ac701821dfc3ca8751076e06140e282b50dd224144738ad1066906160dd8751037a239c10180d3076e06ec19d80210b022b1c060877f0f2a1d444828ad111d61cec45f89310ce622941bc887311be160c1cb8184837b034c1db81bb0ea2239c19d836d126106ee56380c10f222422010cac701821e44484802101822b1c3ca89048043008448086cd050a06f40698ac701821dfc3a8840b0812244447388db076e22fc97088ad06f22b3c3fd88df05d21bc41cb869711c61ad40dd81f6837b0a1416386cd01a62b1c060877f0f2a1d44217840b0812109417085970c6608f438982c111ce23fc46f837903790b0606980c1072e0b045679098858f034c56380c10efe1e543a88019085a071417082b51222239c30283b108010ace216834503890a1656380c10efe034c36686b90816102417386970de20acc3708751058e22943558911077a1cec14288e2858f030436686b90816102417386970e22034c19d87510da61a7c8b188f280432b1c060877f0f2a008448042b7883a23fa15ac0c111d624141cb82b111c50ace1db83b11305071646f82b7120906e601a93ac833f093450140d3803223ba068caed122100ae18b832307f900a606084090595009e20489d48033030400c840911e61adc27c84828043102c013858a80330344060840b0056006420480210052034c0e7819f0d961bac1e381c511f20acc48281b90ee21a5c35689088567030437586cb0816102402c86970d5a12820e2c0c1033e034c238916b11ee0acc48281fd03890ace060819f22d623dc1e380d30dd61b2c068840b081206e434b86ad038b126c48441b981820c3c11e82a7056a0ffc1d088de833f034c0e780c11222067c482875b27a624220cfc47101a607f415940d3818200ac00c802100521e643c984ac81a311c4060802b0032008401488db01a20d2448880d3120a067c3cc87930789067e06081cf0eb624248c085a31659034e06082d30f2e034c59640d191b6030420581b9234e1e5c3c78637039e242406889110d3a1d748d4819f11f506e646d8471085e10940e2862d03720ace2588908838b2b24159834b018210bc2058021084a1e049778405254a46a40e242b3885e102c21282d3058e071631891af0b2e2cb20dbc23f2131034e2d085ed0cd5034606083a30f1503060db843101a62adc068830300560064010842500521d4446d890d0916238c3108901038a1e6c3c1879d0aea23e448888ef11fe0acc19b86a311be0ce446388770db618142498339118a222440b86e301810ce61c683c126cd030638680c109c623cc19c80b101964f6c47341c581a2236c0698ab7121a122c47181c511de0acc46f875112121a6c19f86d3114a1aac1818021084a128447d878912221b8c1db873b0c0a1244249c37111d618ac58f449191f61e24488848b11c6188448087510d360cfc36988a50d561b8c1db873b0c1a4d9c15988a71112233c386870b09864a4443e885b226213a42ad8b28838b071455b448b805600640108029055a23bc3d0879d07890f061e088d68913377c6de87071b9d10c655b865d036d034e55b8303121a034c33190a2878313f427f83c111ed10760e4841c8377236c47381bb11fd009e2178019004e008421280291502155c316442d91b6241415c88ee883b102c41e40d181a22ada200c6e9066b47cc45f42e188162b5a068c90d01a210240698ac70a8e150424780d30f36100448480d30f42034c3a884a5096226244cd82e1090a25ac058837b0669100600c802100c237121f2c8d501ca14821e0c40901ca1242068c5a501a206dc0e2c7a100560064010802907890346068864b0606008421281c522aa52544ce41c591de0714068864b0cae1d442d085a50816469c181802b00320084014890d1202242447f83c106761b4c4528873053e238c44f89110f120f1625088f8838b16941e281c511de243447381b518aa24221e2c1b50b42169420591a701a21d444868901121223fc47788df0d360cec2ec854f0da621c42b34303921a034c20e842506050f0620586990d461a6c2be89ca86630cc432f43b38862188a0c0c18125150e9e0c09354874b0414406439b881213621bec1051b6d0606459818086ef0df41bb42a980620aa20ebc0eb03ad0e363ab850083370d340cd434f88a24c021a4c3c70915034e37f80d2866711442494307a23e4e3a182c63f294d0bce039911285a300c492b42c3a37e46e2154c257283107ee3648c8083bb111c26641d9a3da4a4a0ebc0391975)) (q (ReplayFast.packedGroup 6 0x1b437c47099b4635cc6198dbc8dfb1ee43ed8c4b00f91bee6c890c31b421bac6b846f98b7a08fc1ac94a48def001c04746f5a1860cec6d046f1a69e07aa2cfcda51b260bb62de82ec86cb0d9437c859e858f0b1c40146e98dd20752376d2df0fae4992375c4c90b7a01cc8fc94608dd30d6438a4189a3ca062455046e18c7a30841418887102a30ea36dc7070ac64b1436d8849082e2f4a36dd30725891b66296815515560fba317c62f1dd91b4e12194548da3195c32746c785123cda35ec7030e0a42ba35dc4c9262a4a520adc15b01464b4c436927e8d7317a41a446b79da209f478646b5849641ca359c24f24d518be86b934d0f6e1f0c3df888f0e96336c31790d68d63093c32b807e8d5f448c55046ab81221a9e13d82831c791a2e474868a8d473b0c53341f58e6e07d232bc7bf0cae1eda34fc28304f641f234ec70123d20b443de8417287d1a6e13d8283210d18be66f862e8d330a24717462f8096436201dc03b0c5d1a5e3e893188cf711dc20c46738992130c7da467181464e82336c22f11b9197e051911c8caf1d2c44787c30095193e12791e88c972e5c3db93d68c6f14c431b46438a6222ea31bc449099e038c4a1462f8ac631cc962462b8b6a0082314c9ed10fa002462f46279ebe188e08b8fb88c4311dc91043b9972e0ee22f6c8072415172e2e583ee8a07140c2f6461f9abe03ac6c2461b952612f457740d38d4e034a281c93d0a062a820bbd29b02ed185e1ff803124861faa30ac4c30b6e2e8210dc1551181077e0ef821a8c1f130c5d9417f82fe2ef2283d3a30a0d0b3e22482ce877f1124455430d829a250a0edd04105e23d6a025c24f0c7a16d4141844b1412166c8a1893d15424e6c30a81db26c2012c1df830c8c1b00c48a945cb8f96087a2e2c27d046a126447245a581464a32116d295229a08b22a8cbb11825144601a933e86830d043a386f506910f665d88510857f470c7dd41f584fa07d215bc0730c7e111c15b41f58b7a169481741f3849617120aec2830c7e111c39b800f048e4e5ca0187bf0f6e07d40f9874b111e1f0c15f85cb0c2e2a841ec86c50aa216140ae830c8b8b465404045c18b7a38ba241c47d2136496c24145a59122185a2c9c2510e1112be25785c0839b1ab40e685a48a4b17142c9420fa91a1834292820e8c1b296c1568a2e8b3f167c5d680790691106e20d8b768c0f08449944553994e154a2fac4571739009e3b480268acf09442b345ef887e2382157c31b055d15a62b486d88bdb01bc52144f3808e13ca2f3c0590bcd0cce19985728baf08dc53745cb8c7e27da10fc06f043d0abe1928670841f0abc51241cda2c20cf410781cc8b832c2c54c45a5913633240e6437b86f616943b98763151d16a64f08a1b096a28522d2ca870ebe2a2a2d1c0c12891154e88593c7175902f6a1c80bd293229721e9c3d303790de62a9943886e70de41b9932486f328dc1bc8a4486f7296c52e875b14c10dc6a3f889306e20dec51b45a188ee3d521bbc5a115e60ddc5ac837316c516861ea8b5315e5167e37d836487bf1c1441783df029251941c3451182aa14422cbc9eb012d162e11785fa8b070bc423c80eb0d8115ee3de88070fde1edc42a8155089215ec91240e38fd61fa43ed87c312b9009601280e28b0305544a1457d8a6e03ac162422d890208b492e454f8a9e39041188e328af7125c44c4575a3ce21848f14567848a08e4717455784da17ea2a7c23b048e4182290d14d241514660ef821c868b132499b428f887e135c11240f1842e44d403491cf237e03c407c9121051e0d121c5c3dd0e0a242c419838a845b08b427745118a661fca280d36310664df227fc531131513a620189f085d710fc2fc82eb09f513662ad923884cf084413344cda38249da25dc3e30a72064a258c079015600b2256cd37048a34f2250c243093f093c6cc41b7893e06dc6cc449f84962e5224cc7b910021f92249caa522a912463938a4e891f13240ea44258b8e1092234c469091d02ee05180ba89173b040828d9089070bc405c446d84f63e82205d0af22ce40ca0e9c40b03a510de01e93c1028510ce1ac8a468863353c0828e7a885f0d647fd442d88da10ca205c4530815109626d8348883b194c414426784ce24fa205c4db0b960d22204ce8d023e3a82200c7db100251121ffc3db19650ff61d890a907be42621f3ced11dbe40bc78643c589a211541a443c1a57a0b0a1dec52123a2146a1dbd02f21090ed600a91ca87630f6c5c0438b848a0bc4382838a81b700f406d429385260b5c16c83eb04e9006600c83b4874300642fa43978032186a1c6c019242907ae00c81ea81af006406b41df8032077a112c01904490dfe00c862686df0064409436d80321bb21a4c019086d02fe00c80be838f00640e3402d803200b21a2d1cd22b50cfe26e943c8187030c900433b847247ba19cd37520510cd62de827d04664e84264800d1cd10c0e1e791bb05450b8637d836685a7195c92042cb842a4132163c7d101710b06366862e838308e40e0409da5120272061c0ef01850ade2de827d1a0e0e7215ac1e50b2e265a159c9ff01010a161428ab115720abc55f4285850a2abc1588ab2850b0ab415c8aba8407132418392c083fb0a2483241f7a8ba42620f7c47708fa3d220e7c1cf16f2127c5ba41cf896e12945b940bd8eb2) (ReplayFast.packedGroup 6 0xb7c30cc6190f261e86a438fe88f2707c47f346199fb2521c7eb42df8a920d4c23186390cb21e4c09a80310896416413b83390f420a0c03f8a0f0f7e1edc16f82f10e96223c3e190c70c32012a3d0d0a921320aa485247938a92118c32c8353006204d4560807f0f7e148c822904928e640e2388c2170e21120e07484828f0315249f347718676085c30287118cce019c23185d10a92505a36ac54914990cee27187b30313112c3c040b582b60a1409382d5031204e409e818301f61b543c9844b0c0a02d484c8d551ad61dc419d40b58f4203ac05a855908fa0b1c6b340b585e200dc0758d6907ce02d43888db307fa461c6d747a19aa63534122814d24e235423c9c6c71b1636242ac8d648dab060c333857302f2355c07589df02aa05346b846c781d6353a0c4c2d503061814093881302723b9409e817903121964231829f0a8e13d414383fd0d8e0a0c51246c78d8e05540a68fa68d8f2af455c847d0d8d062636a8189218e3ee432fc3db0506156425c93768313197c86181550b9606242678f8a8cbf18f41418c3b0cbe2ed440846d5a0623d1c23e86d48d2b0dac0c1814d13de269c51243e7a8121f4c0eb42d587ce0b54778455987b605342ac42d5827a110445081270272459c851828308961e4c31e82d48ab31a5455044e58a6215621f3c4e50f421814821812702723a7474481d70faa1ec41f347a189ca049c09c904321461e843e28aa1029a3eda3d0c7cf100240bc7a081d71f391e4e7ba833b1f9902d60a680a301691b567a390a11f4603ac3fd465fa0623e34820865f1e5d13963d08139027a439476184e485a7199c1058041226a44cca13846300a61504161921b0daa4fea142ce5102b60a1416947838cba4722142c2851a451c9ea5a837721950a166f581830e4e39543d5856f0cb208442ca84910f263904302829f0cb215cc0c18e5302aa0fbc29882850f8e05e43f781230f051e4e32c84030f26106c21547ab9caa1eac1418e570c7a1f3472983ef0f921d2c61d8e4d0b96133c0948e008f9b395c141844d0856396c71992cf046e203c2dd47ab9c821c9e3028e550bdf082402086672266509c02985d085a70b4c69143038cce15ca169c15b0e4e37ac72a87cd1c8219642b982d308560c0c31f8e5a8607388c141844b1ca6396c0aa83e30a9e4b42169c6590ae6109c21483030c7e396c32c85730872151c38e82d309f64f94729815507de14c43e387ef0326063c1ea82b90f563a142538ae286070a0c32c844b0c0a0c0c7298e5b07c61cdc6574303885219640c185470bde08bc72981550a622b149688b4506060f6c0948e4c8f9b390472a87cd089a10ac7118e570506092472d8bc923c91f367118e570492394c2b192a307dd1c9e393803f1caa199c10b913300ce014c07b93208e4f056c0c186051caa199c10b8067282e1746161835526410cee0a681d70f9a0242163c2f1058e0cea0adc7b320061f943d987fd102e056c76d812b0c0a12140808ecd053e09f4513415b82b627e48b39169023208bc2e8844b1b5a0a0c8b78dd11b7235bc6cf8dcd0b6a1c9a2e8c04502560d4c108893b284e45bc00b85d126f6486c2428b5c82b704ac7ac812b22de04641a9882921a620bc86b865908c6149c7d9815b21b520be84f801f0c5520a6095811922de40cc798904b0cbe3e3a40bc7e50f66370440ac667042e174423147fd9ca21ece3f287fd0f6518ae31e862a8f6738547558ee50272049c7bf87b308c6149c2a38f23200a056c80647b38cc6196480490050f6640323fdc0370ff51e8613187a09027199c067803d042e44cc03383c180a601441e047fd82661f942a48deb14821f943fe8d228d330a0c34c47fd8a923b941a98e531026388c1088041284e24ec00b80f326f6486c3fe48138a92118c33386391c8204bc72b862b101b11f46f947fd95ee03a408e8df3007238043fdc0a324ca496445847e58fca43523f9c29f144d1f9680381331ca91ece225852f080119a633488f48f431984a06945308c51e760a493b28f37131c26292848f330ce451046bda1321af485440b5831a505405a477f8efe0b6a200c4cf08011e5e12984810db51e5623b86da87e311e4a2e42d5a0f2431464592cf101d017e104804100be03f412c8209020a0c4c18883f105a91e2e19093c28f13013c9b4845502ea45544ce944705391e1e8658e3f038237ea3c1cdf307fe3932272cef120863d7483c90c503830cec27281c08f03410c17690788eff0fc48e9477d824a3f223bbca2d216d1b465f18d4317c21b446ad45038f86140a314c27b0c5230723b8cd3d050636fa3b5c4dd06911da626182b68d6f1adc141827b21251d9e61d8db88ec3521c6d241f387b607ca357d295029a1aba3aed4871b391b0e3618d428d8b521c6d146c3a90e368230cc6c30d8a1862200c06f0b6a491c969422b86b2041e0a684010f8a4b5c0048007020e08aa3adc30918211d5669380c71bb1094612894688ea728fc690474d861234723a3c44300ea11542128171024a01ac94789548e7731842cb473986b20904a00472780e6133c98141c58d960712374c5b70dd11c6611d81ad245a020238ac35b27ed1c4e12b91e88b3f167c6f24711814600dc17888b10fba1f44959470fa3fa02e21ddc14d07751c361928c4486cb0f241b246e98992090437446f98992))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106ea43907687f30a0c0fe43ed84ba1984104943726da0b5c1fc83ed043e502c200c05305490fde1a986590ade08449ae893b0b2a0cf420d421f8412097402084b72499012e0438183009601ec0ad847707ea112c03781190262087c86f87e70b7a41ea10fc477089601bc2da87e7218619cc273404b8096087c1fb87610096087c6d983f7006a10041fa8183010e01a4025821f1bb2377c333820b25da431c3328da48803060c043804b043e056c3b08db31bbe1e046e8421f80960fd410f847707ee437c29482dd0d76189a1fbc04b1cad087e10f804b0306021c0ad90a5290e41ea10fc04b0306021c03486050d8a241c72b404b87ea01bc2da804b043e10041fb80350a064a443db934d1b55140e01a85790a050fde025821f080211dc2da83f5089601bc69384c30a52208c96e888f0dfe1c043838d2f1a4234a468f854b0cc60fdc99a893c8803060c043815b006a142c200808703061b0c0ad450b810e060c0ad803507ea142c2bccbe317c21ac2285c3f5010e060c0ad8503806a15e48324401a69a1efc3db888f0a05087e02585b50306021c034806f018e056c23b821f0cce082c97684010a5228ac38387528803012c1fa8754843f031c694804b8b6a060c043806907ea112c03780410f0e100427184770a160d4c1089427225224ec00b80f326f6012490d848515be149c3c984c3252228ac411821f101e1c0444787cb1cb642a467b8cfb00951e4e7298035147a4282285c50b1ca910063c38183010e01a41fa844b02b600d43c983532252012451e90a9214214bc200909f023a3e8a3c9c0870306056c3c3850b8a16428a3c3c183010e01a430280c70d8a3952369c479030d1b16104804106a644cc89a86671276014c90d82c28cf714a43a744e7889601bc2da87070cf5094e2b192c504a6334a1fad16f07e912de0f382a4830f3084383818687eb1b4c2a1844d249e12dc0c1808709ce0fd436247718b6a50aa369c183010e139c25b83f5290e00d46d28bd1179a1ac225bc6d30a8611340c1808709ce0fd492784b68da7060c04384e70a860fd425b93e70da51b6e857949720c51b4e6d986c3a92e36621fac087030645bc1fa45038896140a336c2530db50cce21c83328caf113c96542af86260aba30cc43b25e1089621d82248be3113c91745698ad228ea04ec4550139179e2f885e6896f36c406391491bbd0fd6273816700820fd41418543089a153c10883531276117400b921b033a28c425b8a288a9f521c83c450b806a339c67586b087eb059c302850b0a9e138c1fa454f8c0a11341698933213d142e273866d2145139e0b384e71a460a0c14284e30082150c2268e5504220d4ca1380171276117490d80f3033a37d42428b41096e2d0a273c4e71a52196c68f44e7850a138c0b386051caa0fd6108854305a60d4c03390a908ee03cc29a93a685bf0b7c72b42eda14242947a386d320c10b7e7268e3318663802123c78b05b105ae225806f0b6a18620b3c06902ba3f7422582ed1fd1057670a806985be01bc034816b0a16153c32b815d290e11dc1fa8771048e4e5c315926b0f6e1ef42ad88070d86130c294929109ce16cc37f8da50876059a1fac15d08ee0a0c3028787272e1edc3e1914300920fd23c3d4872045057681f835321a600cc302862f02ba436a32bce23050a112c72984c305e638ca2a7c2df00d205ac84f903108964284261854f20c20a24566450ba1461e1c85182830c0a395486a9043272e1edc3e19143009211dc1fad1d5035312143f9416b80d20b7c2a1844d0a1605ac0d483f5006a493c3d543f5850a11dc68d862b249e34aa0d4c283089a150c22e819d145212ac25c8a2713c603cc242416b8a1601a416f823d02d6347c6d68d8908ee11342a1924f267636ca0b5c44d0a860d4c22e90a9110a427c23b8535274e00fc07983f502d619141e381a88a17195c28547878d8a34a232bce55208600cc6758ce70d6243942fbc43b2361142e03490a289071974982406985be17dc28586670f0e01a401a84772692118c2938815090610eca068dcb1b8636342148593098636dc1308a3b0bfe156c37f9347081d120e063844b1bb2364c26186571b4901a628580c721ae370481f91f727d201a47ac848321811e1e285865b8cce464a285c44b00de196c33690d5120e198421d90432692118c29390dd21d2045c26185930e6e40f4862850b04c22134434466da292241a32dc44b00de1e1c86a865b0cc210ec23185271eba4374261866d28a91e1e8a4865ba086031c7ba9385212117de2fb8d2323ee39522fbcd230f26452433082df1c4618146fa848526923954a0693cd27d2085c214806908c6196c0d3855b0bee47c43c393cb16091e4e16f82850f2634a433393e72692464c69585271bea112c03785b51a4e34bc26194248f2737d42428815080e2aa453346578512508a30cc84f25890b7e16f87930cae04bc27186190f65195e30287cd025e195a3e6c667007e44cc10b80530ba2019a3d5cdab1b8e2f6c5eb86b08f27401c09782de86771b146d842df89c61ecc19d82df0f261d740f88d988f2736243b8d4871b0d0cee16f833b0f02195e27187b31af607c46be42df8676138c3d9877105be3c8c2a484630cb200d43c98f47048e020461e8c3f0cae3d7a3c9cf2d1e6a30dc61a86b085bf138c3d9833b0ee2) (ReplayFast.packedGroup 6 0x373c2858dd081cf012c0618dc50046012c00d820b0a16369423b947b24461fd486340c38046087c025801b292e017e6d18d9f0cce14dc94a84770f7a488c91088071b42517427792b51b3617542ec8da904b2150458b404b8036008c10f82a7006e021c3028041037e05bc02f90e505a6012c33391330186509c024825901d249b4863947b2119017e15381bf0412097433080c305ae0b6c073878b07d6100402f416f8082008c10f8605292e05bc1699133284e0124074926d20ed05be011949720f103be23b922280fb095c9dc401b8046087c225860505be006c03e853701de199c23b92952442488c3de855b100e13bc37f816f1b0e3684592859f0bf6461c1308da914f2366a0b7c44b0c0a525c8bc858b0b3d03be165904280fb363c0f88d9e8037008c10f80370896021c30283910a6e0624333821700ce03a400d803300fa1edc3de87c30fde06541ea82d904f24d3c3c5808f01fa01240b7401b8722008c10f8189042e019c074866708c614dc00d9045281a11342f8822f01021ef43f7818f02aa45e4813401b842e019c0748667237e2b0c8bb82a7037e008c10f807b006e021c30285cf0b6a2e64196803f01de44cc00d825304ea0484a4b8f868723008c81f81f120e90cb629b807b006a01f43de87ef031e0524896814085bf008c3028189048e0b7c0f88d9c85bf18140c482470cce008c10f8d8728f6362c2b9813b1b2229cc6a742cb83e2368a0c4c18900450946a0b8066848f1f34388421f848e008c03d808702ce0a9c11e80370c0a087c12e86610186360210fc023006e087c12842a58e0e51bc9d7421f848e008c03d808702ce0a9c11e80370c0a00d4803821f1fd20b4c3339003200a030c332945884a70b5c16d83c30de1030e02382090185091e011807b010e059c01b8605048d09466c294971af9091e6c0804b200d087e6c085ef200d07fe23e8f16838311dc129416b89ba44345dc402380464d4c691808700460a9c11e8605008208240b581c10cc20974061c2db05ae0f0c9a782a5064e030c0ff41c182d6008c1048041010e4d4c14284e3054e08f401b844b0c0a070433382d32266509c561846322ee46fc029805101ee153493b83fb21020b6434983c9022a0b7a0e0c02326a639520b5c02326a600dc302804b1ca9039e1e1934f043d012e10480410095008e01b86050382199c01180cf087a204c073825102d6098c6c682471b6e04946ab8537089601bc46e84c91ad9091e23b8d571b3a03ac163416b9b1a371c29b847709c6112c2da92c502d601a442488470986148c403824728ba0b2c0928dc3101635e2165c32d28390946302803710263602123c5630bb5039e01b80230c0a07044098087016a3702011c1c10896021c0b382850a6e11dc01180e7048e348468e85bd00d2048468b42478382008c073808702ce0a1423b8d1b048e34ac225806f1a3a09442de91ef0fce2014693880714f2461c6974247a58a21243d8917d1a39039e043828509c6199c153823d006e181410b803f08c645dc03391bf00c649dc02982c3048e503422685f101ce098416c83c9079e1eb2123c087050a11dc7118e57258a21243d8917d1c65008e0e08d23010e0a142718667006e181410b846300ce505c011940d0586113495e80e7048d008e10b80670cce118c043828508ee059c29b80370046395c10b8ac300ce199c8bb84630896021c30285b50ac64b140b580691092211c2618523100e176ca2e81db07820e445de934f05950f0670185411c15076e5cd90ca8047021c14284e3090a11dc225806f1c5616d43f38e270a8238b431d8701173e008c96c41c19caa076c6e28477019e29fc9879381045e070429b904307824b1487243c19092211c3d8880723de13bc848870720e1070601b815720863c9c7f681c12001076e04380b521a906de23b866d208501a6a2792de8097199c89983c1284d00de01b81db00961d746d5404b806e06dc1fa8529010e012c0ed818300f601a41f6847707ee045c85194870d763e621fac3f5006e106c0ed83f521410fb60db8477006e076c04384e30c0a12141f6829f05ba289c1418f4687db021c0db84e3090a11dc0ed83f50c0a0fe43f9433ba67a482a0edc04b0306021c01b807b00d218141f6850b1b89057634c8a26806f06dc02583f5089601bc01b916702ba349c23b8d1d0b7a1f9a0aec0370096459c1fb8e54806f00dc302833b010e060c0ae829f036e14a4098812b09c6112c037848503b60a0c23b8b410fce152c0d285bd20fe2cdc1ee906c83b706dc271844b00de07bc3f385bd20c100de0c1808702ba04c409581b707ea430c0ed8d911ab61bd423c803705e2200c3e880bb023235c20edc6050676021c14f818302ba04c41fa90c3025606dc271848508ee4284141833903b62caa248c23915e90cee02580870c0a0cec9a9850b07da34a219dc1b70096198421d83f50306112c037808702ba04ac987813104c604642b586fb0a5223746ab41b7836e140c25b8183010e056c6d694871b3d06de28184b70306021c0ad807b00d2012c19d86590ade12440db91791b390cee28184b70306021c19d815a8a0712dc043818302b601ec034804b0a06142e21d85fc8a071b546e744b78096060c043815b00f601a41fb854f0c0a012c0c1808702b601ec03484b707ee428a25bc08707d9)) (q (ReplayFast.packedGroup 6 0x426494a92230f7a156c40384ef14f21bfc854865d0aad032e00d8daa8097006c302808700960a0c065818500f6034c27182d5016a011409e90c707b604e40c48211053e018c512942700a206820c4c0370096032c0c280d3027a431c09c861f0ab2049c6ba40d38196012c141801b006e18140438189090a06a40698f688353032c0c491d9090a06140258283003600dc30280870a6e05bc0d4812501a63c620d4c5370312032c0258283003600dc3028087218e0f6c36c81a91ee20a7c0be41a987b614dc01c8cb30fd61fa43e787c3061506260c280cb009606240c280cb00960a0c00d80370c0a021c29b847702de047c09b90c7053e0f6c36c817d1f910616065804b010e06142718285290e06a40e78f428353012c043818509c60a1435780cb02463ee20c2c0cb0096021c0c281a9050a3da40e7d295251a1edc00394a88353032c0c2848500960a0c00d80370c0a021c0d480d31bed06a6065804b290e0e247a141858196012c0438185050a521c84241858196012c29b847702de061470394871f3d061606581850242431a0c2c4770a6e012c141801b0c0a021c1b583db053e09cc345810682fb28a4512815d8a82100a083cae915d62b9c06286a10c35032e0258283003600dc3028087030a032c09e8107024e3b9414f8179218605544f741078c7a16d4141844b07b6093461d92d11022203c0aa815302fa1f0c43385df192644c48a18771127a1574026873d11b21612065c04b0506006c01b8605010e057406580ed890a3d64069c0eb08fa0b5a065c15d030a012c31e85b50506006c2258605010e06a49c0822f023e04dc14f80cb144e11cc23d80d31f5e333c668906f029a4b3c3148107243a0d6c43e855d07c620d2069c283010e0f6c34a8fb2819704dc08f80b122c603142bf80cb06ce278c5198a21144603b41ba86e701a63ebc83783e3269506a631e828303522a843e481370e961d9a0d4c14d023e35ba0aec185009616d4141801b08961814043853708ee01a40ae81a90dc20a0c3028087023e04dc14f8f971452209c0ed4185809618f42da82830896021c0e784e3050a00d48b88a09049e166c0f987a5030a1efc2b08771127a1d2c9b086e30b7621d20e7c04b0c0a021c0fe81cf090a012c141801b006e18140438477043e09741328a2701fa0b7ea138e5484cb012c12e84770c56388a12ec04b0c7a16d42258035049e06141c492b1187a1ac210fc4770a6e073c242804b006e03ec10f8a6513ce15040758d63294234520e7c04b0c0a021c0e781fd850a00d431741cf809618f42da82830036112c30280870a6e11dc034815d039e07f414f8dfd104e382c1e08b450cc638120fec63d0b6a112c01a9487049e06149588c4d0d61073e090804b0506006c3028087053e09cc3458a0c82bb130c2e5404b803642940ae807b0036004c01b8605010e07f402584e305aa02d4022813d2132097409382111dca509c8948017282e17449bd805101ae198c0d0831106aa0d1c1fe8bad039e13dc1b8425d82ba07f4025801b010e04f416a8d5301d608ac6d7844d024e35a40a681d70fa21fb421583fd031908ae23e80390545012e00d909f089614dc2da81fd003607bc034815d090a00dc03787e7009608ac9c0822f04ca426416f90a0845714dc6d78d6901f6354c09280eb21322a7c38385410e5e2a8a025c06f0896006c0f785b50fce14dc034804b270208bc1159099024a3e8a115c66d05be40d2025c1ef1ad2354c6c480eb0ac6049402541fd82ba04e42da815d0036112c0fe84771b5a4e04117811f026e3e94115909883fb05740fe85b50036112c12e9381045e047c09b909905be3e94115c22b20c50f263ef864885bf16d429b870728ba218c2918c930bbe42a431c880a84bb05742da801b089636b429b8069023e35a20fec139003607f423b909e83fb01bc225801b0b6a097409b909905be428c302801b010e0a7ca13912901d203140248a2724da07f216fc01b206219b484f425d9b5e1f9c6d6415d82ba006c852415d8036057404384e3050a525c830415d803600dc04383cf090a07bc12e82851be203ac0ae860504f20b7a12ec01b0db6006c1e781ef04ba0f2485243cf879e006c72043cf80361b6c00d853708ee4a5435d87bd100e429429b847728ba42640908fa287934a543de8807292e4ad4854802320cd0976910801b216a525c12e43c3900e4ad401190a88723459c05a438980621cfc3db87bb0f861f44185c9bf22850b7e2718479090a0b5e51380fd13cd0b2e23c80eb254e000600082a381d61412130c0eb231a489a10fc44b00de087c6958d151a4e16d423c87e6843f021c10f86d11bb10976717922120c903f6a0b82a306420c4407e4257889a4d7210fc53702aa0fbc910821f0f8e1fbc24b421f8896055428383ee8313047c09b8fc10cbe431a0c2c88b0f7202020b7c14d25be4a8455040c3889a1daa025d099030a1c1c178870f0bc1008e33191e08037006c0b780c30096008c6d18d5d292e45e423e8ddf0616488c330838882df030c02580230036368c8bc813b0615006e061801b0096008c333850b0ae63674a4b8dd928f6470c86381291ae9039e96687b68187030c011821f0096006c0b7853701ce4a543db87c303120974330850b045a35720c4c04b0046087c2258da51abe0a2437b928c82df) (ReplayFast.packedGroup 6 0x37cc23b8039256a217c3e888452812479c2ad8e2304b20bba076c0ed1a4a40ac0098dd281db348c009902b1bca4d4c0678d951ac21e5c1f38dbf024a35da071c84325690136441880728bd012e026804a80a31c1c38081da8033006485280190026014421c8dc7006e4fbc8824051803243946e38667042e118c033852701d2435c94a847701de1ef42bd855b0fde201c86f85b1032a13bc01183a921da1db45344037887244f41234019803200dc02891c3214610e400990a10a7a26cc85340518032428c00c803700a210d432690a90ae63e8c85083d900bf04a484c40518032012600990a6806f00dc94a87bd100e4b0c84f4037809206d47d1909f0a6e4a5423b80370f7a3d1c403812103ed012684f8b252061006602f8013003210e49f7824721cd006602f80130032053494a87bd0fde201c93792c32446436432a84630a4e063c07480670412085c761401980be08f400c844f0caa4fbc210804901c606d410484d500ce43540298051006e47ec07b8f5c81c7410c536933a80934fbc211865522ee44d410b8ac300ce03a4024804109aa013406b801f068e072c1e592748093085c32a807b0096007c99d832d207d006600990e7010e00d4009801905a613548708049059d006633384630a4e085c03391bf158645dc00c8fc3164a3e4a00cc0e9042e199c03d8019225a05240cd892f0125017e00980e3252a470c3de88072586017c6da8dad1b6236bc073c64d0ae5017e07191c30026017c07386550ae6370a073cddb06063782071c0cb01c6039ca038db081cf35b421a86550ae6370c6e583d9025236da071c05f1b5a4a5423b857b0f7a36c41e18dae80bf032c0698655006a017c9d787bd100e038c6e7853708ee15ec15292b509de375c6de8de30dfe1d042a087a681c706d401a820b1b8214dc23b803724460a946ab855b27e636da069cdc1164a3632065c0131b9102d6208887f1ec1024e8c7808080d303ac6b0404d8caa08242279129284e44f4029805101ee10848fd404b8caa085ca26829324ed006601f80ab00f2085c33391350032048413a8252806f14dc075873f08f21b043de87ef100e06540c783f1256a13bc197868902a623f200dc4e30a6e051c0c783952851004e04380370026006c0ad87a10099006e02584e3090a00dc302801b010e0a7c009804d05064e1c791404d8036004c01b8ff28097004c01b844b009601340348137023e459c7bf84c901260cd41798fda812700dc0098fe880d301340258013006e112c08f81371efe11dc7fe84c9066a061c7f7404d8096013401b80131c29013600980370f41012e009801b006e112c025811f026e3dfc84c804d1ff2459c7ec86eb1fcd013600980370096006c08f8f7f099204dc2739098809700dc009801b1afe112c04381671c223f9c0258f7f0df2426417f94971ff246dc7fb404b806e004c00d8fe71c2204840694013810e012c034809300f60e44026828300d2004c00d80370c0a021c0764093809a01a40438285039e521c0098f3a809b01a4025801b006e021c02682850196024c16a80b50cb215bc134813d0bf629c427b84f9039a100c1fe8b6c8127173c6d6803d2782024a065c069010e013414280130096173c00d80cb1e9207bc83180eb024a102c1639098819701a404381270509013602680ca81a751ec84c40cb80d2004c025801b08964a543db87c3011e02440038155251a3d2c7a48f4d0cb215ca034c0870036004c034828308ee138c24286050fe501a600984e3090a11dc02686050036021c3f9404d80360a2483040138096173c00d80370c0a021c0098043026e0134034829f0272024c1418fb3029a27bc0bc89a702fa289429383b10cba524a049c44b2132418c7d29117081616f41448359029a08bc0d6920d01260f244024069809a004c09b801b006e112c30280870a6e11dc14f8069050605bc0be81a91f6901a6009801b009a14dc23b813721321814043829f006e112c03780cb0b7a0a2403487e702fa3e9a065c04b0036112c7ca814d09920ee407190652882461c854404d823e004e0438013009a0a1406586af290e3e62065c013010e01341428123290e41d2026c0130196013429b847702de3802026c1210099032e02680130a6e11dc0b7948702423e62026c4e3006e051429b8013050602c400d80370c0a021c055804d053e032c0be8013016202ac0268e5281971b64726404d88ee0a0c025801b006e18140438035290e4a5491087bf0f6e1ef4911874b0f86201c8a18aa11f5601340a484c1022a0d5c06590c3230e432c1d88403053e41c431f86591679032e1ed824b02c20cc415d40138036021c00982850196048409d844b20c63e94144814d01ce4a52065c08700260a1400d909928f64182009c4770a6e032c025801b01a6004c0c286bb2446041c7d4855b04ce42620c2c44b0309004e09086050036021c025829f087611dc0098037089642640838699035239142268425230e42a420183fd0e0a2cdc40f8b3e820f4a54910947b0f7a4194403918714f242a2069c4770a6e006c22580d3020e06166ff85c100d1041e23b853700361aec7c481f11f29034e090804b08ee14dc00d844b0c0a021c84c80d31c4206140d48e45053e09b42b38aeb0312041a0d4c15527f24a84048417d82fa28a40c4c54107f9061600d869881a7))) (q (q (ReplayFast.packedGroup 6 0x6dc84741d38a6214dc87a40e180263dac7bd8df91ee6093c0e54091827a024205ac08702f203744ef40918276023400980911ce23dec09485a51fa102460468013025203847b0801907c6023400980eb03a6088c127873f00621efc3db87bb0f621f0c3e88253029a02d404192650122105c23882b10929094e018824f00263f54390928708e202dc00692bb1f41088e226808d0026087e73a842b1cd9074e009808d01ca073e53985a51f95039600980eb1c12139473340e1811a004c7b08129011a006400980eb01c21134072873f0f7a1fbc0e6d331031a05347ea842b1f9d039600980eb1c1205340c687eb0fd21f6c3e182230d55038606e818d0fd61fa43dc864f1c122e5c73340dd829a05547e540d587b60732066c4770075023606a808d00320a9c066843d04a6033407080d5011a037427e801901ca0ec409c872f14be085c52b84890c9a296c0e78641218e1c146e841cf9bce01446ea40e5887a01d432885410272074a070c0d5011a10f406e811f00320a9c09c88b90762100c070949314ae18e429d85371f8a43fc0a6921d2111038606a808d00320a9c21e88b908060ec406e88af023e4e947db8a5d029a12944f8851314a9033606a808d00320a9c0e780cd01c20d7420140e1887203941d8821f076210e42938d230d6a02043de87ef032a12cc25e84a714a629742358a54819b073c210841f01aa023422780dd00320a9c01f82670806030432887410a8248644948a510c5a03844b68591121e0332133c019011a03540e780e507620732072c439083e19443a085412432191449080e523e9073e06a808d00320a9c45c83b1039d073615381cc84a722e4201421f94ae085e29d85371ba9035606a843d043e037206ac217011a431c00c82a70d1609cc06a82531cae437c83d857b0fc5035600c808d218e0f6c22780dd054e021c091817901aa10ac20183bb1569035600c808d01a9094e8798e5f0a6205544a1918d0101085e06e8253042d09960a6863684a710f410fc1390311085e0468019042e087c3458253010215ec83b425d810215ec86142539c6e086c718421f842e41d400c808d0d16113c06e82a7010e048c0bc821f08560ec42018273156a05347cc421f811a38cc7db90dd0c9641b210bc08d0032085c10f90c30e0e2dc4729421f84f6055422484c30122481c3e242178032085c21c808d00320a9c139827b046e113c06e8123043e19344d9842b0a4e0ec42019377160619047de421f811a00641538273046e03560438179054e10d41d8840301aa2ad210bce5111561124869408d811a04dc06e420b8a6e091a046c08d0032082c10b82530c9a14dc2278b7108ee03bc94a82470dfe48847dc85d50f7e3ed412794a10e96087c7de42538a6e091c7db420b811a006410b82531cae38040a692c30416216c72d87c3223e22e49968421000e022a129ce0125862804729424788ee1aea10fc8b90e821504478420ba8be217425d4189889e062422e408d811a082c86b408d8032082c10b8e5122e21edc3df87b1049e3ecc04692bb20e9085e09080dc841704ec06e41fd90220af20fbc70716e107ce247885d061907c623b8a1483c70e3c0f141cf88060736139868b1425072e2bd8080836f4c7c20888aa831315340c2c651224903b629e84d1135a4e5206ec0ed01ba22bc7ae40ed88fa061407d80ed090a4c9a0c2c0dd115e03b4242847d007203ac06e8019010e06249c089e705460614081814d005227ca0c2c43d054e061445c939d14a60f8c1d881251fa506163be8184831311f407590d50a6e0b140838fb7024a43120c2c2a721860f6c0bec5a314a5041e1ed8cbe81db03744578ee501d9037600c810701ba37cc0c28f5f090a06247ac801f0a6e2dc4a5080ef0c9a17540be8f6283133d6423b92211eb506162428f751ece14dc5b88477294203bc9108f790baa3dbc328817d8a822e4a06ec0eb0032037439f928d14e61efc3db87bd001a001c3d887c30fde4cc40be8185035243b20c2c24f24620614210808b20fd061645c907e82fb437c127923120ed03760c2847d01d6041c2428019031239446018e57180a193429b82c51c0213740db842102fa114c3a08a8101b906de45c8e5b104e38ca0c4ce510596394a0c2c0eb020e006472a873f251a29cc3df87b70f7a003400387b10f861fbc0c293310312441c0d4c1a9117106261279231031242540d4c421011719442a08741116e022c30541899172420ca509094830b44041279231211505f672d83e30e02305a06ec4530ca215043a088b7153e182c34980dd2379041e772810682cf08d49184107889e00640b3842b02fa041c7ad417d8456437c729907721c6093c040827b1491059e00c80ed1ede041e2248f3b1ebe22ac6f940ed8456437200cc0ed009203b408380ed00323902076c0ed02ce004c6e480131026439a076c16701da00640098d2d006e39b20b7c2590efd059e076844f0caa5012076c0ed009200640768e41020f22bc85140ed8032004c076810702ce398440990d482cf40ac7284107803203b40098107205643ac009935314fe204c0db90c8820f0064083815380263962083c019047a054c08341619ca628b472d415381da012c72a41078032395c083801908ee01bc7298e33089216dc3f341078032395c0a3801901da195423185411cb6) (ReplayFast.packedGroup 6 0x1984a494069804e0064048801300d203ec05a409180b6009c000843700b60004987844300ea0064043804927020a7c048844d09a21ae42b94091804e006402d813d0026021c0bc80dd13de024413d8531211d016e00080270282006400980c5089a14f49278f610026016c2d28fba818b00640138013018a032c78d91c31ee5032e00c8027018a004c0e740ad8b8610ec2278075069213c4416405d887644f2013c027023e00640658001004e0064987805d010e0a7c2428049005211dc34f8a2680bb049c013405b802639b2013c01900260174013844d02a600a423b80e0804f017400c8027015a041c00080190026016c94a87bd100e042c23b8a79230e43ba085c0190051041e0098121219102b602e801902a6006401a801321b211dc046c33b21c1009e02e802706d6051a013c01900263d84000801900ba023426e85cf002603ac23e805b251a1cfc04f800d000e1efc3db87bb0f7a1ec43e188590fde201ca069187015a14dc98f818f032a13bc2638149004e045425f83cd091902b68588167210d0236009808d1ed637e43108f72811b004c23e8039054602b4733405d8032023402e40ad8062004c23e82a321c1017602e84d7000210fc00c8079069216cc09180ad0a7a493c072c01321cd02b600990e100261124a06822b1bf23d147a88035047e2ea202ec01900ba02360918013089a054c870801314e63d8202ec12300320004009805d0a7a04a492790d080bb000400c801300b6438426b843f00f20d242d98013089250345398f511e8a09ec11a80351205016e0a98019a24e000600c808d0002039402d810b002600a4875853703e6004c7dd405b8032041c1ed80e500ba000404682a70026047c056848500b63dac29b847714ca0574529405b81d6121423e817d00b502b6072808d002602b487e8f7b0596440a056c0e5011a006400980ad1ed6086c7b940ad81ca02b2083c0010026023486440d581aa0a9c043829f07b635dc6d3827b0d2903967728019011a000402e81270272042c1ed82a70026021c0bc80dd13e202442d1853113be03ac7b940d5802636fa02ec001011a0064009805d01aa0394083815521fa3f4429b814d0dfa1fac18641558032004c046800100ba035407286b5020e02043de87ef02fe004c18681f71f85041e866820b1f6103960098e711cc23824727853703e5035602e8001011a006400980d5089a039435a810721d60f6c2268155097202043de87ef0f7e21ac1ed844d00260c340c98fcf029210ac9ca8fd50e6a1de20aac0810f7a1fbc00981cc820f004c7d890c7029a45c43de90d10fde10ac1d894352195039622680131c12393c08383db0d4e4dda06ac05d0002023400c801301ba035435a80e507b6264c04040e59f62470c86140d58026382472782651ccd031600980e51bf10176000808d0032004c062844d09ba01740a380ab01aa1ad40aa90fd218e14dc04087bf0f7a20c43f783df128644240a4854102d5055600980d50d6a02043df87bd0f6220c43f7810b07b605540a4819302ff14dc86c415580262ee41ab9139070e1c1c843410b8026432206ace711cc2393c29b8707049a4f7c1ed886310ca20c43f883870f3a250a02ec12300260004046801900ba031406a86b5021614ec22681551efa10ac7bb4155889a05541ed80810f7a1fbc075818d02924e54946809f2216161a0aad0cb08564342085c0130d6a02043de87ef054e042c1ed8cb31ec1042e29e8f5701d6072206ac123089a37e407580d5020f14ec10f40d59ce2393c126853d054e0722062c001011a006400980c501aa1ad4083810b21fa072c881410b8026074c04087bd0fde201c4a1815521ea11dca2e41078026097486640d59ce2099c73040c58246023400982530002023400c8013018a1ad40bf808101d61ef47ab8f730fde1602062c001011a00640098df91c9e399c07583db196649b43f580070f9e499a02ec001011a006400980e900ba14dc06a826d018a39c486386b502160202062c4fd0a6e03a408386b5010252843de87ef032a03141ed81db08ee2992083c5371c9e11dc083426d8002023400c801304da099c738426d8a6e000400c86b50102072c3de90c30fde0f6c0ca42679c9e086c73340d589c600040a3405d81d200040468019002603540918e6100ba43341ed80810f7a1fbc0ca818d0a4e074c0a4844d02d5035600080d5028d094e29890e082ff004c049808102aa1ef47b990c30fde0ffa06ac001003205fc7728531054e168c06a90c282ff3b94000808d0032004c043817f012205547b990c31cce440c1ed8cb3231a1c4a048c2a713ea151c1d884e88003000409b80908447004c6bb40918122023400990d90a6e02340488223002643640a982471f75088e090800081fb0ab44fe40e1a4424382014c01321b1000604680131ec20244075805b012200040468019054e021c01480fd0026121423e89f3144e053423640ad811a0382000c08d002600047b0405da1fa093c730400181220004075805b890a11f44f34001811a004c7b08019011a02440008087054e03f405684dd090a11f407d8a53144e0aac1568a15140a0e5402e805b1ea6303c36f40ad83365124056833e80030494046809100020062070c01321c20b2c86c400181c203ac00981d308fa088c000926c8447004c8818e6721ea)) (q (ReplayFast.packedGroup 6 0x7e240884110b6479c26c84ee800f093c00340138b1206ea004c3b11601001e320869c800300040038009002600a486c40018002007c095808a803f007c02580d50092001e01a8001000e10ec23b91b10012004c04640498012004c7b08001000e10ec8d8848300de0024009808b0092411c87790e129460e2c864406f80120004009881521cd012e00480131b920004003800900260fdc873401f8012004c00f8029090a3dac23e8013001242c4043829f0d36289a014c0010a92001c00480131482439a00fc0090026436400086d5000f007c00380090002004c08c812b22de3eec86c8f610cf64382013cdd31ac236543cb8dbe803f01bc003c0d30116038400f86ff000e004c0008009009637946e98db508ee45c43de8807022e50ec6bb400780260004004804b006a33cc0c1929d01ca358406e8dd317e61acc32782dd049e15842ae87b70f761ef401387c30fa2201c25c84ed016e104426284c9098e001c0509261011e19dc140815e803f002400990eb00260004004808b0196038408380010026002404580e1003e439c31c8353232600a2070c009002643ac04580130002002406580e081a7002400980d321d5039600980091bc9034e04580d30c7200240008013018e039400f8dc9020f439c05a90a721b22e1c5919046816b03cca13401f8002031c004801321ce0d4c85390d9003e3d8405a90ee81e311f47b540e58002031c004801301c30474772812f214e3eec8708b5f1ec1037600480131b69035600980091b91034e231800101a615242a1854b011600240008013019619ac6e480298026000400480cb005243ac23b80350012000400980d5258a411c870942705ba03cc7b040d38002152c2a4808b01a60024009802921d6002400990a7285e43ba06ac0090026211c42588070f824d343bb90a88053002401440d38002002400980cb818e43aa045c00902a5012e0638de48013449c0258009115e4392025c009000204ac045804b087a44f42718485080e11dc351408b801210f4045913d21a9022e004806f8266000202dd13d1b9d012e000800922de022c000800900b604ac0998075089e10f44fc8119018a233439780cb00de012c4578f4121164254297874e80df0024000843d0232022c89e8f9d0b6e01bc23b8fc708921f9a065d0c3219614bc29f87010c82218c2918c9b1e721d3c7cb408b800200248b780090002016c0658133115e022a065c001026604644578fbe818b329c1708348811743c42eb908280b704ac0998485087a23344fc872f26a61af40f78a6a80971c1c468402788f251bc8f440198b6e090c3d24009801200646e380270012006402580d30c9a000422792f48097002400c8dc4804f002469180198002009c025805b21ca193404884630a4e006486b8b87048e188c5564019800208f400c90a48097009c01a8001089e022c1a9864d227a2c3404884630842067429386310c66012c9a687bd100e0314065840d0ac640fc8208a2d2091032e53d86b30c8250b2062c151056a20e4107404b8002031c8549031213e012c12a8701022e19d47d1408b8002031c761805b214643541278a58804f395c000808b004e00042278e231caa394c4998e510ac609241a984771192396a045c0911ca9009e000823d1c82395400cc65501e100260138dc7004e006401a80010196150c062824f269a1efc3db85230f621f0c06a8dc11b3a37142db92bb1366482400484210116372a06ac0010a8610e44d98dc4819700d422780c5269a1edc065864d01aa37046ce86151b85035697a80008197368c1df8dd6818b00040638daa804f009c00c40b5849e1a72025c06f1e8e427c02590a0812319348c940278002009c02d90e520f633bc32680f1284e464c85280f3046a2ab202dcb130001009e0008035018e009c079812d022e509c8628fb7214641e413d8608804f00042278933018e016c3268211227a509c8c98463033a009c0d3820e80b700042278933018e428c7ae90d520f206dc16e853521ba0d74874404b88920312013c2ed213d006672b80011a46006407982de8033113c00089331bea394472a83530c9a464c0b08e331ca6185442d40018002004c8058019000202d200cd127004e000400c8fe90002016c80190091fe60b242db82b311561efc3db84490a461ec43e1900524124aec80680090351009e013843b27dd009e0488001004e361402d8d8308ee012c99d8d7a8097000468c4027889e5034000900901220a9c11e80270096000402d868500324cec7ee40918122113c00080cb281a4022065c20900820a9c11e865500b6173c013804b226646fc0b78146818b130c29484770aea2a9c2e987e680b7004c000900b0002016c05ac8af200d016e00980012016016c048c0011b0101e603c84d70691016e02d8027006e039c00c80011efe3fcc7f482b30f6e1f0c13d92532009016e000807909ae113c21c83490b86009c01b80e70032016c8048fe9077e401202dc0011fe5009e000900680333854000c0270032000412b80e4804f009c02d8019010e05e404880cf00260374043829f00921a7c4f74091804e00640a98013057e4382034c44f0876191c2e1850f0a2a0d24110865680b7009c00c809100b6004c1118d61002615f46e9405b80b604f401380190122000400980690a7a02d406a8db4816b) (ReplayFast.packedGroup 6 0x30c06082eb05b61d6c0fa40c3887a01d422680c30bd246d2060c30104d209ac19c8161086e034c12e865d22ee030415683db14720bc418140c1818242fc0d08b0f00ce0454166836103c50976069816101a209ac20183fd04b728e40db830d0377432c3b490c2836f0bc414183b30ed20e920b0c30104d209ac03d84e30272058432c8a41036e15cc0c083390a8e0ff40dd840316aa07d41d282f121850586271807b02c1087e1db935305bd075e13d862b03e9035e06b8300820314c429d825c81af4e0411786050b6a0b540d4810101ae075c18191e723fe212431e85230bc21c1c84c82ab102a204a0ebd381045e04940988a7f060616d48f391ff108e18f4399837103ae0b3a06bc0d702030b540d4812b026e047c067847702020a8c7bf82cf0992061a080c53708ee040496188630a460ab461080d282030dc4050838681af0b549c0822f087a00f403a821f089a45bc22e854104aa158c2ad81a90202038c10d80d70445087e16a825b0ab606a401e85b500ea158c080832d0232087c06b8220865b0a041a1844700e301c43f3425b8ab60b540d4843d270200f403a81830ac6085412d939101ae14dc080832d01420aaa16ad381045e00f403a807b09c604cc09c815b05aa00dc01783ed0ab6035c2b1821481af0844a139129002e035c1a3927487db44c4440884506060fae01c891e87cf087c09582da8017002c66343e5849e090c14943dfa67a4892071c0e328850f1603b83c4806700cc9d743d9a3164772086c5b7112e13240864001800212b21e7c00109150f360008430879700042044101800204021e4c0011d450f0e0008d46878300046a443bf80023bca1ddc0011dc10ee60008eb0876f000469d43b380023a3a1d4c0011d150e960008e86873f000473b439d800239e21cac0011cfd0e460008e80871f000477a438980023baa1c3c0011d2d0e0e0008e9286eb0004750437180023a521b3c0011a650d0e0008e98867f0004748433180023a72197c0011d350cb60008ede861b0004764430b800237aa181c0011d050c060008d3e85e7000475c42ef80023502176c0011a790bae0008eb685c3000475d42df800234da16dc0011cf50b5e0008d3485a7000475a42cf80023a9a165c0011a250b260008e9e858f000474442c580023a3215fc0011e0d0af60008ee28577000478a42b580023b52159c0011d650ac60008efe855b000477342ab80023ba2151c0011d510a4e0008ec685130004768428580023b2a141c0011cf90a060008eee84f7000476e427580023b3a136c0011e05099e0008d4284cb0004782425d80023c2212bc0011de109560008eaa84a7000477b424d80023c42125c0011a61091e0008ed6847f000469c423d80023c32115c0011a89088e0008f0e84430004757421f80023a9210dc0011d8908560008ebc84270004789420f80023b4a0fbc0011a9507d60008ec083e7000461841db800230ba0eac24b0a62185a0e9c4470c7e07d20e7c1cf152e2c5425a8b08839f073c54a84a91621073e24e849b1535073639b84470a664c2a0e5c47508fe1ed20dfc09908aa0a54329841d171e255442b855505b24a2410a858e8377138c0c081b7050a00049db85732702049c09c813d273a118c0bc83fd09ea2afc5b5814f08fa39da0dbc4e302b5041e1278106830300bc0d486390302118a0acc71d02b10606000863f0a8e3bda017c1a9005e034a0acc429084e0e0c11782ea81a7000476c402f997210e498685472152114422f8639270609e477281bf03020764017803d008206dc0ac8f4f1e9637c479685b501a609542b1872a82b310e4986854721524e0c13c8ee5037639147108e4901a60564a0441bb88724c34772854721524e0c13c90a5207601fc3df87bb111e21140699409206906de1c990a2835300040688dc103523b6c0db90af072642b20dbc0011db632f40df818103b200f402081ef1c864cec81941a9800237040828eec834f00046ea8d41042e14bc6c1851f1b9903466e080d102fa013c0d380410c0a0e9403141a7800218f42e782a70c0a069c0d48ecd053e15c49c0827d1d5a09bc1cf8a2f1df6289433183e31e01069e30283a5130e40fc31e85b5034e0e1471a41a9800218f42da8ebf1bda069e9cb87bf0a462eda068c0d121a9063e0008efa831b09f450640d180023704068818d1dfa196400082a70c0a3b3414f8c5a831b37041c9927d1a0634140c0904f007a397c9cb87bf0f620eda068c63901a2118a0bfc43b2921034600080d11dda18e4a2d40d18a4e18fc153860502fa05fc72f80d11a06341487f919b24fa0d4c0a481d9103240447b480eb012505fe31c882a82fb0004776416f88a245fa0b5c0eb2661059e0008d4107ba0f6c6ea8a891b05057e0af834882c30b540ad415f8766054428d415d8a9a118a0aad37506020d0c16d41538d1a136c0a883e50a35054626d86f30691053634885cd0735042e33091b481a716d40694107810244645be40e5a31a12ea070c4c328410376018924481ab10e427d40d38c760e72065c0011e1502de610884303a90286a2e88431841023e1ca806b028102360eb87d72585022e13e863d0a461d2c3d89131057a22742ad8a4a800709f49d080030c11021e1f183db0e1501be2db821328a1012e1248c15256901266f18db12942373a014c7391865)))) (q (q (q (ReplayFast.packedGroup 6 0x23d43318dbc82f3059c0988db882cf10f408d81671ba2007c08c88cd1ade367c6ea816986b216dc47641678256046c0b383c30f2e092a0b3c43d054e0dac08d81b504de445c0088451012e0664986411b80ea01ec0bc801508860dac0b4845103c607d40488a89023204ac06284850236059c6a68d71071635e20b3c4770865046e0d6824502ce37346b78d59099e046a0fac1e3054e01ec0bc816908a200541228d8107b607d432e945a83eb00541b5840303ea449c00f41f59b02085c00a807b02f211dc1018d6d023e1d1c242854d16d1078e153807b00ea05e40b48451002a0dac2218783024e03149318d8108060f6c8c18d6c82d301ec0bc845126ba368a08dc2f106b210bc1c040dd846a09f40f1409b860a0a12048c5f7013607f406980910136095a048c09b01ba046418581170a8605a4048835304260ea424084e3090a046c38d90c68123037408b8169013607d40118091058a0aec240800683eb00d412781690b6a18f49b28353022e05a404d821f02360b441c840dd82d2026c06e82c906ce11dc198809106a607d41ba83c9061618ac003833f016a0e7a0fac09b1746035c326837481bb026c06e812b061607d41278169099200d423b807f0f7a201c2768707025a0ab20fac09b077d037604d83bf02d2026c06e82c7232602441a9916f0c720b141d9830b0b6a1c04127941081bb05a404d81f5007211e4051824f068a01fc25c87bb0fa2037210fc11b219507f62a1844d08ba026c8a4865b087a0c2c06380ca82d3026c772818f1dca05a20fad16f0615078e24c81fc839b10e422684d102be054c0a688d501da0c843a44169813606a404882b0813705cc2a181cd013605a422a851f083e191428e91f50185073692893050cc637120dec34b20d60dda04dc09b083e151428f409b8a8605a404d91928377114412941b789c606e40db81bb024e35b20ddcee50272370c6e58dc9039a355a0dcc18d01ae0f020dbc651003e10e42a3930c8343371432c8dc6831b00041e140d588a201dc2f380d4809b08dc2db804d241105d60ba829082f30004165406b887a11440b8806b024a0d944aa41618ca2516a0adc1370086033c3914155848606e2061c74902ea030a08ac235041d04361df80d7071d03462948451089a0a02060c359021902ee051803909024de492c80ba812b318404a85970926043c0f3802c815b0f440de40158002110c2e78075002a171c05680d1218611448b3836d022a180433782630826191c32c80c0822b0054000845122ce4d7467f40d18b8e1a3c3468683088609ac38b860122ce15a467f40ad88aa109200ac00108a250340008015024e04e408a803d009e02b4099878901a10456000845126ba005409e8dbc81a3114439d84648183045484c40158182005486240c1818210a49ae40c387a2255200ac0010182170c2148131278204940088465002a165ca068c60802b00049e0801108ca0304214812506d2503400093c10022170c21494a309260c9c18d80c3002a19646e2401580024f040088097002a04dc135844302de17ec289872507d211ba061c0010b8610a49e0801109260c4c04b8137026209ac8b385e50bd645ec40591a307590306000844300ea11441a480c10736137c06880c308be426486191670cba191c32c8115a196410c83881d321a10346000845102624f040088597064a045433080d0822b0004098826b088605bc2ff871f0a99034622886470925030e2218075000211441a4866122ed0306000845126ba110c03a800108a20d24862800108a2110c9e081250022138444a8096803f06a46e940018002449c1c740018002198498780cf26a6098c00f8155018204cc8a48119090a092c156821501a2030c6e140d185e20e0c23e84908187178c14240c1803e000433080cf26a6098c30284430182049c2b9858d02f215dc06182db073a0e44141839f074a0ecc11c814f0fc1030e00f80010182049c3308573054e4c3c10f823f06ce0bb42f182668183000433080cf26a6098c00f8155261e0a9c060821f047e0bbc176848105e208e42428af48183000498780cf0495007e000930f019e092c000930f024a04f4098836705de023416b400181a6007c9c0843d00ea000409b811f027203441b382ed0c0a0a7c11f827d04660cd41ac8445018a2b92000c0d3003e4e0430280c122ce000414f818d047d030600f93810496034c09882d7018204f406840c1803e4e04046812506cd01ce23e8a9c803f09ac13480c10256007c179909905260e5408c8133213e0dc41ac83d928c1007e060818300f6056c134811505be03048b780c109060454060801f0cb2030a00fc12b087a118c22f84450852149c11f80730b7a40bc3ff8809003e47ac1d24115818204ac0c18605053e09a41358119022a1964520835323260ce40d2816104b6068418683dd048d068613e8799036e06ea0b0c16105c104560608119030609a413582ab022a058617583e70ce20cfa08ac0c122de120c061c2230512074c13640c184aa034c0b080d10c0a09ac06086590cba17cc20183fd0556088c382829f0d6e2cfa060c0c1023e034c0b080d104d646d4222844d0186430c13a8335065d030e069816101a20a141358269089a030c22280730b7a40bc40491ea81870b84175833f17be07d2060c0d3060205840688269086e) (ReplayFast.packedGroup 6 0x2de0198daa8143008404e847100923714586803500fe1ef46e185ed1b8102760198009013a127c6d2409d8066002412182351b6501260028d23006602842508049004602840488d81006602741db81f71dca5284177409d814202446c08033013a10e401a80b7215236b403f87bd100e030205bc0911b0202740508dcb294210e46e0409d809202dc3268639014200cc6e5809d1b6a16d405d8dbb003d02ee04080911b0202842da80330f7e1eec29187d10bbe51cc37f9099250e04ec09484711aa618346b6409d809202446c0864d00b218e403b80a1089a528400f853d09a20f140af809d0b6602ec3df85230bbe1bfc4b69286816f02446c080a11b9602043de8807016e030623b92b4816f15cc6e040499dca02dc1ae80a1012236040198048816f00cc6d880b71bc102ee8b880a0816f028405b88870f8245c205bcbe917ca028431e85b50122360427e85dd017635b404087bf111e1ec46d185c501ba48f444e83e307c206bc0fc80b70fee21cc9b040bb814218f42da85df01760dac0488d81020604846ae864f0f7e1ec46d185c501ba48f497b889d07c20f5c1af81af0ff207e205dcee5003e02043df85231b7a02846108de0816f17141eb83e104fa16f411a8af10c26104420a87bf0f6e1ec488f8229113a4ce400688c70212052c3d7409d862a0c841928397077900ce0048dc71b8a00cc6e1809d0cce00842318527006a3704261878d013a008405b8dc108ee4cec6db90811b1902de0028d23013a199c01980c702b90276100830100eb10e48a04033800a01d41858d9d048600cc1e080911b0200d404087bf0f7a148c403822b0cce15cc177944303ee150423b80ef0a6e4cec15284ef0baa2c5c16f825905d901d603a80338caa0c042b98d9d08a20abc0ba8655052a25540b88d6d052a0b040488d81000a348c5ec8dc1037e027426485371b96457437488651b6e1f0410380331b1901d6004807708a201d46ce8005003e08040508d231b9202dc8f08dca816f1c0431d8154814300246e34075a79215cc29e8655039900260048dc480e736a42c98da080b7111c070404da6e213aa025c07708a20d22013c5c30a4900860028d2280130e4c1804005800a00240108451004e36cc00a91671b12012c6d68d99047201346a9812b023e36041018d68809b00140138009004236cc8b38d89002a0bc40258dad017635a408c87471b0236bc3ad91271b69009e00484510216371c010c0051b56013400480050096007c21e8451019e009c010812504be445c6b68011012e05248da930d0cce149c8d98d5c804f012c9a980cf00121144026801f06d6009c0398d87079a016c334828b1b021d6c1e740738b6a1c1c0e0405b9b0e0f346cb8241090218ec07180c11b0204646b2404b809a04cc025404d800a40ac6d5402186fa4262004c005076e40ac0dc4005800a173c0104005800a0244004843d0256013422788cd00b606346af8d93026637646f38119026245a46e885291aea431c6d2822f08f20c1c382946a80b710f4002804d119a113c03a805b02664e4408c80c50e5e01cc6b78dd5034e367c6dc83590e060f745b381a516c501ce02d8005026610f402688cd27221cbc095829b090a11dc535405b80123632026c005037204642288091001201346c38d951b22359426782b72086365c33188f4809b001408c812b012204c40999169003e08bc0268db70ad6016c6a686d31aed016e6e481870c7a11e40608d50809b357c8638da51aea19c46f2400580423604002813700b6047c03985371ada01346db84c90dd202dc6d3404d80b6001409b843d023e010c88b822f00e600846c08d6d0a6e0a9c0c283b108061cbc14d804d0dd236a432088c316fe1934384404d9b36013486540739b0235b421e82a700ea0bbc00f8db908a20f6c0628d9f06b205846dc8dd108061cbc6ea870316c5001602d843d00e600140a181670142062400f40a180e6001402d814302ce02846ab4167887a01ac45c81b88143371c00284791b0214dc0b38db7014237220b3c05b087a062208dc8b903110016039805b1b0210f400493911b26363c6a786c70a6e11e46c38237024a35b437680a325be001494c88631b221ec445c889d1b2901ce02d8d81087a002403993911b26363c6a78d9708f2190438092b510c6148c64d8d8680e703ec02d8d81054e0ec4201872f090a01cc6af8d591aaa11dc3838b6e80b7360421e82a7027203ec025844f13f6016c9c89169024e4e746b683b1023603ac4f2411b9abe35446aa81691ac501ce075807280b710f4004913d2085012e6c081b908a206dca0240098012110402581b9227a08aa025c00928b6498c6c081b70c9a3712004c009003e10f402d4009801200860c681a128b500262b1843d001204dc0bc845102ce360408d81b528b6117431c8527035a012c326802109023572010c56304924b140108849082e148c2ba92111ac506b63318485080e2092025c563035a4a740258de8835b158c12485b5070a47fc6a8400982f209240b38d81023606d40d6856328b600245c68dbe80130a9c326865104de101c2018008835b09243ca4179849205e43ca82ec82f304dc0fa4167823604ac0b38179035a0f0c0fac24b047e078e240803a835b046c0d68131218d06b60488451049204c486181ad219619042b18a0a835b)) (q (ReplayFast.packedGroup 6 0x121a006c01303ca07b49f38667001a2e2c16c4013803e006402981e512f20c2c0f481ed0026095404891d500ce44a4014865908ee00c40198b8701a500c601882be8067515418140298346118a00fc01903d207b40f28013003e008401481e903da0794009801f0032166412a8325012215245c4402983d207b40f28013003e00dc00c8053063e0c94238896d00521964331859904aa0244499854925e644a41c78091037600c42978737174e12945d5403183ae0992014c1e903da0794009801f003200869db8254803307940c18018803f06a41584019863e0c6c1938325099a0942006c31f06260c6c193832501fe019a005c003001300dc12b4007855a0c0c1548252800b149c068924e80070c0401880210066001c001809d003e0014004812104e607c2001cbdd006201242b58021013a00cc00480031b4236646d28d67001a366c0058d81025a001a005d4a10a5a053c8b8860f0dfa4f1404987b710d2447c00582e30c6a1274284400d8012000c6d280491b4200c42b58021013a1c1c0068d810a5a0132006c003004200c40048da506d6017c6d38033000a09cc5e780491b42001c00c809d053217d404c8bad062a00340148da90e5e01cc50581bd1b0e156c17e40298012369402f8da70066001413980491b4200c4010809d0ca2152c2948b16801b001c07a80091b4a00cc6cc8021013a007c3208da31b521b5c2a584ae80070084018809d08a201240198009000a003413980291b6637646ba90c706b2000c2808de51bce19442a98a10805300340108031013a00d403f87bf0f6e1ec488f8db7005235b202fc02100620274036803500e201fa006c007025a36046b6800d009200cc6d780310042319c3f1400d9b0235b41b58031009215ac0108007013a01dc0198009000a14b40a7805f04e202dc3f1860f009a1efc3db87bd278a1bfc35287b1223e1fbc04f800d05ca029ca228c1303260d5c1ad83d5075a0bec06481df01fa4ae41138bef0e1616fc9f8405f9b0235b40108031000e007c0198009008e0bfc02f8db300de1edc01a93ae80df00c46c0852d1ada00840038019003e001488f9281013e13cc07491aa80bf14b43f187b70f7a447c3f78c86800f0064010809d009200240038dd91ba236946af84c323d22a9c3db85270a560c242318de70ca23792003c007006300646e040078042355c04e91e90f7a201c2408dc500620d4c003853f1b95001e02480331b5e001c6ee40319aae008404e91e90f7a201c0248d811782370a00cc0330062006402f806f1aa601f432080ba80fb008401a805f006201bc6a885b7178a01246ad8bc70066354c00c84e3013a022c2b0855d1aba19342308d8101021e943db911f00fa35342a8923b09fe0b8c053871480fb017c0108035006201bc6a885b71aba1144094842b1aaa01f46b140bb886a358a037c13b00de04bc6c0406f88a201dc21c8123018a008400c809d1ada02043db87bd223e1fbc0378435030600cc002800904e6008404e804907fa100c57c80a106b236846098da88143432c60990c280df01240198daf1b32329484c405f8012377c00480311abe36940248dd9006636cc00c864d08c2360402f8d7509fe04ec863405f801200c40918d5e803300c4010809d0092002400c8dd91b4a37946af85bd01021edc5dd81231ae900666e4805f0032498c6c0806f0c7a022a037c0a1004200c404e8049006636bc6a98447017601bc26781231ad102ee01880331aa601246d784390042027422880770012001431d90a90276151c29882730246031484c8afb06b235a200cc021006a017c0508031009200cc00c8daf1aa6048c6b48bbb28d900662b08563004200d402f80a109c6027431e92631b0203742e2808100320cdc1ed83e30f7e1ec444e92f7035e1afc45e81f881430084018809d009236846a880350246359c5dd92368117008404e8cdc80bf16d482b4031819e00c405d8021013a518c6b64031819e008401880b1013a00cc004811d1b0203ec02f8db300fe4634060405f804204746c080b101f6033c0508031013a00cc004800500fe1efc29180e11b6a14c4075808b215251cc02f408b8a8e022a070c021013a00c408e8d8100fe1ef43f780b101f6033c060c53101d627a40ca85470181033e0248dc2818304a41d840a1816e008421a809d0092498c6c091e901421ef46ee87ef02d50286010809d23d2518c3de8d6d0fde03ac99881d50252432a045c129039101c602480330f7e1edc2918cc71b5e3084861401f816e00840388d810012371c0508dc90b6a01246e18447049e18f4180845117b62f5c036801f08e245c435987bf0f6e15842ae874b111e07744108dc5099610ac4288dcb10f21cdc2dd861104fe4d7a038c30124c6007e050801f016e11c40248009000a01c46f28ddb1a5a00d4127852100fd01c600480710142007c8958005001234ac0248dd900da4a447144071890a16d423880a1003e0124002808b1a4e111c0608d810142007c02480051a4e11c408b80711a2d030602480051a4e48943a6885a811702dc31e84710c56028400f8049006a093c060936500fe364486187bf008e0bfc0458da08183130c22385b500da00d48f58cc708321f04420807f0bb2103a05dd2631b0102860508d810042027423880490176370c3078dc08177371421c84f51365) (ReplayFast.packedGroup 6 0x141b6409981320002077c6dd000103b68aa800081d7002c33540e980163e9a02bc0570001039e22b800081c7002c85740e1801642ea06ec00b1ff1036e00590b481af002c7fb40d38016418a068c00b2161033e0058f488197002c7fa40bf800a02fa064c00b1e95031e005829c818b002c20140c18016101205dc005038d02e60058272816f002c13740b5801609da058c00b20cd02b60058fe6814f002c10e404f809e0002052c00b206902860059032813f002c818409d80163f62016c0050059026e4aa8000812f025c000409388ca0002046c1710001022e0b1800080fb059400040778016391203ac00b1c5d01ce0058e1080e3002c723406f88aa0002035c45100010036000800d02ed0176000800b00b9017e1aa869280bb1674437849280ab000402b81e108c9014e002800107a602b44aa405186520c8c0bd403180021724018404d801609c2024c001000a114429e84d102bd00de93180008067516c000403185ee012a017c315250500a600081190a9a05ba013c00100aa05b404b4021a282000200fc0750001006e0008019000600f41d340198122004c0a0401780d60002009c001263a000a006c17311a9002e000810500050026002800108720f1429e84550122054c0e685cd029a004c07692870e860a840b7813e800f001c004800306660002004c00108ae10e4499913d2029001e003900f21e200040019383033a44f2003c091000e385c0018001012231d463b80da800f024403d8003028200040488c7518ee0762002c0770003001412b805d000a0004185800702fa00d423b800904aa002c8c383df0501002e0048005000e095c129800b01a64f9c89f940c80170014000830b0012095404d838e8013095c0028003071e024440a83f706a60a04069821504a6074c1424007800a000418582570cb2001c2a381590f05001e00280010616002c069800704aa0e3c04d8252800f001412b85491481001600280190006095c01b80d2800b0064002812f0032006c0038017004202043de87ef050210d4002812306860954321813b0141001e00d80030032005c013800905660afc01880068013009c00b803100120ee416482130aa20992004c01f004e00a41538009030200c400b802100f610e4002802f001a01248b08603009a084410c833d08be111409d8287006609dc59090e2809b00fc9ff93fb076a3c92024c2c30422117c2228281006701b410a92c7099e0d0a018c123000900be110822307c617141444029803e118a013c399003f005c002801f0cc6032c136823d22e216d43db8bbb02460cc200fc63904aa094c1c783e30b8a0a1200dcee50031005e00b830a803300240be401782720012004c3bf00120c2c002812b002e088429b813705560a24374811f0661005e06b8017115e0ad200bc0d7000a04ac05888af0566006c29b83890dd20f2a004c009002e031c1df401780120efc00c8005006a11dc0018255041214dc00b82851eca0a941564009877e002400ccb25042900260048255000a000c05a8256801300d4004807f003e1ef440380cb0306138c002853708ee517400c81210555007e03d801f04e600d403f87bd100e14dc0778b7127f20efc2ea829b00a2198c58b401f806a01fc3de8807003e4b0c1a1401f8242001200dc1370009001e15d855106e9001600f825700520244017830b0092001432686670cc6196412683bb0772084c182820e800b01240148005230e0efa002c003005200140038049077d001e1088041089a10ec927856f0b2a16ac8b081d10c0e06c465a80270bf100160148303005e0c2c0248091000e0b4c10981f303b6086c002858324ba4c7c5b885650abe1e6a003c049077e00a40248007006214e4017830b06061134048940d011a1cfc98f822d06e203ac94687bd0982027c3f7801a8063113404883b9281a0b3a003c02f0616001c0188303005e00cc18540498092094c0118028809300bc18580490606120494b4049805e0c2c00380308053095c014830b005f0004457810c80530c0c014801f800e05f2004c3e5022a0eea003c009003e00bc1df804904aa095c1c78353026a001a024c009280e2c4c110402f8012007c185802f02660ee2017c0090266035c15988af044100861278114803f002412b86590041002618180031dca10e4004844f003e170c03c8281255a0d0a00fc01f061622bc12b401f877e03ac01c843927de10d41f2807f0f7a1fbc069933104a500267728009009203ac000830b09c600bc94a801f251a1ef408080a30fde065499883fd02520f22024c049021a0c2a024c4e300123b9412b802f0092151c8cf404988fa4a543dd87d101d602e442283eb0d524a3405282e50f7a1fbc99887b700da084c15d810121c607cc083855d03ba0ffc9fb402f805e0af2019c2610e7d007e21c85470cba056422d400d801a0c4c102801f0cb216ac2d7856d075e10ac2a38158803f034c1df8205003e003418991710f7e148c01986b32676156c10a85ab0b5a01040d88663243500ce127840d08fa44c4181838f01ce048c21a828106861544129401f803e0954005812f0a92014c499830304ae034c227847d148244a41c783bf0c560852018c17d04aa0244181802985ba0a0200fc17d006a11dc19d82810122095200cc2210662082c0c7400d801a095a009c6910cfa))) (q (q (ReplayFast.packedGroup 6 0x162a3853d009e01ac08a809701da10e4002805b01d6187403c4049942e27840c58a12808b27fc3d4400d807e0192002c04f008a191c02c806b0cba03b404b8115000a012400c800d00b70a34017800300ce010466b400d8246022a002c06b008a1b3c17c8005001a119c06a40598cb2011621f80208077040c07680c7011100060358093012e00f488b800101b204bc089815e8073050c06040318286054200cc037000f024403580070876120c029804f0206025c09981490062006487390dd08ee14a47db90e925be4abc02d4019835243e2003c009000e024403580191cbe39940278529012e04cc0a48e07236601146fb4019800e00e401a809121e601ac02780ed012e04cc13c81491f82133c07c90850106182400c8f688073001c005806b009e025c6788059009e04cc003809101f200ec7e49455007100ee23b8035068a14a48804039808a3c62018c43b0b86191c01880e6800f001c23b803900ea01f403b803b010901de035804f012e0524099809100ee03a4052812b0ac61f64064407d80ea001c23b933b010901d62e7800900ea010406f804f01da001c23b807c8073025403585cf00720024027811501be002c0518055180a041a051c15d0071025600384770072013c02080df01da093c03ec045090a018c035809700fa04cc08a800b00aa42cc08386870d9202bc05d8b09094a2c4201cc039010b01ac02780970016410c648805980b2065c033405982ea05cc0774039800e00e423b803ba58a211c40393f8807311dc2e7809100d600e42b180cd04924b14420911f0076013c04b8149001201640228f3e80b3485c1f98e028073024401c8f910077013c099403988ee0244035804f012e052401d8f330072485c8d980a30d2e1f7201dc091192e00ce0058094800f01ac0278097029204cc0d485cf0306011401d80f103fe00cc00384cf001203e40418df480770114035804f012e01f4076800b00b200ec0b090d4807701ac0278097029204cc0d480ed0306021482880d10076421a042c2790b9e001c00480f9010a4b144248c791f36471c71a40859f1e471c712405983523dac62180cf02123cf406f803b1e61011601f80f3000500ce035804f012e01f407682790352173c00580f1188604240048f3d01be37d42db87191e61006609690c68017016400c84390232016400c93b70d1e1a0418d8319061e0c7417482e700d614f42a384a3075e0304027803301f6057c02084d70252002c27b80b5020900ce027803d01f50066019949b061e01ac02780fb012e00f401f801919aa298c0228bbd094e279a022c06b009e025c02c819908c500ce269804f007e03ea004c009087a01ac02780ed007a045489e801782a6018a004c0b7087a01ac00b8139009e03b401e8097010a049c06c813d02be059c2b9861d0011005e05b801702b6038400d8130802f011405b806b009e03b404b8115002e00040b48153024a006a00bc43d016e046c04c9169008a01ac027809701b203b421e801702be03fc28780b90065005e035804f012e03b421e8017022602e2098c43d00d6013c01e8097022a021406c894e816f04c401e843d016d04c621e8136816f021409880b6826f011407f81a30005038605b80e0824b079c05f806481ef03dc0bb8064822302ec0314025887a01ac4fc8137009e00f404b8131027a049400d870d02be009409f40f9845e01d4070c03d222d01d603a814d01c2093c12181610161038603a814d02c2038411a909081bf010407c800280eb053403a81611cd501d60a68075046e0584038407580ea08dc0a681611c71036618a80df01b204fc03281c302c502e6025800b0c3a03aa047c3170132013c01f80f7012e019405c8111011d05f60138099065505760208062811701ac027811501da135c0ae800b02a601ac0278097011605eea0b8066818f0c4c18880c682c301040b0806281db01ac02780ec82f3013c01f809701da0186031835100070184001406380c6000a032c0650005019e033800281f303e400140f781ee000a0bbc20d000505d610c800282e7081400141618422000a079c0f3000500f601e8002807f00fc00140418082000a027c04f000504161d68726811f0c440de4029811e051a00bc0170051039e07391d6803b02ac00e40c381860582037c06f0209017e364805e809310e402441718ef62b52034c09100d105be037851a80c3013c0304063809e018a080c00304f20402032c04f00c905b61e3815186960302054c06b26b5007600e80a902bd030e0a880c2820b143428a8105013505ae57e93cb0135042e3238618812b042c001400b80d604bc0b4400589a211a2000c00b0002001404a40c3818600020b4c00b09260002025c04b0001059e1e2800081ab03540004151800a05420b2c17f0001023e047800080d3002c0344163800a002c28c4161800a0d020afc59700010576147800082b3002c1fe4155800a0712015c00b0055054e005899c829f00141d0414d80161e120a5c005072d050e17a8000827f00141c6413b800a07aa09ac00b0ddd04ce1a78000825f0894000411f8016426208ec00b21510466a488000822f002c0f74115a92a0002086c1730001042e0ec800082130a5c0004107a4560002082c00506fd040e1c9800082034e0c00040ffa61a000207ec00b273903ee002836e81eb) (ReplayFast.packedGroup 6 0xf5400d81fb02f100a6014801b000200dc331803302061b342d3403780d6013c04b8115000200fc07680290036001c0c18121006e019401c80be806f01ac0278097022a03b402a8153006e029a01cc28d03ce0d740b4403786ba00ba014c0010036001c0c18028804b01ac0278097064e00940b4402980d6013c04b811501da011c005806100c6054c012c12106ba014200dc001001b0044005806b19fa05e2000c0070306013c00b800d00020022006c00d004203e40028485003601ac027809701da0034005800703060094a0b917506a201340b48a1513fa194408b82b9143100960028025090a006c02685a8804b006c035804f012e03b4006800b000e060c01280050cfe1214003818307aa03e40268a0f142a045c1ed89e1009202cc3c88c270b410096a0b805e803701ac0038183001e010407680f9002a001404c800d0ca21214035804f012e045400580070306043c00d8a151432045c15c89fd02ee05f48e88bbd0d92073a00dc041009e044200ac04f022a05a40a9805900c9003e0028140801b00140038159001a009400d80050022398c6068dfb00d6013c04b80ed0016438c5e0885f108a01840208e6f1c5a040ca098e72801b0014008800d000a0044003800f002a43fc0028011023a093c7b691e90f7e00d48448c6921f605848294015802245b47b1400f802200d408e80070b9e003c014916d252a14b426183df18921edc3de851108fe201c89380151efa1b942dc81cb116a021a014c011000a040c87d4015802201b45e092911ef9003600d90e2800f00140038011006e0044002800d002a27fc035804f012e03b40058029203e31fc808806102f2010479483f323d2055c3de8023100e4c2480b4029801a00544ff806b009e025c076800b005200e4020816118f6018201cc011000a002c0358fe51fbe318c0bc8f1d07e647a40ab87bd0046201c9848fe08053003400a89ff01da09e42b18039000a3fac1f98028807316dc38c4029801601ac63281791e3d0036002800d004a01ac027809701da002c00a8bf91c2e00a403081791c3601046f78e0d03c6383a00ac00d002a00940394015800a005406e80cb08ee4cec01c40158022008408e400d8022003408e8015004310ec32e8020802b005401cc09d02c2035a00ac00501ba047c06587070202315c056400d800a005401c803b00f6013c035811501da00f40b4815303ce051c02780bf001900f600283d5002a00e401d807b008603b413c800b00d6067c94a87bf0f62012c0a28005002200fc04c804f022a009c258803d03560cac40e92b903f632c2025c0110ca2193480e4043800a005401c803b00f6051a01ec005004e013c04c803f0962023c07b8935036500ee002803b0012385a01dc03b0012002c0358bf902f237ba01dc0091c361e5c70681611c3100e600880378876040c010865d203900a6008804f00d6002c076843b012e008432e8c831c3a00f403040018206000200ac0112196005420980a9218d005600280151c2601ac027809701da3ffc6368c6b02f20184790804109024cec7ed4017800a006a00ac015001100463a88017045e004407c810b007600640768011002e08bc035875101f210ec0858029018e00e405e4011802e08bc035801101f200dc02b83270132015402581b100860172025c0410021010e035843b01ea002c542936b085a053a01bc005002e03e421d806b01ea1d441178037234a008201bc913009e05a200fc0050a9900460028019002e01ac0088135009e025c0a4801f006e010c07292948087005c07c81030022395201bc017002203e40818071002e027c07c8103047602c200fc01f00e602b411d809c803f27fc70782311c190046002806b002e03e421d80f5003208bc3a89117002a004400f836306d6024c41f8372805301ac03a4017800a001c002805b00d61d4403c802900ee10f40298037002e466407a872d0d5a0dea00bc00500a6006c3a8843d006e010c035804f01da022c04b804b002d014e002843d00ee01ac3a8854d00a6021403e4029800a01e402d8751005201a42a68085000a1d442a6806f0106022c1bc4085800a46640b2872e80d300140098144805301e402d8029010a002c03580690d9605e2034c751011601ac027809701da0434005809100960224034882c811300fc044804d01ee0422025c379296a143c22c861d0095024601f80168117002c03586c902f1005e035804f022a005c0764089800a19e43418728810b01bc00287510a9a0eac03e402d805a079c0b44029810a00a4037c06f01d902161d58083800a1d44014854d00fb01f45308a5f0eae295a03ec07d15221dbc53b407d8eb21d9453a407980b61d4407e407784d60022037c00500d61d442a6816b0c4a118a02dc06f143e016c50987630eb21d943af8a19143a285c50d878f196a019a02dc01900d61d44018c0390062016a037c06b0ea201bc03ac03700a501be00c806b0ea201d40378a1280eb001403a8a1908b2285c21d87750ede01da03ac005087601d450987730eda01de50d8171143901d600c806b0ea201be0b6803900b70d34033403780d6030c03787450232052c3128517013500a600280910051007e1d180c4800b00dc002804f00d604540768439001644f40b48153064e019c0bc9416800b10e400f800501fd01660f384b1282d)) (q (ReplayFast.packedGroup 4 0x7c0404017800e01840148017005e1c3414680a700cd005e0168033002d00b6003800d0d9e1b2c00c80510a82206c0b7402999da001c03a80ec80430084004c0110011008601081611ca900860108c0500650086027806101da004402680f900320084039815302f5008600680070ca2118c02f880d007e1e7c0cd94af1621007e8c6800080230084006c011001a058401b400d801a00640348011009200a401e802d03c60162008c00d0032005c008801f0a6200c402d405980b2040c01b40758082002a035c537000101960a4800680c3013c0324007809e001a01bc019006d00560358014806301ac018400b80160182013c06b004d0016002868480e701ac0b440118022438a038c00b02a901be005813a80db001440c406980220472032c06b0229018e0028ce080bf001424240018002064a02ec0051a09016e0008a5680b3004480f4057800a038a02ac00521e5014e00280d2809700148084049802200148094047800a1cc2021c005209500fe0008afe807b0044795403b800a3da201cc001032100de008901c805b00447f8402980223f9200ec0050141006e0028fde800f01ac04b4001803600840148001003601ac0278097007e03b40038183006e19440048039003a00b201cc005030602340a24037800a002c03580010052) (q (ReplayFast.packedGroup 3 0x1bc03886790d061b2400a8025008e194401587a28003019400880210026006494a87bd0fde0024000800500ba012c02a8033271200ea000c01300320194021801b0a620002002c02100ca006499d84ab0966018c01c80330009002600480210022004c00c92950f7a201c00f847727f249ac80b85631fc1002600c801100120084032801d252a1ef43f7804500d601b200ec01101f200840088101006a01fc3df87b10046015c00e8c3900a5008e0108011002600d403f87bd100e11dc9fc926b014a158c06d4017804e003a009c013001f00340038009002e0d4c01180510066003a00bc019002d007e01080650a6e) (ReplayFast.packedGroup 1 0x768007000201040058019000201040029175000500160308017001e03b40088019001a000402080ab01ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29555 : (runProg 6 (evenMask 217) (s29555,get4 s29555 0) p29555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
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
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s29555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7440 u52 52),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z4787 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1655,Z6054,Z1655,Z1655⟩,⟨Z2804,(R (R Z6923 u35 35) u99 99),Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3813,(R Z7618 u85 85),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1156,(R (R Z4893 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u34 Z2135 34),Z6345,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2934 121),Z7042,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4032 u8 8) u72 72),(R Z7843 u52 52),(R Z617 u108 108)⟩,⟨Z1354,Z5458,Z1354,Z1354⟩,⟨Z2392,(R Z6658 u52 52),Z2392,Z2392⟩,⟨Z3172,Z7162,Z3172,Z3172⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨(R Z1521 u14 14),Z5750,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2594,(R (R (R Z6784 u4 4) u35 35) u99 99),Z2594,Z2594⟩,⟨Z3294,Z7301,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7489 u85 85),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z4813 u8 8) u72 72),Z1044,Z1044⟩,⟨(R u101 Z1892 101),(R (R Z6133 u35 35) u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z6947,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z408 1),Z3840,(R (R Z7655 u35 35) u99 99),(R u1 Z408 1)⟩,⟨(R Z1198 u85 85),Z5025,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2229 44),(R (R (R Z6413 u35 35) u85 85) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),Z7066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4094,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1388 91),Z5504,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R Z6720 u4 4),Z2432,Z2432⟩,⟨Z3200,Z7191,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z815 78),Z4600,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1541,Z5813,Z1541,Z1541⟩,⟨Z2686,(R (R Z6813 u4 4) u85 85),Z2686,Z2686⟩,⟨Z3310,(R Z7330 u85 85),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R (R Z7534 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z1104,(R (R Z4836 u8 8) u72 72),Z1104,Z1104⟩,⟨(R u101 Z1940 101),Z6210,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2874,(R (R Z6973 u35 35) u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z496 78),Z3880,(R (R Z7699 u35 35) u99 99),(R u78 Z496 78)⟩,⟨Z1228,Z5277,Z1228,Z1228⟩,⟨Z2276,(R Z6478 u52 52),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7090,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 Z719 78),Z4280,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u27 Z1404 27),Z5552,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2469 104),(R Z6742 u4 4),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3245,(R (R Z7223 u52 52) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z908,Z4668,Z908,Z908⟩,⟨(R u91 Z1580 91),(R Z5957 u4 4),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2720 37),(R (R (R Z6850 u4 4) u35 35) u99 99),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3380,Z7385,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3746,(R (R (R Z7569 u35 35) u85 85) u99 99),(R (R Z189 u72 72) u100 100)⟩,⟨Z1136,(R (R Z4858 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u104 (R Z2061 u72 72) 104),Z6293,(R u104 (R Z2061 u72 72) 104),(R u104 (R Z2061 u72 72) 104)⟩,⟨(R u104 Z2901 104),Z7025,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3994 u8 8) u72 72),(R (R Z7789 u35 35) u99 99),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5383,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,(R (R Z6580 u35 35) u99 99),Z2325,Z2325⟩,⟨Z3105,Z7115,Z3105,Z3105⟩⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨Z1489,Z5660,Z1489,Z1489⟩,⟨(R u34 Z2558 34),(R Z6762 u4 4),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3272,(R (R Z7263 u35 35) u99 99),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4736 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1623,(R Z6009 u4 4),Z1623,Z1623⟩,⟨(R Z2778 u38 38),(R (R Z6879 u4 4) u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3447,Z7406,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R (R Z7458 u35 35) u99 99),(R u1 Z10 1)⟩,⟨Z1027,(R (R Z4797 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6090,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2813,Z6930,Z2813,Z2813⟩⟩,⟨⟨Z320,Z3818,(R Z7622 u85 85),Z320⟩,⟨Z1164,(R (R Z4899 u8 8) u72 72),Z1164,Z1164⟩,⟨(R Z2168 u98 98),Z6354,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2938 121),(R Z7049 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z640 u14 14),(R (R Z4040 u8 8) u72 72),Z7852,(R Z640 u14 14)⟩,⟨(R u27 Z1367 27),Z5473,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2405,(R Z6690 u52 52),Z2405,Z2405⟩,⟨Z3179,Z7166,Z3179,Z3179⟩⟩,⟨⟨Z787,Z4524,Z787,Z787⟩,⟨(R Z1525 u14 14),Z5790,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2627,(R Z6794 u4 4),Z2627,Z2627⟩,⟨Z3298,Z7308,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7497 u52 52) u85 85),(R u65 Z32 65)⟩,⟨Z1066,(R (R Z4819 u8 8) u72 72),Z1066,Z1066⟩,⟨(R u101 Z1896 101),(R Z6154 u52 52),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2850,(R Z6955 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R (R Z7659 u35 35) u99 99),(R u65 Z434 65)⟩,⟨Z1202,Z5033,Z1202,Z1202⟩,⟨(R u44 Z2233 44),(R (R Z6434 u52 52) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z707 78),Z4110,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u91 Z1392 91),Z5510,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2436 44),(R (R Z6727 u4 4) u52 52),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,Z7199,Z3205,Z3205⟩⟩,⟨⟨(R Z828 u72 72),Z4616,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u78 Z1545 78),Z5832,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2695,(R (R Z6817 u4 4) u85 85),Z2695,Z2695⟩,⟨Z3315,(R Z7339 u52 52),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7538 u35 35) u99 99),Z88⟩,⟨Z1108,(R (R Z4843 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z6231,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2889,Z6979,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z502 78),Z3884,(R (R Z7703 u35 35) u99 99),(R u78 Z502 78)⟩,⟨Z1234,Z5329,Z1234,Z1234⟩,⟨(R u37 Z2285 37),Z6491,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7096 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨(R u91 Z1424 91),Z5576,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2476 104),(R Z6746 u4 4),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3259,Z7232,Z3259,Z3259⟩⟩,⟨⟨Z927,Z4680,Z927,Z927⟩,⟨(R u91 Z1590 91),(R Z5973 u4 4),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),(R (R (R Z6854 u4 4) u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3388,Z7389,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3752,(R Z7575 u85 85),(R (R Z193 u72 72) u100 100)⟩,⟨Z1140,(R (R Z4872 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u121 Z2102 121),Z6305,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2905 104),Z7030,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z565,(R (R Z4002 u8 8) u72 72),(R (R (R Z7793 u35 35) u52 52) u99 99),Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5422,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6586 u35 35) u52 52) u99 99),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3118 57),(R Z7124 u52 52),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z759,Z4436,Z759,Z759⟩,⟨(R Z1499 u85 85),Z5718,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2568,(R Z6767 u4 4),Z2568,Z2568⟩,⟨Z3277,Z7280,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4744 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,(R (R Z6015 u4 4) u52 52),Z1631,Z1631⟩,⟨Z2783,(R Z6883 u4 4),Z2783,Z2783⟩,⟨Z3469,(R (R (R Z7414 u35 35) u85 85) u99 99),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7476,(R u65 Z19 65)⟩,⟨Z1031,(R (R Z4801 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1879 37),Z6105,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2827,Z6934,Z2827,Z2827⟩⟩,⟨⟨(R Z324 u8 8),Z3825,(R (R Z7627 u52 52) u85 85),(R Z324 u8 8)⟩,⟨Z1182,(R (R Z4903 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2219 u108 108),(R (R Z6368 u35 35) u99 99),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),Z7054,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z647 78),(R (R Z4048 u8 8) u72 72),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1379 91),Z5478,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6702,Z2414,Z2414⟩,⟨Z3187,Z7170,Z3187,Z3187⟩⟩,⟨⟨(R Z800 u14 14),Z4540,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u78 Z1529 78),Z5796,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2645 u99 99),(R Z6801 u4 4),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3302,Z7315,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,(R (R Z7503 u35 35) u99 99),(R u1 Z40 1)⟩,⟨Z1096,(R (R Z4823 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u101 Z1901 101),Z6167,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,(R Z6960 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z459,Z3866,Z7676,Z459⟩,⟨Z1210,Z5197,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6448 u85 85),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2975 121),Z7079,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z711 78),Z4210,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1396 27),Z5521,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2442 44),(R Z6731 u4 4),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3209,Z7209,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z859 65),Z4636,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z5871,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2699 u100 100),(R (R Z6825 u4 4) u52 52),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3326,Z7351,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,Z7555,(R u65 Z116 65)⟩,⟨Z1112,(R (R Z4848 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6249,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u104 Z2893 104),(R (R Z7003 u35 35) u99 99),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3974 u8 8) u72 72),(R Z7728 u52 52),(R u27 Z518 27)⟩,⟨Z1242,Z5341,Z1242,Z1242⟩,⟨(R u101 Z2304 101),Z6511,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R (R Z7103 u52 52) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z729,Z4328,Z729,Z729⟩,⟨(R u91 Z1428 91),Z5587,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),(R (R Z6751 u4 4) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7236,Z3264,Z3264⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨(R u91 Z1597 91),(R (R Z5979 u4 4) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2758,(R Z6871 u4 4),Z2758,Z2758⟩,⟨Z3415,Z7395,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3776,(R (R Z7584 u52 52) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1144 u85 85),(R (R Z4885 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,(R (R Z6314 u35 35) u99 99),Z2117,Z2117⟩,⟨(R u57 Z2918 57),Z7034,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z596,(R (R Z4014 u8 8) u72 72),(R Z7833 u52 52),Z596⟩,⟨Z1324,Z5431,Z1324,Z1324⟩,⟨(R u78 Z2359 78),(R (R Z6592 u35 35) u99 99),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z3138 121),(R (R (R Z7141 u35 35) u52 52) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z765,Z4448,Z765,Z765⟩,⟨Z1504,Z5724,Z1504,Z1504⟩,⟨Z2582,(R Z6774 u4 4),Z2582,Z2582⟩,⟨Z3281,Z7284,Z3281,Z3281⟩⟩,⟨⟨Z989,(R (R Z4773 u8 8) u72 72),Z989,Z989⟩,⟨Z1643,(R Z6022 u4 4),Z1643,Z1643⟩,⟨Z2793,Z6905,Z2793,Z2793⟩,⟨Z3475,(R Z7422 u85 85),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7481,(R u65 Z23 65)⟩,⟨Z1035,(R (R Z4809 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6118 u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2831,(R Z6942 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R Z349 u72 72),Z3830,(R (R Z7634 u35 35) u99 99),(R Z349 u72 72)⟩,⟨Z1194,Z4959,Z1194,Z1194⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6390,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2946,(R (R Z7059 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z699 78),Z4068,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1383 91),Z5491,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R Z6716 u4 4),Z2427,Z2427⟩,⟨Z3195,Z7185,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z807 78),Z4552,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1536 78),Z5801,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2678,(R (R Z6806 u4 4) u85 85),Z2678,Z2678⟩,⟨Z3306,(R (R (R Z7323 u35 35) u85 85) u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3615,(R (R Z7513 u35 35) u99 99),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1100,(R (R Z4827 u8 8) u72 72),Z1100,Z1100⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6181 u85 85),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2859,(R (R Z6967 u52 52) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R Z482 u14 14),Z3875,Z7681,(R Z482 u14 14)⟩,⟨Z1219,Z5224,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6460 u35 35) u99 99),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2979 121),Z7083,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z715 78),Z4240,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1400 27),Z5536,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R (R Z6735 u4 4) u85 85),Z2451,Z2451⟩,⟨Z3232,(R Z7216 u85 85),Z3232,Z3232⟩⟩,⟨⟨Z896,Z4652,Z896,Z896⟩,⟨(R u27 Z1564 27),(R Z5902 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),(R Z6833 u4 4),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3373,(R (R Z7367 u35 35) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3727,Z7560,(R Z139 u99 99)⟩,⟨Z1132,(R (R Z4854 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u104 Z2051 104),(R Z6277 u52 52),(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u104 Z2897 104),(R (R Z7007 u35 35) u99 99),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3986 u8 8) u72 72),(R (R Z7785 u35 35) u99 99),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z5370,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2313 101),Z6526,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R (R Z7109 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨Z738,Z4368,Z738,Z738⟩,⟨Z1455,Z5606,Z1455,Z1455⟩,⟨(R u121 Z2532 121),(R Z6758 u4 4),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R (R Z7259 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z941 27),Z4726,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1615,(R (R (R Z5994 u4 4) u35 35) u99 99),Z1615,Z1615⟩,⟨Z2771,(R Z6875 u4 4),Z2771,Z2771⟩,⟨Z3441,Z7399,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3789,(R (R (R (R Z7601 u35 35) u52 52) u85 85) u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,(R (R Z4889 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 Z2130 44),(R Z6333 u52 52),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2930 121),Z7038,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z608,(R (R Z4022 u8 8) u72 72),(R Z7838 u52 52),Z608⟩,⟨Z1331,Z5443,Z1331,Z1331⟩,⟨(R u78 Z2374 78),(R (R Z6598 u35 35) u99 99),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3149 121),Z7158,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z772,Z4486,Z772,Z772⟩,⟨Z1511,Z5735,Z1511,Z1511⟩,⟨(R Z2590 u98 98),(R Z6778 u4 4),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3288,(R Z7289 u52 52),Z3288,Z3288⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R (R Z4781 u8 8) u72 72),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1649,Z6044,Z1649,Z1649⟩,⟨Z2800,Z6915,Z2800,Z2800⟩,⟨Z3509,Z7431,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R (R Z7455 u35 35) u99 99),(R u1 Z5 1)⟩,⟨Z1022,(R (R Z4788 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1656,(R (R Z6066 u35 35) u99 99),Z1656,Z1656⟩,⟨Z2805,Z6927,Z2805,Z2805⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3814,(R (R Z7619 u52 52) u85 85),(R (R Z272 u14 14) u38 38)⟩,⟨Z1158,(R (R Z4896 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2164 u98 98) u108 108),Z6348,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7044 u35 35) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,(R (R Z4034 u8 8) u72 72),Z7846,Z618⟩,⟨Z1355,Z5460,Z1355,Z1355⟩,⟨Z2398,Z6662,Z2398,Z2398⟩,⟨Z3173,(R Z7163 u52 52),Z3173,Z3173⟩⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨Z1522,Z5751,Z1522,Z1522⟩,⟨(R Z2616 u52 52),(R Z6787 u4 4),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3295,Z7302,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R (R (R Z7492 u35 35) u85 85) u99 99),(R u65 Z28 65)⟩,⟨Z1057,(R (R Z4814 u8 8) u72 72),Z1057,Z1057⟩,⟨(R u101 Z1893 101),(R (R Z6134 u35 35) u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2840,(R (R Z6950 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R (R (R Z7656 u35 35) u52 52) u99 99),(R u1 Z411 1)⟩,⟨Z1199,Z5027,Z1199,Z1199⟩,⟨(R u44 Z2230 44),(R (R (R Z6414 u35 35) u85 85) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),Z7067,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4096,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1389 91),Z5505,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,(R (R (R Z6722 u4 4) u35 35) u99 99),Z2433,Z2433⟩,⟨Z3201,(R (R Z7193 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z816 78),Z4604,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1542 78),Z5816,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2688,(R (R (R Z6814 u4 4) u52 52) u85 85),Z2688,Z2688⟩,⟨Z3312,(R (R Z7334 u35 35) u99 99),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R (R Z7535 u35 35) u52 52) u99 99),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z4837 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u101 Z1941 101),Z6212,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6976,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u78 Z497 78),Z3881,(R (R Z7700 u35 35) u99 99),(R u78 Z497 78)⟩,⟨Z1229,Z5278,Z1229,Z1229⟩,⟨(R u37 Z2278 37),Z6482,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7093,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z720 78),Z4286,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1421 91),Z5556,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2470 104),(R Z6743 u4 4),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3247,(R Z7224 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z910,Z4670,Z910,Z910⟩,⟨(R u91 Z1584 91),(R Z5958 u4 4),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),(R (R (R Z6851 u4 4) u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3382,Z7386,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3747,(R Z7572 u85 85),(R (R Z190 u72 72) u100 100)⟩,⟨Z1137,(R (R Z4868 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u104 (R (R Z2062 u72 72) u100 100) 104),Z6296,(R u104 (R (R Z2062 u72 72) u100 100) 104),(R u104 (R (R Z2062 u72 72) u100 100) 104)⟩,⟨(R u104 Z2902 104),Z7026,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3996 u8 8) u72 72),(R (R Z7790 u35 35) u99 99),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5390,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R (R Z6581 u35 35) u99 99),Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7116,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z752,Z4404,Z752,Z752⟩,⟨(R Z1494 u85 85),Z5661,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2560 34),(R Z6763 u4 4),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3273,(R (R Z7264 u35 35) u99 99),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4737 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,(R Z6011 u4 4),Z1626,Z1626⟩,⟨(R Z2779 u38 38),(R (R Z6880 u4 4) u52 52),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3449,(R Z7407 u52 52),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R (R Z7459 u35 35) u99 99),(R u1 Z12 1)⟩,⟨Z1028,(R (R Z4798 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6094,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2815,Z6931,Z2815,Z2815⟩⟩,⟨⟨(R Z321 u8 8),Z3820,(R (R Z7623 u52 52) u85 85),(R Z321 u8 8)⟩,⟨Z1173,(R (R Z4900 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R Z2169 u98 98) u108 108),Z6357,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7050,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z642 u14 14),(R (R Z4042 u8 8) u72 72),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1369 27),Z5474,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2406,(R Z6694 u52 52),Z2406,Z2406⟩,⟨Z3180,(R Z7167 u52 52),Z3180,Z3180⟩⟩,⟨⟨Z796,Z4526,Z796,Z796⟩,⟨(R Z1526 u14 14),Z5793,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2641 u99 99),(R Z6795 u4 4),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3299,Z7309,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R Z7498 u85 85),(R u65 Z33 65)⟩,⟨Z1067,(R (R Z4820 u8 8) u72 72),Z1067,Z1067⟩,⟨(R u101 Z1897 101),Z6158,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2852,Z6956,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z7673,(R u65 Z437 65)⟩,⟨Z1203,Z5039,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6438 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2956 57),(R (R Z7073 u35 35) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z708 78),Z4116,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1393 91),Z5512,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R Z6728 u4 4),Z2438,Z2438⟩,⟨Z3206,Z7201,Z3206,Z3206⟩⟩,⟨⟨Z830,Z4620,Z830,Z830⟩,⟨(R u78 Z1546 78),Z5851,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2696 u100 100),(R (R (R Z6820 u4 4) u35 35) u99 99),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3316,Z7342,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z7552,(R u1 Z99 1)⟩,⟨Z1109,(R (R Z4845 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1974 37),Z6237,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2890,Z6981,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z504 78),Z3886,(R (R Z7704 u35 35) u99 99),(R u78 Z504 78)⟩,⟨Z1236,Z5337,Z1236,Z1236⟩,⟨(R u37 Z2287 37),(R (R Z6498 u35 35) u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7098 u35 35) u85 85) u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z725,Z4308,Z725,Z725⟩,⟨(R u91 Z1425 91),Z5578,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2481 104),(R Z6747 u4 4),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3260,Z7233,Z3260,Z3260⟩⟩,⟨⟨Z930,Z4684,Z930,Z930⟩,⟨(R u91 Z1591 91),(R Z5974 u4 4),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R (R (R Z6855 u4 4) u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3390,Z7390,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,Z3756,(R Z7577 u85 85),Z194⟩,⟨Z1141,(R (R Z4874 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u121 Z2106 121),Z6306,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2907,(R Z7031 u52 52),Z2907,Z2907⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4004 u8 8) u72 72),(R (R Z7794 u35 35) u99 99),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5424,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z6587 u35 35) u52 52) u99 99),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),Z7126,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z760,Z4440,Z760,Z760⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨Z2574,(R Z6768 u4 4),Z2574,Z2574⟩,⟨Z3278,Z7281,Z3278,Z3278⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4747 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,(R (R Z6016 u4 4) u52 52),Z1634,Z1634⟩,⟨Z2784,(R (R Z6892 u35 35) u99 99),Z2784,Z2784⟩,⟨Z3470,(R Z7417 u85 85),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7478,(R u65 Z20 65)⟩,⟨Z1032,(R (R Z4802 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1880 37),Z6109,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2828,Z6935,Z2828,Z2828⟩⟩,⟨⟨Z326,Z3826,(R (R Z7628 u52 52) u85 85),Z326⟩,⟨Z1183,Z4952,Z1183,Z1183⟩,⟨(R (R Z2220 u99 99) u108 108),Z6377,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2943 121),(R Z7055 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z648 78),Z4054,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1380 91),Z5480,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,(R Z6713 u4 4),Z2415,Z2415⟩,⟨Z3188,Z7171,Z3188,Z3188⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4542,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1530,Z5798,Z1530,Z1530⟩,⟨(R Z2646 u99 99),(R Z6803 u4 4),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3303,Z7318,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,Z7506,(R u1 Z41 1)⟩,⟨Z1097,(R (R Z4824 u8 8) u72 72),Z1097,Z1097⟩,⟨(R u101 Z1902 101),Z6169,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2856,(R (R (R Z6962 u35 35) u85 85) u99 99),Z2856,Z2856⟩⟩,⟨⟨Z475,Z3868,Z7677,Z475⟩,⟨Z1212,Z5204,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6449,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2976 121),Z7080,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z712 78),Z4222,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1397 27),Z5529,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2445,(R Z6732 u4 4),Z2445,Z2445⟩,⟨Z3210,Z7210,Z3210,Z3210⟩⟩,⟨⟨(R Z878 u85 85),Z4638,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),Z5872,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2700,(R Z6826 u4 4),Z2700,Z2700⟩,⟨Z3339,(R (R Z7364 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7556,(R u65 Z117 65)⟩,⟨Z1113,(R (R Z4850 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1998 101),(R (R Z6258 u35 35) u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2894,(R (R Z7004 u35 35) u99 99),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3976 u8 8) u72 72),(R (R Z7782 u35 35) u99 99),(R u27 Z522 27)⟩,⟨Z1245,Z5350,Z1245,Z1245⟩,⟨(R u101 Z2307 101),Z6513,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3074 u52 52),(R Z7104 u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z732,Z4336,Z732,Z732⟩,⟨(R u91 Z1429 91),Z5596,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),(R Z6752 u4 4),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7237,Z3265,Z3265⟩⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨(R u91 Z1598 91),(R Z5981 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2760,(R Z6872 u4 4),Z2760,Z2760⟩,⟨Z3417,Z7396,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3784,(R Z7585 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1145 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6325,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2923 57),Z7035,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z602,(R (R Z4016 u8 8) u72 72),Z7834,Z602⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z2367,(R (R Z6593 u35 35) u99 99),Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R Z7142 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z768,Z4464,Z768,Z768⟩,⟨Z1505,Z5725,Z1505,Z1505⟩,⟨Z2585,(R (R Z6775 u4 4) u52 52),Z2585,Z2585⟩,⟨Z3282,Z7285,Z3282,Z3282⟩⟩,⟨⟨Z990,(R (R Z4775 u8 8) u72 72),Z990,Z990⟩,⟨Z1646,(R Z6023 u4 4),Z1646,Z1646⟩,⟨Z2794,(R (R Z6908 u35 35) u99 99),Z2794,Z2794⟩,⟨Z3491,(R (R Z7425 u35 35) u99 99),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7483 u52 52),(R u65 Z24 65)⟩,⟨Z1036,(R (R Z4810 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1889 101),Z6121,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2834,Z6943,Z2834,Z2834⟩⟩,⟨⟨(R Z350 u72 72),Z3833,Z7640,(R Z350 u72 72)⟩,⟨(R Z1195 u85 85),Z4963,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2226 44),(R Z6401 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),Z7063,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4078,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1384 91),Z5494,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z6717 u4 4),Z2429,Z2429⟩,⟨Z3197,Z7186,Z3197,Z3197⟩⟩,⟨⟨Z809,Z4592,Z809,Z809⟩,⟨(R u78 Z1538 78),Z5804,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2680,(R (R Z6807 u4 4) u85 85),Z2680,Z2680⟩,⟨Z3307,(R Z7326 u85 85),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3616,(R Z7518 u52 52),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1101,(R (R Z4833 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6185,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2861,(R Z6968 u85 85),Z2861,Z2861⟩⟩,⟨⟨(R Z484 u14 14),Z3876,(R Z7682 u52 52),(R Z484 u14 14)⟩,⟨(R Z1222 u8 8),Z5231,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2242 44),Z6469,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2980 121),Z7084,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z716 78),Z4242,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1401 27),Z5537,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2454 44),(R Z6736 u4 4),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3233,(R (R (R Z7218 u35 35) u85 85) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z898,Z4656,Z898,Z898⟩,⟨(R u27 Z1566 27),Z5910,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2714 37),(R Z6834 u4 4),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3375,(R (R Z7368 u35 35) u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z175,Z3742,(R Z7562 u52 52),Z175⟩,⟨Z1133,(R (R Z4855 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u104 (R Z2058 u100 100) 104),Z6285,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨Z2898,(R (R Z7008 u35 35) u99 99),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3988 u8 8) u72 72),(R (R Z7786 u35 35) u99 99),(R u91 Z546 91)⟩,⟨(R Z1253 u72 72),Z5371,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2316 101),(R (R Z6577 u35 35) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z7112,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z739,Z4388,Z739,Z739⟩,⟨Z1467,Z5607,Z1467,Z1467⟩,⟨Z2541,(R Z6759 u4 4),Z2541,Z2541⟩,⟨Z3269,(R (R Z7260 u35 35) u99 99),Z3269,Z3269⟩⟩,⟨⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,(R (R (R Z5995 u4 4) u35 35) u99 99),Z1620,Z1620⟩,⟨(R Z2774 u38 38),(R Z6876 u4 4),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3443,Z7400,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z247,Z3792,(R (R (R Z7602 u35 35) u85 85) u99 99),Z247⟩,⟨Z1151,(R (R Z4890 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6336 u52 52),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2931 121),Z7039,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4024 u8 8) u72 72),(R Z7839 u52 52),(R Z613 u108 108)⟩,⟨Z1345,Z5447,Z1345,Z1345⟩,⟨Z2376,(R (R Z6599 u35 35) u99 99),Z2376,Z2376⟩,⟨(R u121 Z3150 121),(R Z7159 u52 52),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z773,Z4488,Z773,Z773⟩,⟨Z1513,Z5746,Z1513,Z1513⟩,⟨(R Z2591 u98 98),(R Z6779 u4 4),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3291,Z7290,Z3291,Z3291⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z4782 u8 8) u72 72),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1650,Z6046,Z1650,Z1650⟩,⟨Z2801,Z6916,Z2801,Z2801⟩,⟨Z3512,Z7433,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R (R Z7456 u35 35) u99 99),(R u1 Z6 1)⟩,⟨Z1025,(R (R Z4790 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1657,(R (R Z6068 u35 35) u99 99),Z1657,Z1657⟩,⟨Z2806,(R Z6928 u52 52),Z2806,Z2806⟩⟩,⟨⟨(R Z296 u72 72),Z3816,(R Z7620 u85 85),(R Z296 u72 72)⟩,⟨Z1160,(R (R Z4897 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6350 u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z7047,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z634,(R (R Z4036 u8 8) u72 72),(R Z7849 u52 52),Z634⟩,⟨Z1356,Z5461,Z1356,Z1356⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3174,Z7164,Z3174,Z3174⟩⟩,⟨⟨Z783,Z4520,Z783,Z783⟩,⟨(R Z1523 u14 14),Z5752,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6790 u4 4),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3296,Z7304,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z7495 u85 85),(R u65 Z29 65)⟩,⟨Z1063,(R (R Z4815 u8 8) u72 72),Z1063,Z1063⟩,⟨(R u101 Z1894 101),Z6145,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z6953,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R (R Z7657 u35 35) u99 99),(R u1 Z415 1)⟩,⟨(R Z1200 u85 85),Z5029,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6425 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2952 57),Z7068,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z705 78),Z4100,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1390 91),Z5507,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,(R Z6725 u4 4),Z2434,Z2434⟩,⟨Z3202,Z7196,Z3202,Z3202⟩⟩,⟨⟨(R u78 Z819 78),Z4608,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u78 Z1543 78),Z5820,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2691,(R (R Z6815 u4 4) u85 85),Z2691,Z2691⟩,⟨Z3313,Z7337,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R (R Z7536 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z4838 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1958,Z6213,Z1958,Z1958⟩,⟨(R (R Z2884 u40 40) u52 52),Z6977,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u78 Z498 78),Z3882,(R (R (R Z7701 u35 35) u52 52) u99 99),(R u78 Z498 78)⟩,⟨Z1231,Z5294,Z1231,Z1231⟩,⟨(R u37 Z2281 37),Z6488,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7094,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z721 78),Z4288,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1422 91),Z5568,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,(R (R Z6744 u4 4) u52 52),Z2471,Z2471⟩,⟨Z3257,(R Z7225 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z920,Z4672,Z920,Z920⟩,⟨(R u91 Z1585 91),(R Z5961 u4 4),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3384,Z7387,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3749,(R Z7573 u85 85),(R Z191 u100 100)⟩,⟨Z1138,(R (R Z4869 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u104 (R (R Z2063 u72 72) u100 100) 104),(R Z6300 u85 85),(R u104 (R (R Z2063 u72 72) u100 100) 104),(R u104 (R (R Z2063 u72 72) u100 100) 104)⟩,⟨Z2903,Z7028,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3998 u8 8) u72 72),(R (R (R Z7791 u35 35) u52 52) u99 99),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5419,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2341,(R (R Z6582 u35 35) u99 99),Z2341,Z2341⟩,⟨(R u57 Z3110 57),Z7117,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z755,Z4408,Z755,Z755⟩,⟨(R Z1495 u85 85),Z5662,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2561 34),(R Z6765 u4 4),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3274,Z7278,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4740 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1627,(R (R Z6013 u4 4) u52 52),Z1627,Z1627⟩,⟨Z2780,(R Z6881 u4 4),Z2780,Z2780⟩,⟨Z3462,Z7410,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R (R Z7460 u35 35) u99 99),(R u1 Z15 1)⟩,⟨Z1029,(R (R Z4799 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6100,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2817,Z6932,Z2817,Z2817⟩⟩,⟨⟨(R Z322 u8 8),Z3823,(R Z7624 u85 85),(R Z322 u8 8)⟩,⟨Z1180,(R (R Z4901 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2170,(R (R Z6365 u35 35) u99 99),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7051,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z4044 u8 8) u72 72),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1377 27),Z5475,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,(R Z6696 u52 52),Z2411,Z2411⟩,⟨Z3181,(R Z7168 u52 52),Z3181,Z3181⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4528,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1527,Z5794,Z1527,Z1527⟩,⟨Z2642,(R (R (R Z6797 u4 4) u35 35) u99 99),Z2642,Z2642⟩,⟨Z3300,(R (R Z7311 u35 35) u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3598,(R Z7499 u85 85),(R u65 Z34 65)⟩,⟨Z1068,(R (R Z4821 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u101 Z1898 101),Z6162,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2853,Z6958,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R Z7674 u52 52),(R u65 Z443 65)⟩,⟨Z1206,Z5051,Z1206,Z1206⟩,⟨(R u44 Z2235 44),(R Z6442 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),Z7076,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z709 78),Z4120,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1394,Z5518,Z1394,Z1394⟩,⟨Z2439,(R Z6729 u4 4),Z2439,Z2439⟩,⟨Z3207,Z7203,Z3207,Z3207⟩⟩,⟨⟨(R u1 Z836 1),Z4622,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1548,Z5869,Z1548,Z1548⟩,⟨(R Z2697 u100 100),(R Z6823 u4 4),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3317,(R (R Z7344 u35 35) u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R Z7553 u52 52),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z4846 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6241 u85 85),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6983 u35 35) u99 99),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z509,Z3891,Z7721,Z509⟩,⟨Z1238,Z5338,Z1238,Z1238⟩,⟨(R u37 Z2290 37),(R (R Z6500 u35 35) u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7101 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z726,Z4312,Z726,Z726⟩,⟨(R u91 Z1426 91),Z5579,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2484 u108 108),(R Z6748 u4 4),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3262,(R Z7234 u52 52),Z3262,Z3262⟩⟩,⟨⟨Z931,Z4688,Z931,Z931⟩,⟨(R u91 Z1592 91),(R (R Z5977 u4 4) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2748 u85 85),(R Z6869 u4 4),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3412,(R Z7392 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3757,(R (R (R Z7579 u35 35) u85 85) u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1142 u85 85),(R (R Z4875 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2109 121),Z6308,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),(R Z7032 u52 52),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4006 u8 8) u72 72),(R (R Z7795 u35 35) u99 99),(R u44 Z584 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5425,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z6588 u35 35) u52 52) u99 99),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7139 u35 35) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z761,Z4442,Z761,Z761⟩,⟨Z1501,Z5722,Z1501,Z1501⟩,⟨Z2578,(R (R (R Z6770 u4 4) u35 35) u99 99),Z2578,Z2578⟩,⟨Z3279,Z7282,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4749 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,(R Z6018 u4 4),Z1640,Z1640⟩,⟨Z2790,Z6895,Z2790,Z2790⟩,⟨Z3471,(R (R Z7419 u52 52) u85 85),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7479 u52 52),(R u65 Z21 65)⟩,⟨Z1033,(R (R Z4804 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1881 37),Z6113,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2829,(R (R Z6937 u35 35) u99 99),Z2829,Z2829⟩⟩,⟨⟨Z343,Z3828,(R (R Z7629 u52 52) u85 85),Z343⟩,⟨Z1184,Z4957,Z1184,Z1184⟩,⟨(R (R Z2221 u99 99) u108 108),Z6381,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2944 121),Z7056,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z670,Z4060,Z670,Z670⟩,⟨(R u91 Z1381 91),Z5485,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R Z6714 u4 4),Z2418,Z2418⟩,⟨Z3192,Z7172,Z3192,Z3192⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4548,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u78 Z1534 78),Z5799,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2675,(R Z6804 u4 4),Z2675,Z2675⟩,⟨Z3304,(R Z7320 u85 85),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3613,Z7507,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1098,(R (R Z4825 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u101 Z1903 101),Z6177,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2857,(R Z6965 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R Z480 u14 14),Z3873,Z7679,(R Z480 u14 14)⟩,⟨Z1214,Z5211,Z1214,Z1214⟩,⟨(R u44 Z2239 44),(R (R Z6457 u35 35) u99 99),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),Z7081,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z713 78),Z4226,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1398 27),Z5530,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R Z6733 u4 4),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3211,Z7212,Z3211,Z3211⟩⟩,⟨⟨Z883,Z4644,Z883,Z883⟩,⟨(R u27 Z1559 27),Z5882,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),(R Z6827 u4 4),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3341,(R (R Z7365 u35 35) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,Z7558,(R u65 Z125 65)⟩,⟨Z1114,(R (R Z4851 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1999 101),Z6269,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u104 Z2895 104),(R (R (R Z7005 u35 35) u52 52) u99 99),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3982 u8 8) u72 72),(R (R (R Z7783 u35 35) u52 52) u99 99),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z5352,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2310 101),(R Z6517 u52 52),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3093,(R Z7105 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z733,Z4342,Z733,Z733⟩,⟨(R u91 Z1430 91),Z5604,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),(R Z6753 u4 4),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,Z7242,Z3266,Z3266⟩⟩,⟨⟨Z935,Z4720,Z935,Z935⟩,⟨Z1606,(R Z5986 u4 4),Z1606,Z1606⟩,⟨Z2764,(R Z6873 u4 4),Z2764,Z2764⟩,⟨Z3418,Z7397,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3786,(R (R (R Z7599 u35 35) u85 85) u99 99),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1146 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u34 Z2122 34),Z6326,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2925 57),Z7036,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z603,(R (R Z4018 u8 8) u72 72),Z7835,Z603⟩,⟨Z1329,Z5434,Z1329,Z1329⟩,⟨(R u78 Z2368 78),(R (R Z6594 u35 35) u99 99),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z3143 121),(R (R Z7143 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z770,Z4468,Z770,Z770⟩,⟨Z1507,Z5729,Z1507,Z1507⟩,⟨(R Z2588 u98 98),(R Z6776 u4 4),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,(R Z7287 u52 52),Z3283,Z3283⟩⟩,⟨⟨Z1000,(R (R Z4777 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1647,(R Z6026 u4 4),Z1647,Z1647⟩,⟨Z2796,Z6911,Z2796,Z2796⟩,⟨Z3495,Z7428,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R Z7485 u52 52),(R u65 Z25 65)⟩,⟨Z1037,(R (R Z4811 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1890 101),Z6125,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2836,Z6945,Z2836,Z2836⟩⟩,⟨⟨Z352,Z3837,Z7642,Z352⟩,⟨(R Z1196 u85 85),Z5003,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2227 44),(R Z6402 u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),(R Z7064 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4088,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1385 91),Z5496,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,(R (R Z6718 u4 4) u85 85),Z2430,Z2430⟩,⟨Z3198,Z7188,Z3198,Z3198⟩⟩,⟨⟨Z810,Z4594,Z810,Z810⟩,⟨Z1539,Z5811,Z1539,Z1539⟩,⟨Z2682,(R (R (R (R Z6809 u4 4) u35 35) u85 85) u99 99),Z2682,Z2682⟩,⟨Z3308,(R (R Z7328 u52 52) u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7519,(R u65 Z62 65)⟩,⟨Z1102,(R (R Z4834 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6197 u35 35) u99 99),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2863,(R Z6969 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R Z485 u14 14),Z3877,Z7686,(R Z485 u14 14)⟩,⟨(R Z1224 u8 8),Z5259,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6472,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2981 121),(R (R Z7086 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z717 78),Z4246,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1402 27),Z5538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2463 104),(R Z6737 u4 4),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3234,(R Z7221 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z901,Z4660,Z901,Z901⟩,⟨(R u27 Z1571 27),Z5946,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2716 37),(R (R Z6835 u4 4) u52 52),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3376,(R (R Z7369 u35 35) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z181,Z3743,Z7565,Z181⟩,⟨Z1134,(R (R Z4856 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u104 (R (R Z2059 u72 72) u100 100) 104),Z6286,(R u104 (R (R Z2059 u72 72) u100 100) 104),(R u104 (R (R Z2059 u72 72) u100 100) 104)⟩,⟨(R u104 Z2899 104),Z7022,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3990 u8 8) u72 72),(R (R (R Z7787 u35 35) u52 52) u99 99),(R u91 Z548 91)⟩,⟨Z1254,Z5372,Z1254,Z1254⟩,⟨(R u101 Z2317 101),(R (R Z6578 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),Z7113,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z742,Z4394,Z742,Z742⟩,⟨Z1469,Z5617,Z1469,Z1469⟩,⟨(R u34 Z2547 34),(R (R Z6760 u4 4) u52 52),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3270,(R (R (R Z7261 u35 35) u52 52) u99 99),Z3270,Z3270⟩⟩,⟨⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,(R (R (R Z5996 u4 4) u35 35) u99 99),Z1621,Z1621⟩,⟨(R Z2776 u38 38),(R Z6877 u4 4),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3445,(R (R Z7402 u35 35) u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3810,(R (R (R Z7603 u35 35) u85 85) u99 99),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1152,(R (R Z4891 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6338,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2932 121),(R Z7040 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4026 u8 8) u72 72),Z7840,(R Z614 u108 108)⟩,⟨Z1347,Z5452,Z1347,Z1347⟩,⟨Z2382,(R (R Z6600 u35 35) u99 99),Z2382,Z2382⟩,⟨Z3155,Z7160,Z3155,Z3155⟩⟩,⟨⟨Z774,Z4492,Z774,Z774⟩,⟨Z1515,Z5747,Z1515,Z1515⟩,⟨(R Z2592 u98 98),(R (R Z6780 u4 4) u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3292,Z7292,Z3292,Z3292⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R (R Z4784 u8 8) u72 72),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1653,(R Z6050 u85 85),Z1653,Z1653⟩,⟨Z2802,(R Z6919 u85 85),Z2802,Z2802⟩,⟨Z3515,(R (R Z7435 u35 35) u99 99),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R (R (R Z7457 u35 35) u52 52) u99 99),(R u1 Z9 1)⟩,⟨Z1026,(R (R Z4795 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1658,(R Z6086 u52 52),Z1658,Z1658⟩,⟨Z2811,Z6929,Z2811,Z2811⟩⟩,⟨⟨Z300,Z3817,(R Z7621 u85 85),Z300⟩,⟨Z1162,(R (R Z4898 u8 8) u72 72),Z1162,Z1162⟩,⟨(R (R Z2167 u98 98) u108 108),Z6353,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z7048,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z4038 u8 8) u72 72),(R Z7850 u52 52),(R Z639 u14 14)⟩,⟨Z1357,Z5462,Z1357,Z1357⟩,⟨Z2404,Z6665,Z2404,Z2404⟩,⟨Z3178,Z7165,Z3178,Z3178⟩⟩,⟨⟨Z784,Z4522,Z784,Z784⟩,⟨(R Z1524 u14 14),Z5789,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2619 u35 35) u52 52),(R (R Z6793 u4 4) u85 85),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,⟨Z3297,(R Z7307 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7496 u85 85),(R u65 Z30 65)⟩,⟨Z1065,(R (R Z4817 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u101 Z1895 101),(R Z6153 u52 52),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2847,Z6954,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z424 1),Z3859,(R (R Z7658 u35 35) u99 99),(R u1 Z424 1)⟩,⟨Z1201,Z5032,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6433 u52 52) u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2953 57),Z7070,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z706 78),Z4108,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1391 91),Z5509,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,(R Z6726 u4 4),Z2435,Z2435⟩,⟨Z3204,(R Z7198 u52 52),Z3204,Z3204⟩⟩,⟨⟨Z822,Z4610,Z822,Z822⟩,⟨Z1544,Z5822,Z1544,Z1544⟩,⟨(R Z2694 u100 100),(R (R Z6816 u4 4) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3314,Z7338,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R (R Z7537 u35 35) u99 99),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z4840 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6225,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2888 104),(R Z6978 u52 52),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z501,Z3883,(R (R Z7702 u35 35) u99 99),Z501⟩,⟨Z1232,Z5327,Z1232,Z1232⟩,⟨(R u37 Z2284 37),Z6489,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7095 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z723 78),Z4292,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1423 91),Z5574,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2475 104),(R Z6745 u4 4),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3258,(R (R Z7229 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨Z921,Z4676,Z921,Z921⟩,⟨(R u91 Z1586 91),(R Z5963 u4 4),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),(R (R (R Z6853 u4 4) u35 35) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3386,(R Z7388 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3750,(R (R Z7574 u52 52) u85 85),(R (R Z192 u72 72) u100 100)⟩,⟨Z1139,(R (R Z4870 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u121 Z2093 121),Z6301,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2904 104),Z7029,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4000 u8 8) u72 72),(R (R (R Z7792 u35 35) u52 52) u99 99),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5420,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),(R (R (R Z6585 u35 35) u52 52) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7119 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z758,Z4420,Z758,Z758⟩,⟨(R Z1498 u85 85),Z5691,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2563 u52 52),(R (R Z6766 u4 4) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3275,(R Z7279 u52 52),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4742 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R (R Z6014 u4 4) u52 52),Z1628,Z1628⟩,⟨Z2781,(R Z6882 u4 4),Z2781,Z2781⟩,⟨Z3465,(R Z7411 u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3545,Z7474,(R (R u1 Z18 1) u33 33)⟩,⟨Z1030,(R (R Z4800 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6101,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2824,(R Z6933 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R Z323 u8 8),Z3824,(R Z7625 u85 85),(R Z323 u8 8)⟩,⟨Z1181,(R (R Z4902 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6366 u35 35) u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),Z7052,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z645 78),(R (R Z4046 u8 8) u72 72),(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1378 91),Z5477,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2412,(R Z6698 u52 52),Z2412,Z2412⟩,⟨Z3186,(R Z7169 u52 52),Z3186,Z3186⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4532,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1528,Z5795,Z1528,Z1528⟩,⟨(R Z2644 u99 99),(R Z6800 u4 4),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3301,Z7314,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z7501,Z35⟩,⟨Z1095,(R (R Z4822 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z6165,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2854,(R Z6959 u85 85),Z2854,Z2854⟩⟩,⟨⟨Z455,Z3864,Z7675,Z455⟩,⟨Z1208,Z5194,Z1208,Z1208⟩,⟨(R u44 Z2236 44),(R Z6445 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),(R Z7078 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z710 78),Z4198,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1395 27),Z5519,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2441 44),(R Z6730 u4 4),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3208,(R (R Z7206 u35 35) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z842 1),Z4628,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1553,Z5870,Z1553,Z1553⟩,⟨(R Z2698 u100 100),(R Z6824 u4 4),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3321,Z7347,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,Z7554,(R u65 Z115 65)⟩,⟨Z1111,(R (R Z4847 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6245,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2892,Z6990,Z2892,Z2892⟩⟩,⟨⟨Z512,(R (R Z3894 u8 8) u72 72),(R Z7727 u52 52),Z512⟩,⟨Z1240,Z5340,Z1240,Z1240⟩,⟨(R u37 Z2291 37),Z6509,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7102 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z728,Z4324,Z728,Z728⟩,⟨(R u91 Z1427 91),Z5584,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),(R Z6750 u4 4),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,Z7235,Z3263,Z3263⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨(R u91 Z1596 91),(R (R Z5978 u4 4) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,(R (R Z6870 u4 4) u52 52),Z2753,Z2753⟩,⟨Z3413,(R Z7393 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3763,(R Z7582 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1143 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2112,(R (R Z6313 u35 35) u99 99),Z2112,Z2112⟩,⟨(R u57 Z2916 57),(R Z7033 u52 52),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z593,(R (R Z4008 u8 8) u72 72),(R (R Z7796 u35 35) u99 99),Z593⟩,⟨Z1307,Z5428,Z1307,Z1307⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6590 u35 35) u99 99),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7140 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨Z1502,Z5723,Z1502,Z1502⟩,⟨Z2580,(R Z6773 u4 4),Z2580,Z2580⟩,⟨Z3280,(R Z7283 u52 52),Z3280,Z3280⟩⟩,⟨⟨Z985,(R (R Z4770 u8 8) u72 72),Z985,Z985⟩,⟨Z1641,(R Z6019 u4 4),Z1641,Z1641⟩,⟨Z2792,Z6902,Z2792,Z2792⟩,⟨Z3472,(R Z7420 u85 85),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7480,(R u65 Z22 65)⟩,⟨Z1034,(R (R Z4806 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1885 37),(R Z6117 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2830,Z6940,Z2830,Z2830⟩⟩,⟨⟨(R Z348 u72 72),Z3829,(R Z7631 u85 85),(R Z348 u72 72)⟩,⟨Z1193,Z4958,Z1193,Z1193⟩,⟨(R u44 Z2224 44),Z6384,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z7057,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4064,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1382 91),Z5490,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,(R Z6715 u4 4),Z2424,Z2424⟩,⟨Z3193,Z7182,Z3193,Z3193⟩⟩,⟨⟨(R u78 Z804 78),Z4550,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1535,Z5800,Z1535,Z1535⟩,⟨Z2677,(R Z6805 u4 4),Z2677,Z2677⟩,⟨Z3305,(R Z7321 u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7509,(R u1 Z43 1)⟩,⟨Z1099,(R (R Z4826 u8 8) u72 72),Z1099,Z1099⟩,⟨(R u101 Z1904 101),Z6179,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2858,(R Z6966 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z481 u14 14),Z3874,Z7680,(R Z481 u14 14)⟩,⟨Z1216,Z5221,Z1216,Z1216⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6458 u35 35) u99 99),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2978 121),(R Z7082 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z714 78),Z4228,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1399 27),Z5533,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),(R Z6734 u4 4),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3219,(R Z7215 u85 85),Z3219,Z3219⟩⟩,⟨⟨Z894,Z4648,Z894,Z894⟩,⟨(R u27 Z1560 27),Z5894,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2710 37),(R (R (R Z6830 u4 4) u35 35) u99 99),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3372,(R (R (R Z7366 u35 35) u52 52) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7559,(R u65 Z126 65)⟩,⟨Z1115,(R (R Z4852 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z2000 101),Z6273,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2896,(R (R Z7006 u35 35) u99 99),Z2896,Z2896⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3984 u8 8) u72 72),(R (R Z7784 u35 35) u99 99),(R u91 Z541 91)⟩,⟨(R Z1250 u72 72),Z5361,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2311 101),Z6525,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,(R Z7106 u85 85),Z3096,Z3096⟩⟩,⟨⟨Z735,Z4348,Z735,Z735⟩,⟨Z1447,Z5605,Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R (R (R Z6755 u4 4) u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z7246,Z3267,Z3267⟩⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1614,(R (R (R Z5993 u4 4) u35 35) u99 99),Z1614,Z1614⟩,⟨Z2768,(R (R Z6874 u4 4) u52 52),Z2768,Z2768⟩,⟨Z3420,(R Z7398 u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3787,(R (R (R Z7600 u35 35) u85 85) u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1147,(R (R Z4888 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6328,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2929 57),Z7037,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,(R (R Z4020 u8 8) u72 72),(R Z7837 u52 52),Z605⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R u78 Z2371 78),(R (R Z6597 u35 35) u99 99),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3144 121),(R (R Z7144 u35 35) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z771,Z4480,Z771,Z771⟩,⟨Z1509,Z5731,Z1509,Z1509⟩,⟨Z2589,(R Z6777 u4 4),Z2589,Z2589⟩,⟨Z3284,(R Z7288 u52 52),Z3284,Z3284⟩⟩,⟨⟨(R Z1011 u52 52),(R (R Z4780 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1648,Z6030,Z1648,Z1648⟩,⟨Z2797,Z6914,Z2797,Z2797⟩,⟨Z3508,(R Z7430 u52 52),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7487,(R u65 Z26 65)⟩,⟨Z1040,(R (R Z4812 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1891 101),Z6126,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R Z6946 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z406,Z3839,(R (R Z7654 u35 35) u99 99),Z406⟩,⟨(R Z1197 u85 85),Z5022,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6405 u85 85),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2949 57),Z7065,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4090,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1387 91),Z5498,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,(R Z6719 u4 4),Z2431,Z2431⟩,⟨Z3199,(R Z7189 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z813,Z4596,Z813,Z813⟩,⟨(R u78 Z1540 78),Z5812,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2684,(R (R Z6812 u4 4) u85 85),Z2684,Z2684⟩,⟨Z3309,(R Z7329 u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7533 u35 35) u99 99),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z4835 u8 8) u72 72),Z1103,Z1103⟩,⟨(R u101 Z1939 101),(R (R Z6199 u35 35) u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2868,(R Z6970 u85 85),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z486 78),Z3879,Z7687,(R u78 Z486 78)⟩,⟨(R Z1225 u8 8),Z5264,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2246 44),(R Z6477 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2982 121),Z7089,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z718 78),Z4250,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u27 Z1403 27),Z5540,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2464,(R (R (R Z6739 u4 4) u35 35) u99 99),Z2464,Z2464⟩,⟨Z3236,(R Z7222 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z906,Z4662,Z906,Z906⟩,⟨(R u27 Z1572 27),(R Z5954 u4 4),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2719 37),(R Z6837 u4 4),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3378,(R Z7384 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3745,(R Z7567 u85 85),(R Z188 u72 72)⟩,⟨Z1135,(R (R Z4857 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z6289,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,⟨Z2900,Z7024,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3992 u8 8) u72 72),(R (R Z7788 u35 35) u99 99),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5382,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z6579 u35 35) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z7114 u52 52),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z747,Z4396,Z747,Z747⟩,⟨Z1470,Z5618,Z1470,Z1470⟩,⟨(R u34 Z2551 34),(R Z6761 u4 4),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3271,(R (R Z7262 u35 35) u99 99),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4734 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1622,(R Z6005 u4 4),Z1622,Z1622⟩,⟨(R Z2777 u38 38),(R (R Z6878 u4 4) u52 52),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3446,Z7405,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3811,(R (R (R Z7604 u35 35) u85 85) u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨Z1155,(R (R Z4892 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u34 Z2134 34),Z6340,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2933 121),Z7041,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4028 u8 8) u72 72),Z7841,(R Z616 u108 108)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨Z2388,(R Z6657 u52 52),Z2388,Z2388⟩,⟨Z3158,Z7161,Z3158,Z3158⟩⟩,⟨⟨Z775,Z4500,Z775,Z775⟩,⟨Z1518,Z5748,Z1518,Z1518⟩,⟨(R Z2593 u98 98),(R Z6781 u4 4),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3293,(R (R Z7298 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨Z1018,(R (R Z4785 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1654,(R Z6052 u85 85),Z1654,Z1654⟩,⟨Z2803,Z6920,Z2803,Z2803⟩,⟨Z3517,Z7438,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29555 ok29555)
