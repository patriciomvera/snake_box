import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s21312 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17047249022) (lf 155655) (lf 155655)) (node (lf 9002857885867424759956) (lf 16577511494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 882802289357127728) (lf 15101239497) (lf 15101239497)) (lf 974935)) (node (node (lf 954846693886673028) (lf 1035937874786959432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139101174472885) (lf 96766955749396) (lf 139101174472885) (lf 139101174472885)) (lf 1843297) (lf 9445881518900173848766)) (node (node (lf 6510092321) (lf 123156980039726) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910847266882) (lf 127555160834096) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 128108608643239) (lf 3506487)) (node (node (lf 3959808043) (lf 9150485872852442087464) (lf 3959808043) (lf 3959808043)) (node (lf 6375989263) (lf 891790796914212878) (lf 6375989263) (lf 6375989263)) (lf 13503584176538181550126) (lf 3285391))) (node (node (node (lf 1597587) (lf 1026927928699289640) (lf 1597587) (lf 1597587)) (node (lf 2023615) (lf 882803943187972116) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 8707908145663846449220) (lf 6376104027) (lf 6376104027)) (lf 9445854497302812360888)) (node (node (lf 1253401) (lf 1135024766928781398) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 120956614574106) (lf 8523341871) (lf 8523341871)) (lf 15101321377) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 125356808634426) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 122058944790596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500738633) (lf 3293509)) (node (node (lf 892989) (lf 8265042170506912530496) (lf 892989) (lf 892989)) (node (lf 14698569875) (lf 999887084515049504) (lf 14698569875) (lf 14698569875)) (lf 17248919729) (lf 3187075))) (node (node (node (lf 891803995751956615) (lf 900827139937992756) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12416622761) (lf 107764152664132) (lf 12416622761) (lf 12416622761)) (lf 1567305453124927572) (lf 70926889492573)) (node (node (lf 102815008776339) (lf 1144040762276560998) (lf 102815008776339) (lf 102815008776339)) (node (lf 96718788228421268288241696) (lf 129753110380576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 59930430971973) (lf 3514795)) (node (node (lf 3154452519) (lf 139651399532616) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 15972810832) (lf 13490512069) (lf 13490512069)) (lf 16712016073) (lf 3391829)) (node (node (lf 4362477615) (lf 9150620998433449492552) (lf 4362477615) (lf 4362477615)) (node (lf 16443482325) (lf 7231970443788607258660) (lf 16443482325) (lf 16443482325)) (lf 2023651) (lf 900827138058944536))) (node (node (node (lf 663601) (lf 954870336271843392) (lf 663601) (lf 663601)) (node (lf 9224227824150620029082) (lf 90169483231246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 105785658228184424664186958) (lf 139104664527037)) (node (node (lf 122606352326799) (lf 136350046027806) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197695649) (lf 12616957994) (lf 141300197695649) (lf 141300197695649)) (lf 134706081079493) (lf 3408169)) (node (node (lf 10920940892388331929636) (lf 126459138850916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794243) (lf 140753461313646) (lf 1794243) (lf 1794243)) (lf 1941613) (lf 3375457)) (node (node (lf 1482931) (lf 12013830180) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 107757508788266) (lf 14430134471) (lf 14430134471)) (lf 7852564565) (lf 13087801408)))) (node (node (node (node (lf 1138821) (lf 1008913529518686238) (lf 1138821) (lf 1138821)) (node (lf 466967) (lf 16577691740) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 8191345257408394657840) (lf 14295834777) (lf 14295834777)) (lf 2023639)) (node (node (lf 954862087250813060) (lf 1144024269602144328) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551351550138) (lf 9932767252) (lf 138551351550138) (lf 138551351550138)) (lf 70925010329681) (lf 70927023841377)) (node (node (lf 105563922088088) (lf 138550143057966) (lf 105563922088088) (lf 105563922088088)) (node (lf 125907840344261) (lf 107764756545596) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266394310) (lf 3473723)) (node (node (lf 7315267627) (lf 9371954888128416448552) (lf 7315267627) (lf 7315267627)) (node (lf 13893165199) (lf 999880487445282836) (lf 13893165199) (lf 13893165199)) (lf 16040911023) (lf 3391859))) (node (node (node (lf 13221666949) (lf 1135014319756378152) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361316282518) (lf 16576544810) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 1062958370958999622) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 1261038684137005078) (lf 1117015862219309152) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953575583) (lf 130852219371546) (lf 12953575583) (lf 12953575583)) (lf 141302345474209) (lf 17249067233)) (node (node (lf 125906229436579) (lf 139650460008506) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520135) (lf 140750642741316) (lf 127007083520135) (lf 127007083520135)) (lf 13282196222757368004680) (lf 3293511)) (node (node (lf 91276186993368266130636814) (lf 9298167925027583557696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045637) (lf 8560136014899087638560) (lf 64327672045637) (lf 64327672045637)) (lf 130857723297968) (lf 3416479))) (node (node (node (lf 3154370575) (lf 1035935128759353396) (lf 3154370575) (lf 3154370575)) (node (lf 12953526425) (lf 1112519962998456388) (lf 12953526425) (lf 12953526425)) (lf 139103322218709) (lf 114852675792889672658419772)) (node (node (lf 981886983751221386) (lf 1144050657881211000) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691421873) (lf 96768029491236) (lf 106115691421873) (lf 106115691421873)) (lf 107598678058756990325784612) (lf 3326229)) (node (node (lf 11745435815) (lf 136353669906516) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325892) (lf 129757136912476) (lf 127556839325892) (lf 127556839325892)) (lf 1925227) (lf 3473751)) (node (node (lf 4362477615) (lf 9372063005305799114848) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 846773490995822634) (lf 134705007206597) (lf 134705007206597)) (lf 2056371) (lf 1035935126880305176))) (node (node (node (lf 14161191059) (lf 1026927930309902400) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 107761669537806) (lf 35738222026805) (lf 35738222026805)) (lf 123710025195679) (lf 9445872513900345131196)) (node (node (lf 7010483411371519295630) (lf 102265856147496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602264933595545760) (lf 14764703786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9003074085041039229124) (lf 3359023)) (node (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925259) (lf 6936714440123032567822) (lf 1925259) (lf 1925259)) (lf 15906726117) (lf 3375461)) (node (node (lf 1482805) (lf 974890) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 120952453726250) (lf 122609976631495) (lf 122609976631495)) (lf 16712114405) (lf 14228676692)))) (node (node (node (node (lf 1138823) (lf 1144021518340046878) (lf 1138823) (lf 1138823)) (node (lf 1515687) (lf 15839158380) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 8707746011679214305340) (lf 16711950489) (lf 16711950489)) (lf 113643749955258445950943288)) (node (node (lf 5838725143) (lf 1035944475614822484) (lf 5838725143) (lf 5838725143)) (node (lf 4362592315) (lf 130851816718356) (lf 4362592315) (lf 4362592315)) (lf 70925010313249) (lf 70927023611969)) (node (node (lf 1008911880453079192) (lf 109963242962996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 122058407919676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870067985174806694) (lf 3440961)) (node (node (lf 499755) (lf 9298194933431208296488) (lf 499755) (lf 499755)) (node (lf 5436465225) (lf 8117450179329202356244) (lf 5436465225) (lf 5436465225)) (lf 9372022478413690945710) (lf 3252619))) (node (node (node (lf 4764852231) (lf 900827139535339566) (lf 4764852231) (lf 4764852231)) (node (lf 8120639541) (lf 140749501890602) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 1071978764487606352) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 10805780631) (lf 1144037459983581280) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 96767761055776) (lf 17114325179) (lf 17114325179)) (lf 15504023779) (lf 17249050849)) (node (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 127556637229126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835916005) (lf 3260747)) (node (node (lf 131403384938639) (lf 9372081002112122585152) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 90165322530852) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 958563) (lf 3408255))) (node (node (node (lf 927837191354310794) (lf 900827140340645946) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9150449853405299277976) (lf 135805256138832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1135030266232520908) (lf 139105067180221)) (node (node (lf 18144022421519) (lf 92369580261406) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197744817) (lf 11006509092) (lf 141300197744817) (lf 141300197744817)) (lf 130307497681093) (lf 3473689)) (node (node (lf 15503515811) (lf 136353804124246) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 129757271130206) (lf 1679555) (lf 1679555)) (lf 8255299691) (lf 3195229)) (node (node (lf 4362477609) (lf 12013649934) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 999895880608120874) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157) (lf 10604339230))) (node (node (node (lf 46732801155093) (lf 1135012668542779456) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 122055320911886) (lf 68723570860085) (lf 68723570860085)) (lf 140202699612319) (lf 2089087)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 15972810794) (lf 565315) (lf 565315)) (lf 9003074085041038983332) (lf 3391797)) (node (node (lf 128105521160357) (lf 139654889193596) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 7305703364793423233038) (lf 15906611405) (lf 15906611405)) (lf 15906676941) (lf 3359079)) (node (node (lf 103916265447589) (lf 11812134960) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 1071977664975962154) (lf 16711868629) (lf 16711868629)) (lf 16980549845) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 900827139132686376) (lf 1204363) (lf 1204363)) (node (lf 1466535) (lf 17181335680) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 891820483728162884) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16712114409)) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 4228341807) (lf 103364428267546) (lf 4228341807) (lf 4228341807)) (lf 15101321437) (lf 70926620958785)) (node (node (lf 1017911383462019235) (lf 105565599039546) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 140750105870396) (lf 1630279) (lf 1630279)) (lf 57731273498665) (lf 3178821)) (node (node (lf 499761) (lf 7084387492795500675124) (lf 499761) (lf 499761)) (node (lf 14698586323) (lf 84667764391962) (lf 14698586323) (lf 14698586323)) (lf 16040927409) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1035935128356700206) (lf 11208351879) (lf 11208351879)) (node (lf 3825541145) (lf 1112516663121346608) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 9445732885811436437596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 828750302635278484) (lf 1135032463510175844) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581121) (lf 10738073632) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 141303956119745)) (node (node (lf 8412526037914533249156) (lf 125357748158536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 14764703824) (lf 44535120453701) (lf 44535120453701)) (lf 16712016101) (lf 3211601)) (node (node (lf 1071953480082833550) (lf 9298167929425630068808) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785989) (lf 1153011673150603300) (lf 121510330785989) (lf 121510330785989)) (lf 2007267) (lf 13087473688))) (node (node (node (lf 663567) (lf 1116999922454822970) (lf 663567) (lf 663567)) (node (lf 138001528627387) (lf 1112519965682810988) (lf 138001528627387) (lf 138001528627387)) (lf 69825498701911) (lf 141304224653533)) (node (node (lf 122606352326811) (lf 117658348077086) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557105825) (lf 129753378816036) (lf 106115557105825) (lf 106115557105825)) (lf 130307766132933) (lf 3195163)) (node (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 130857453863016) (lf 1695939) (lf 1695939)) (lf 16846266603) (lf 3211615)) (node (node (lf 12953460905) (lf 16577101844) (lf 12953460905) (lf 12953460905)) (node (lf 12618104422856248672278) (lf 999902477677985834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131061) (lf 11678081070))) (node (node (node (lf 99516071190675) (lf 954873085252239432) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389140541) (lf 140747018862606) (lf 8389140541) (lf 8389140541)) (lf 9371954918371161194654) (lf 115457138711704186634616894)) (node (node (lf 6509830175) (lf 138549740404776) (lf 6509830175) (lf 6509830175)) (node (lf 1728707) (lf 108863462883376) (lf 1728707) (lf 1728707)) (lf 108203214755541699262988326) (lf 3522869)) (node (node (lf 1044931881915957412) (lf 9150449844055423057960) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 7305793436785970806798) (lf 7449747535) (lf 7449747535)) (lf 69826438291503) (lf 3178861)) (node (node (lf 134702859460757) (lf 13154803780) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255833) (lf 1153043558988234794) (lf 15101255833) (lf 15101255833)) (lf 16443416757) (lf 15436636262))))) (node (node (node (node (node (lf 548883) (lf 878294296917508126) (lf 548883) (lf 548883)) (node (lf 9002839869819446395028) (lf 1466448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950549) (lf 891809488611885104) (lf 16711950549) (lf 16711950549)) (lf 2040055)) (node (node (lf 954862087250813074) (lf 1035937878545055816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565801365684) (lf 103364025614356) (lf 105565801365684) (lf 105565801365684)) (lf 53332690051153) (lf 9408965512754617893054)) (node (node (lf 106113677910169) (lf 125356003328046) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459212463588810818) (lf 129754184122416) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 131407143526599) (lf 3522871)) (node (node (lf 3959775267) (lf 9150539916047970631720) (lf 3959775267) (lf 3959775267)) (node (lf 7449731087) (lf 8191345238716696985614) (lf 7449731087) (lf 7449731087)) (lf 16040943847) (lf 3309935))) (node (node (node (lf 1597603) (lf 1035920282600914984) (lf 1597603) (lf 1597603)) (node (lf 1368215) (lf 1112516662047604768) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 8781695121958818873412) (lf 6241869851) (lf 6241869851)) (lf 2056315)) (node (node (lf 1261025489527685140) (lf 1144031966183538774) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8523341855) (lf 122056126218266) (lf 8523341855) (lf 8523341855)) (lf 141302345490593) (lf 141304359002305)) (node (node (lf 6778429477) (lf 126456320278586) (lf 6778429477) (lf 6778429477)) (node (lf 113812943986823) (lf 127556503011396) (lf 113812943986823) (lf 113812943986823)) (lf 66527500738601) (lf 3162439)) (node (node (lf 11068532865974057386020) (lf 8486403099391829803072) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 8043744303020015894674) (lf 1044923081459843104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17248886961) (lf 3219847))) (node (node (node (lf 1171595) (lf 963877534721294388) (lf 1171595) (lf 1171595)) (node (lf 12416622745) (lf 135802840023108) (lf 12416622745) (lf 12416622745)) (lf 1567320846489067610) (lf 70926889492541)) (node (node (lf 837756402512576650) (lf 1135043454868357240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96718788228421268288176160) (lf 130852622024736) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 57731139018789) (lf 3547567)) (node (node (lf 6912548903) (lf 123159530176596) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147973) (lf 17180917840) (lf 128106595147973) (lf 128106595147973)) (lf 16712016041) (lf 3539285)) (node (node (lf 401455) (lf 9298194951023394340936) (lf 401455) (lf 401455)) (node (lf 14832803989) (lf 8117414159328276348964) (lf 14832803989) (lf 14832803989)) (lf 2023603) (lf 954870333587488792))) (node (node (node (lf 1812111379) (lf 963877535526600768) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450842) (lf 9529802766) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 105784551419033653416149022) (lf 139104664395965)) (node (node (lf 122606218076303) (lf 138549069316126) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197630113) (lf 13153894442) (lf 141300197630113) (lf 141300197630113)) (lf 134706081079461) (lf 3457321)) (node (node (lf 10920940896786378440740) (lf 136354743648356) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925315) (lf 720654008523685902) (lf 1925315) (lf 1925315)) (lf 7315742821) (lf 3440993)) (node (node (lf 1532083) (lf 16577232932) (lf 1532083) (lf 1532083)) (node (lf 14967038151) (lf 1044942872669356074) (lf 14967038151) (lf 14967038151)) (lf 7852564533) (lf 13422911560)))) (node (node (node (node (lf 1204357) (lf 1026927928028200990) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123072213014) (lf 16577708126) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 7305793462074738245692) (lf 16711852185) (lf 16711852185)) (lf 2039929)) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 122055723565076) (lf 138551150198964) (lf 138551150198964)) (lf 70925010329633) (lf 70927023841345)) (node (node (lf 123156108132504) (lf 139649654702126) (lf 123156108132504) (lf 123156108132504)) (node (lf 112713432342661) (lf 108864268189756) (lf 112713432342661) (lf 112713432342661)) (lf 9076870068535266394278) (lf 3522875)) (node (node (lf 4093992997) (lf 8486529186987256873000) (lf 4093992997) (lf 4093992997)) (node (lf 16040845519) (lf 7231916391796985692180) (lf 16040845519) (lf 16040845519)) (lf 17114718383) (lf 3424627))) (node (node (node (lf 13221798021) (lf 1144021519011135528) (lf 13221798021) (lf 13221798021)) (node (lf 4362543157) (lf 122057803939882) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 1071965570347958342) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 1261038684137005076) (lf 1117015865977405536) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 17114341567) (lf 140747824168986) (lf 17114341567) (lf 17114341567)) (lf 17248821409) (lf 17249067201)) (node (node (lf 99517145063557) (lf 109964048269376) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044231) (lf 13288210502) (lf 127008023044231) (lf 127008023044231)) (lf 13282128667113555558440) (lf 3162443)) (node (node (lf 97318524477583) (lf 9371954901322555981888) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 792723697592254500) (lf 51132995510293) (lf 51132995510293)) (lf 140753462198448) (lf 3539325))) (node (node (node (lf 783713206178758790) (lf 1116999922052169780) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711688377) (lf 108863664291910) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811344076) (lf 114852565098911132447113276)) (node (node (lf 8043618172539877081226) (lf 1144052856904466556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421857) (lf 103365099356196) (lf 106115691421857) (lf 106115691421857)) (lf 107598678076771388835266596) (lf 3375385)) (node (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 130856648556636) (lf 876635) (lf 876635)) (lf 7449976939) (lf 3490135)) (node (node (lf 4362477609) (lf 9372081019704308629600) (lf 4362477609) (lf 4362477609)) (node (lf 121510330671253) (lf 882802288551657514) (lf 121510330671253) (lf 121510330671253)) (lf 1859795) (lf 1116999920173121560))) (node (node (node (lf 10403111059) (lf 1035935129564659776) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 108861181181966) (lf 4362575931) (lf 4362575931)) (lf 140202833862871) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595480224) (lf 14898937898) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8707908163813707907236) (lf 3440943)) (node (node (lf 128104447402149) (lf 138553901154406) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226382986) (lf 999877188910399502) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980484331) (lf 3391845)) (node (node (lf 93091568025198314593337380) (lf 2023466) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 122052099571754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389) (lf 14362435670)))) (node (node (node (node (lf 1204359) (lf 878300894658461736) (lf 1204359) (lf 1204359)) (node (lf 1515671) (lf 16577822828) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 8781532987974186729532) (lf 16711753881) (lf 16711753881)) (lf 13872528070710259515448)) (node (node (lf 10268893331) (lf 1117009268907638868) (lf 10268893331) (lf 10268893331)) (node (lf 4362592303) (lf 140747421515796) (lf 4362592303) (lf 4362592303)) (lf 12987084341976450695200) (lf 70926889590881)) (node (node (lf 123158188531864) (lf 123157382692916) (lf 123158188531864) (lf 123158188531864)) (node (lf 8412634141899923931268) (lf 127555966140476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3506497)) (node (node (lf 7315365931) (lf 9371981909726180720680) (lf 7315365931) (lf 7315365931)) (node (lf 6510223433) (lf 8191345242015231868948) (lf 6510223433) (lf 6510223433)) (lf 16040960233) (lf 3375481))) (node (node (node (lf 4764917767) (lf 954870335063883822) (lf 4764917767) (lf 4764917767)) (node (lf 4362543145) (lf 140754065293354) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 1062977062656868432) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 101715631349909) (lf 1144037463741677664) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819226783) (lf 103364830920736) (lf 12819226783) (lf 12819226783)) (lf 15772475619) (lf 17249050817)) (node (node (lf 810740302977712260) (lf 116561655005256) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466154191170060422) (lf 129755660517446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608659625) (lf 3293515)) (node (node (lf 131404458745999) (lf 9298113886230101524552) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 990882084149346340) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586) (lf 3506559))) (node (node (node (lf 7600842271574514024582) (lf 954870335869190202) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064422427) (lf 129754385449040) (lf 33539064422427) (lf 33539064422427)) (lf 1135028616763703500) (lf 139105067049149)) (node (node (lf 52228882915343) (lf 102265185058846) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744801) (lf 120957285662756) (lf 141300197744801) (lf 141300197744801)) (lf 130307497681061) (lf 3490073)) (node (node (lf 11745419399) (lf 138552827412566) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 130856782774366) (lf 1794253) (lf 1794253)) (lf 7449960491) (lf 3277149)) (node (node (lf 106114751783081) (lf 9530433550) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1062946276330831914) (lf 1761367) (lf 1761367)) (lf 8389599349) (lf 13087522846))) (node (node (node (lf 1243039678253408274) (lf 1135014321366990912) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 8389107771) (lf 127552879132686) (lf 8389107771) (lf 8389107771)) (lf 140202699579551) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 125355600674856) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 17180917802) (lf 581699) (lf 581699)) (lf 1892455) (lf 3424565)) (node (node (lf 128105521225897) (lf 9150368779262130241576) (lf 128105521225897) (lf 128105521225897)) (node (lf 129757137707204) (lf 8117360104038119899150) (lf 129757137707204) (lf 129757137707204)) (lf 16980484301) (lf 3408231)) (node (node (lf 103916265447573) (lf 16577331248) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 1044957166320730154) (lf 14430150809) (lf 14430150809)) (lf 16980549813) (lf 15301959780)))) (node (node (node (node (lf 1335435) (lf 954870334661230632) (lf 1335435) (lf 1335435)) (node (lf 1466519) (lf 17181892736) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 1044942872669454404) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16712114361)) (node (node (lf 10671546503) (lf 1026938375871692886) (lf 10671546503) (lf 10671546503)) (node (lf 4228341791) (lf 107762474844186) (lf 4228341791) (lf 4228341791)) (lf 141302345490653) (lf 14167680482238421270592)) (node (node (lf 1351717) (lf 109963645616186) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 108864805060676) (lf 56630687899719) (lf 56630687899719)) (lf 66527500755017) (lf 3195205)) (node (node (lf 892977) (lf 9297996781644673400884) (lf 892977) (lf 892977)) (node (lf 14295916691) (lf 1071941381091835930) (lf 14295916691) (lf 14295916691)) (lf 17248936113) (lf 3473785))) (node (node (node (lf 13355835527) (lf 1116999921649516590) (lf 13355835527) (lf 13355835527)) (node (lf 8120639529) (lf 1112496872717058108) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 9445795937305731367006) (lf 1810525) (lf 1810525)) (lf 16846119099)) (node (node (lf 1270064574955216914) (lf 1144039662764933220) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 70922862567473) (lf 120957017227296) (lf 70922862567473) (lf 70922862567473)) (lf 57731139264581) (lf 17248821441)) (node (node (lf 1026919682161262724) (lf 126457259802696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 14898937936) (lf 57729259987013) (lf 57729259987013)) (lf 15638241481) (lf 3244369)) (node (node (lf 1071961176731410574) (lf 9371954905720602493000) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 7231916400593078714404) (lf 121510330785941) (lf 121510330785941)) (lf 2007251) (lf 878294296514854936))) (node (node (node (lf 5436088335) (lf 1135014320964337722) (lf 5436088335) (lf 5436088335)) (node (lf 138001394393243) (lf 81373390077966) (lf 138001394393243) (lf 138001394393243)) (lf 53332690001951) (lf 141304224653501)) (node (node (lf 88521357582479) (lf 123155906297886) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197728417) (lf 130852890460196) (lf 141300197728417) (lf 141300197728417)) (lf 130307766132901) (lf 3277083)) (node (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 140753058660456) (lf 1794255) (lf 1794255)) (lf 16040943843) (lf 3277151)) (node (node (lf 105564995961000) (lf 12013748250) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 1044938474622779434) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566565) (lf 13087653934))) (node (node (node (lf 99516071190661) (lf 963880284506996808) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107765) (lf 87970862596116) (lf 8389107765) (lf 8389107765)) (lf 9371954918371161129118) (lf 9445881521099734106334)) (node (node (lf 4362346521) (lf 139649252048936) (lf 4362346521) (lf 4362346521)) (node (lf 1859779) (lf 11811815472) (lf 1859779) (lf 1859779)) (lf 108203214782563847118569510) (lf 3359031)) (node (node (lf 1044936279962468516) (lf 9371810772940340330536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 882783597659455502) (lf 6375989319) (lf 6375989319)) (lf 13503584176538450182222) (lf 3244397)) (node (node (lf 134702322458773) (lf 16577495108) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868617) (lf 1062977062656868394) (lf 16711868617) (lf 16711868617)) (lf 991351) (lf 16644137080))))) (node (node (node (node (node (lf 1161964990027153414) (lf 900827138461597726) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 516153) (lf 2023504) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 990888681219424304) (lf 15101239449) (lf 15101239449)) (lf 2089207)) (node (node (lf 7822230218758660702340) (lf 1117002671837872200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1135012671898730676) (lf 107762072190996) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 70925010329693) (lf 2105473)) (node (node (lf 123708011454623) (lf 126455514972206) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221259681833026) (lf 130853695766576) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 131407143526567) (lf 3359035)) (node (node (lf 3288686629) (lf 9150593959243499175976) (lf 3288686629) (lf 3288686629)) (node (lf 14966972615) (lf 9445723835731228196878) (lf 14966972615) (lf 14966972615)) (lf 17114718439) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1035935127954047016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2023591) (lf 1112518861070893088) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 999907975236288582) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 10330428900450345598996) (lf 1026943873429831776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953575611) (lf 127553684439066) (lf 12953575611) (lf 12953575611)) (lf 17248821469) (lf 17249067257)) (node (node (lf 99517145063587) (lf 136351925076026) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 129755526299716) (lf 127008023060679) (lf 127008023060679)) (lf 57731139051561) (lf 3211591)) (node (node (lf 1433647) (lf 9150485886046581620800) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1062937480237760544) (lf 1744981) (lf 1744981)) (lf 140753462198504) (lf 3375485))) (node (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 1112511166905303108) (lf 16711622837) (lf 16711622837)) (lf 1567320846287716436) (lf 70926889361469)) (node (node (lf 981871590588432522) (lf 1135043458626453624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96718788228421268019740704) (lf 140748226822176) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 6912598055) (lf 125358553464916) (lf 6912598055) (lf 6912598055)) (node (lf 15638012103) (lf 122060555403356) (lf 15638012103) (lf 15638012103)) (lf 15638012073) (lf 3359063)) (node (node (lf 35737416622121) (lf 9371981927318366765128) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 8560136017098110894116) (lf 16443416773) (lf 16443416773)) (lf 2056419) (lf 1008913529116033048))) (node (node (node (lf 10134659219) (lf 1008911878976176192) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 96766553096206) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 105785658228184424664121374) (lf 139104127525053)) (node (node (lf 122606218043535) (lf 139648580960286) (lf 122606218043535) (lf 122606218043535)) (node (lf 7121298999747529801888) (lf 13288128554) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 130307497435301) (lf 3522857)) (node (node (lf 10920940896786848227366) (lf 138553766936676) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925339) (lf 6936696425724523053070) (lf 1925339) (lf 1925339)) (lf 8389501029) (lf 3490145)) (node (node (lf 1466531) (lf 417834) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 1062957271447273514) (lf 14967038103) (lf 14967038103)) (lf 7852433461) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 1116999920575774750) (lf 1335429) (lf 1335429)) (node (lf 1515699) (lf 15570722920) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 8117450201319434911804) (lf 16711950537) (lf 16711950537)) (lf 70926621024313)) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 138551351550132) (lf 127553281785876) (lf 138551351550132) (lf 138551351550132)) (lf 70925010313297) (lf 70927023808609)) (node (node (lf 1008911880453079192) (lf 102266661453876) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 12617121852) (lf 125908377215173) (lf 125908377215173)) (lf 9076843046387410583718) (lf 3350935)) (node (node (lf 352293) (lf 9150611973642008690728) (lf 352293) (lf 352293)) (node (lf 14966972559) (lf 7231970434992514236436) (lf 14966972559) (lf 14966972559)) (lf 131407411994799) (lf 3473779))) (node (node (node (lf 107763146588293) (lf 878300895061114926) (lf 107763146588293) (lf 107763146588293)) (node (lf 3825639465) (lf 135804584968234) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 8781650087062056714310) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 88520954929301) (lf 1135030260728823904) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325103) (lf 90170691190816) (lf 12819325103) (lf 12819325103)) (lf 1153045214564941984) (lf 17249050873)) (node (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 120959567364166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13282196222757367775272) (lf 3195211)) (node (node (lf 105015240155279) (lf 9298276011418640646208) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879316) (lf 846766893926006820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140753462165680) (lf 3359103))) (node (node (node (lf 927828394254614662) (lf 1135014320561684532) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416524441) (lf 1112516664597741638) (lf 12416524441) (lf 12416524441)) (lf 1008927827197329612) (lf 141304224768221)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 107763145932836) (lf 141300197744829) (lf 141300197744829)) (lf 130307766132963) (lf 3408153)) (node (node (lf 15503532199) (lf 139652204838996) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 140752253354076) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7315742763) (lf 3539287)) (node (node (lf 401449) (lf 9150621013826612281444) (lf 401449) (lf 401449)) (node (lf 134705007206549) (lf 891809487940616234) (lf 134705007206549) (lf 134705007206549)) (lf 1859763) (lf 1135014318682636312))) (node (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 9530114062) (lf 68723839311931) (lf 68723839311931)) (lf 123710025162911) (lf 9445872513899808129212)) (node (node (lf 8191210140627843072142) (lf 116559507521576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933327044768) (lf 15570108458) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9003056068993060733092) (lf 3457327)) (node (node (lf 101716705222821) (lf 138555109113976) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738501) (lf 1044913185855193102) (lf 14832738501) (lf 14832738501)) (lf 139104127639781) (lf 3424613)) (node (node (lf 93091568025198314593337364) (lf 11811577904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 130849266335786) (lf 15101255893) (lf 15101255893)) (lf 16712114357) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 878307491728326696) (lf 1335431) (lf 1335431)) (node (lf 2023609) (lf 15973376110) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 9445615774628938547260) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 13872496543863466164280)) (node (node (lf 10671562903) (lf 1135023667417153620) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 10335109146) (lf 4362592287) (lf 4362592287)) (lf 12987084341976450596896) (lf 70926889590849)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 129754989428796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500755045) (lf 3522881)) (node (node (lf 892971) (lf 9298275998224501112872) (lf 892971) (lf 892971)) (node (lf 1513262256791076936) (lf 8707908119275567382548) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17248936173) (lf 3408249))) (node (node (node (lf 4765048839) (lf 1008913530592428078) (lf 4765048839) (lf 4765048839)) (node (lf 4362543129) (lf 1112496871911751728) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 1153051255569743952) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 10805780629) (lf 1035953271707844708) (lf 10805780629) (lf 10805780629)) (node (lf 17114325167) (lf 107762877497376) (lf 17114325167) (lf 17114325167)) (lf 15504007331) (lf 141304224555201)) (node (node (lf 1026919682362613922) (lf 117661166649416) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489704943750) (lf 130855172161606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016103) (lf 3342667)) (node (node (lf 855780697969049742) (lf 8486511190180933402696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916741) (lf 1044925280483098660) (lf 14295916741) (lf 14295916741)) (lf 2023669) (lf 3539327))) (node (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 94905178124558541550665770) (lf 1112518865902731368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1135030266232471756) (lf 141304224719069)) (node (node (lf 88521357615247) (lf 109961766567966) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557171377) (lf 122056797306916) (lf 106115557171377) (lf 106115557171377)) (lf 125909316706469) (lf 3522841)) (node (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 140752387571806) (lf 1925325) (lf 1925325)) (lf 16040960235) (lf 3293533)) (node (node (lf 11879702697) (lf 16577052686) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 882808885621522474) (lf 52232641470535) (lf 52232641470535)) (lf 8121131109) (lf 11275427880))) (node (node (node (lf 1243039680132456466) (lf 1144019867797536832) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4362575925) (lf 129751902421006) (lf 4362575925) (lf 4362575925)) (lf 9371954918371161194702) (lf 70927023595583)) (node (node (lf 53328528793625) (lf 126455112319016) (lf 53328528793625) (lf 53328528793625)) (node (lf 1614019) (lf 103365904662576) (lf 1614019) (lf 1614019)) (lf 61029942616135) (lf 3473717)) (node (node (lf 828759099802173604) (lf 9150422822457658785832) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465223) (lf 7231970431693979353102) (lf 5436465223) (lf 5436465223)) (lf 1135037413930598604) (lf 3539303)) (node (node (lf 101716973625493) (lf 12617932860) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255881) (lf 1062971565098647594) (lf 15101255881) (lf 15101255881)) (lf 16443547861) (lf 15302418532)))) (node (node (node (node (lf 1597579) (lf 963877533915988008) (lf 1597579) (lf 1597579)) (node (lf 1564839) (lf 1112485874513608718) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 1071964470836330564) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249018089)) (node (node (lf 14429708439) (lf 1035945575126450262) (lf 14429708439) (lf 14429708439)) (node (lf 8523341883) (lf 108861986488346) (lf 8523341883) (lf 8523341883)) (lf 123710025212065) (lf 141304359002361)) (node (node (lf 3557105701) (lf 116560715481146) (lf 3557105701) (lf 3557105701)) (node (lf 98531217821735768226848834) (lf 13153992772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 66527500754985) (lf 3227973)) (node (node (lf 499749) (lf 9298023803242437673012) (lf 499749) (lf 499749)) (node (lf 14698602707) (lf 738678302637850656) (lf 14698602707) (lf 14698602707)) (lf 17248919785) (lf 3506553))) (node (node (node (lf 13355901063) (lf 1135014320159031342) (lf 13355901063) (lf 13355901063)) (node (lf 8120639513) (lf 1112516663926652988) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 9445795942803289505896) (lf 68725987057749) (lf 68725987057749)) (lf 9372081034554964132026)) (node (node (lf 1270064576834289691) (lf 1117019164512288870) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 70922862469153) (lf 122056528871456) (lf 70922862469153) (lf 70922862469153)) (lf 59930162520133) (lf 3318163)) (node (node (lf 1026919682362613892) (lf 136352864600136) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874311) (lf 15570108496) (lf 57729796874311) (lf 57729796874311)) (lf 15638241449) (lf 3293521)) (node (node (lf 1450033) (lf 8486529204579442917448) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8117360116132747804708) (lf 117112149942421) (lf 117112149942421)) (lf 2007219) (lf 878300893584719896))) (node (node (node (lf 401441) (lf 1144021520219095098) (lf 401441) (lf 401441)) (node (lf 855787295844221082) (lf 84671925010446) (lf 855787295844221082) (lf 855787295844221082)) (lf 69825498701855) (lf 141304224522429)) (node (node (lf 122606352326807) (lf 125354929586206) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115288670369) (lf 140748495257636) (lf 106115288670369) (lf 106115288670369)) (lf 134705812644037) (lf 3326235)) (node (node (lf 10920724719606218145828) (lf 138553498501216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925327) (lf 130857722298476) (lf 1925327) (lf 1925327)) (lf 16846282987) (lf 3318163)) (node (node (lf 434227) (lf 12013797408) (lf 434227) (lf 434227)) (node (lf 12618104422856248573974) (lf 1062952873400696874) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389566549) (lf 13087703092))) (node (node (node (lf 117110136316053) (lf 1008916280780783688) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557187765) (lf 90169885884436) (lf 106115557187765) (lf 106115557187765)) (lf 9371954918370892693662) (lf 9445881521099734106302)) (node (node (lf 6509830169) (lf 102266258800686) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 120958090969136) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 3408183)) (node (node (lf 1044936280432255142) (lf 8412616109902717845544) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731143) (lf 8560172033800502018062) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246) (lf 3211631)) (node (node (lf 6936804533563976614036) (lf 13288128563) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430052505) (lf 7231970450385677025328) (lf 14430052505) (lf 14430052505)) (lf 1040503) (lf 16644595832))))) (node (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 1106053) (lf 1106053)) (node (lf 466983) (lf 14765416540) (lf 466983) (lf 466983)) (node (lf 16711852233) (lf 999895880608383024) (lf 16711852233) (lf 16711852233)) (lf 2023655)) (node (node (lf 954862087049461892) (lf 1135017070347386952) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898730676) (lf 108861583835156) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 53332690051105) (lf 70927023841401)) (node (node (lf 123708011454617) (lf 136351119769646) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459221260487139394) (lf 140749300564016) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 131407143297191) (lf 3440955)) (node (node (lf 401451) (lf 9298167911833444024360) (lf 401451) (lf 401451)) (node (lf 16040714439) (lf 81369229508628) (lf 16040714439) (lf 16040714439)) (lf 16040911055) (lf 3359091))) (node (node (node (lf 11074183301) (lf 1116999921246863400) (lf 11074183301) (lf 11074183301)) (node (lf 2023575) (lf 12013142058) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 1044943972181082182) (lf 14967087323) (lf 14967087323)) (lf 8389615675)) (node (node (lf 1261038683667218452) (lf 1035951072684589152) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575599) (lf 129752707727386) (lf 12953575599) (lf 12953575599)) (lf 15101304993) (lf 141304358969537)) (node (node (lf 125905424130211) (lf 138550948364346) (lf 125905424130211) (lf 125905424130211)) (node (lf 118210990497927) (lf 130855037943876) (lf 118210990497927) (lf 118210990497927)) (lf 66527500509225) (lf 3227975)) (node (node (lf 61026049810447) (lf 9150593972437638709312) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995625029) (lf 792721500716531744) (lf 51132995625029) (lf 51132995625029)) (lf 1153052362330144944) (lf 3391869))) (node (node (node (lf 1171471) (lf 1026927929504596020) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 1112516664463523908) (lf 12953526441) (lf 12953526441)) (lf 1567320846489067604) (lf 68726792364093)) (node (node (lf 981886983952621706) (lf 1144050654123114616) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96718788228420168508112928) (lf 11006197796) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 107598678076773038304280612) (lf 3277077)) (node (node (lf 11342766243) (lf 126458065109076) (lf 11342766243) (lf 11342766243)) (node (lf 15638012101) (lf 127558113624156) (lf 15638012101) (lf 15638012101)) (lf 9150634525732254580904) (lf 3408215)) (node (node (lf 3288719401) (lf 9298276029010826690656) (lf 3288719401) (lf 3288719401)) (node (lf 14295802005) (lf 8707709969688055742500) (lf 14295802005) (lf 14295802005)) (lf 2056403) (lf 1026927927625547800))) (node (node (node (lf 10403094675) (lf 1008913531800387648) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 103363622961166) (lf 1548349) (lf 1548349)) (lf 105785658228184424395685918) (lf 9445872513900345131228)) (node (node (lf 122608365592719) (lf 95668786282536) (lf 122608365592719) (lf 122608365592719)) (node (lf 9445602264933595545776) (lf 655402) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 134705543946405) (lf 3440941)) (node (node (lf 10920940896786848227364) (lf 139653278580836) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794187) (lf 8117288046444081840142) (lf 1794187) (lf 1794187)) (lf 1639378441399517284) (lf 3514795)) (node (node (lf 1466515) (lf 1466410) (lf 1466515) (lf 1466515)) (node (lf 14430036119) (lf 1071964470836232234) (lf 14430036119) (lf 14430036119)) (lf 16980582645) (lf 14228217940)))) (node (node (node (node (lf 1597573) (lf 1135014319085289502) (lf 1597573) (lf 1597573)) (node (lf 1564857) (lf 16577790056) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 8560172059089269456956) (lf 15101141145) (lf 15101141145)) (lf 13872528070710259515496)) (node (node (lf 5838675991) (lf 1026937276360065108) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 129752305074196) (lf 1564735) (lf 1564735)) (lf 53332555735073) (lf 70927023808577)) (node (node (lf 123158188531870) (lf 105565196386356) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670172896167502018) (lf 120958896275516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 7315218469) (lf 9150620980841263448104) (lf 7315218469) (lf 7315218469)) (node (lf 16040714383) (lf 8560136008302017871892) (lf 16040714383) (lf 16040714383)) (lf 140203773452463) (lf 3539315))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 3825639449) (lf 135805256138794) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 8707908146763358076998) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 10268893333) (lf 1135030264486920288) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 10737762336) (lf 12819325087) (lf 12819325087)) (lf 6913040483) (lf 141304224751809)) (node (node (lf 125905424130181) (lf 138551351017536) (lf 125905424130181) (lf 125905424130181)) (node (lf 7896134315035445444742) (lf 122059079008326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638257893) (lf 3244363)) (node (node (lf 131403519221903) (lf 9372062987713613070400) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 882795691481841700) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140753327947952) (lf 3383707))) (node (node (node (lf 927837190347636870) (lf 1144021519816441908) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16711622825) (lf 1112518863621029958) (lf 16711622825) (lf 16711622825)) (lf 1135030266232520916) (lf 139105067180253)) (node (node (lf 52229017165851) (lf 8265042148516679974936) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 108862657576996) (lf 106115691323553) (lf 106115691323553)) (lf 128108474425541) (lf 3424537)) (node (node (lf 11745419427) (lf 123159664394326) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 127558247841886) (lf 1695949) (lf 1695949)) (lf 7449960547) (lf 3178845)) (node (node (lf 532529) (lf 9529876494) (lf 532529) (lf 532529)) (node (lf 134704470204565) (lf 990888681219162154) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056518695862450) (lf 1144021517937393688))) (node (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 120955809267726) (lf 4094124085) (lf 4094124085)) (lf 140202833862815) (lf 9445872510601273245884)) (node (node (lf 8191210140077751713934) (lf 117659019165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602263833815416992) (lf 15838576682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 128104984289445) (lf 139654620758136) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480325) (lf 7231916388498450808846) (lf 15906480325) (lf 15906480325)) (lf 16980484325) (lf 3457381)) (node (node (lf 93091568007182266614972436) (lf 12013928496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 999920069864292394) (lf 14430150857) (lf 14430150857)) (lf 16980549861) (lf 15033524320)))) (node (node (node (node (lf 1597575) (lf 900812293779554344) (lf 1597575) (lf 1597575)) (node (lf 1564851) (lf 16577839214) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 8707908141265799938108) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 13872528070710259417144)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 96767358402586) (lf 8523358271) (lf 8523358271)) (lf 12987084341976316379168) (lf 70926889394241)) (node (node (lf 15235063971) (lf 138550545711156) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 130854501072956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731273498697) (lf 3547567)) (node (node (lf 401445) (lf 9372080988917983051816) (lf 401445) (lf 401445)) (node (lf 5839167571) (lf 8191075029336124031002) (lf 5839167571) (lf 5839167571)) (lf 16040960177) (lf 3424633))) (node (node (node (lf 10134610055) (lf 1026927929101942830) (lf 10134610055) (lf 10134610055)) (node (lf 8120705081) (lf 135801497845808) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 1153052355081388112) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 12416458905) (lf 1117018065000661092) (lf 12416458905) (lf 12416458905)) (node (lf 17114325151) (lf 108862389141536) (lf 17114325151) (lf 17114325151)) (lf 8634112179769926238370) (lf 17249018049)) (node (node (lf 1026913085091496068) (lf 123158724870216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 140750776959046) (lf 1646665) (lf 1646665)) (lf 15638257833) (lf 3178833)) (node (node (lf 1071961176731410598) (lf 9150593976835685220424) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916693) (lf 1062939679261016100) (lf 14295916693) (lf 14295916693)) (lf 2056437) (lf 3309953))) (node (node (node (lf 401423) (lf 1026927929907249210) (lf 401423) (lf 401423)) (node (lf 105016045559963) (lf 1071986465699643500) (lf 105016045559963) (lf 105016045559963)) (lf 1826911) (lf 141304224719037)) (node (node (lf 105014166282395) (lf 116558836432926) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557171361) (lf 127554355527716) (lf 106115557171361) (lf 106115557171361)) (lf 134706081112293) (lf 3162395)) (node (node (lf 15503515783) (lf 125359358771296) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 129757942218856) (lf 1679499) (lf 1679499)) (lf 15906726115) (lf 3162463)) (node (node (lf 12953460911) (lf 12013699092) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672326) (lf 891816085010481194) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8121131093) (lf 13087604776))) (node (node (node (lf 1243039680132481045) (lf 1144021520621748288) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 68723839311925) (lf 130851414065166) (lf 68723839311925) (lf 68723839311925)) (lf 8265145767599913156766) (lf 115457138711704186634747966)) (node (node (lf 4362346527) (lf 136350717116456) (lf 4362346527) (lf 4362346527)) (node (lf 1630403) (lf 107763951239216) (lf 1630403) (lf 1630403)) (lf 108203214782563847118798886) (lf 3506485)) (node (node (lf 8560118009301034123428) (lf 8265006128515753967656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376005711) (lf 8560136005003482988558) (lf 6376005711) (lf 6376005711)) (lf 1957999) (lf 3309929)) (node (node (lf 103915996881045) (lf 16577429564) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 1071978764487606314) (lf 16711950551) (lf 16711950551)) (lf 16443547829) (lf 15436177510)))) (node (node (node (node (lf 1335443) (lf 1008913530189774888) (lf 1335443) (lf 1335443)) (node (lf 1564823) (lf 135799216144398) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 8707854102468317904964) (lf 1794139) (lf 1794139)) (lf 16712016057)) (node (node (lf 7895918115861830975622) (lf 1117010368419266646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 10335420442) (lf 4228243487) (lf 4228243487)) (lf 17248821471) (lf 17249067261)) (node (node (lf 6778331173) (lf 123157785346106) (lf 6778331173) (lf 6778331173)) (node (lf 98530627489893313900199942) (lf 120959433146436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273269289) (lf 3260741)) (node (node (lf 892965) (lf 9298023806540972556346) (lf 892965) (lf 892965)) (node (lf 14430134419) (lf 87966299275296) (lf 14430134419) (lf 14430134419)) (lf 15906709681) (lf 3539321))) (node (node (node (lf 13356032135) (lf 878307492533633076) (lf 13356032135) (lf 13356032135)) (node (lf 12953526453) (lf 1112497972765573188) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 9445804950002544263272) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 1270064576834265106) (lf 1135033563021803622) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 96716463925156082222497824) (lf 127554087092256) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 55531981545509) (lf 3326211)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 15838576720) (lf 57729796874309) (lf 57729796874309)) (lf 136904835899561) (lf 3375445)) (node (node (lf 3288719401) (lf 9150611991234194735176) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 8707655926492527198244) (lf 14832804037) (lf 14832804037)) (lf 2056439) (lf 878307490654584856))) (node (node (node (lf 663585) (lf 900827140743299136) (lf 663585) (lf 663585)) (node (lf 1126004373065261234) (lf 87970459942926) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 69825364418591) (lf 139104664527069)) (node (node (lf 105014166282383) (lf 126454441230366) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197695665) (lf 11811553322) (lf 141300197695665) (lf 141300197695665)) (lf 128108474179749) (lf 3375401)) (node (node (lf 89464347826477860678582308) (lf 139653010145376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695883) (lf 140753327095916) (lf 1695883) (lf 1695883)) (lf 1126030764565946594) (lf 3342687)) (node (node (lf 483379) (lf 16577200160) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 891820483057057834) (lf 14967038163) (lf 14967038163)) (lf 8389566517) (lf 13087752250))) (node (node (node (lf 810731505810817156) (lf 1026930679290298440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139101174472891) (lf 9932455956) (lf 139101174472891) (lf 139101174472891)) (lf 9371950412022486253726) (lf 9445881521099733975230)) (node (node (lf 53330676293657) (lf 109962840309806) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 122057602613296) (lf 55531042054213) (lf 55531042054213)) (lf 128108608643271) (lf 3424567)) (node (node (lf 1044936280432255140) (lf 8486403086197690269736) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7449862223) (lf 8781532962685419290638) (lf 7449862223) (lf 7449862223)) (lf 13503584176538449985582) (lf 3260783)) (node (node (lf 9002857885867424759972) (lf 13289021510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868569) (lf 7305793455477668479024) (lf 16711868569) (lf 16711868569)) (lf 974951) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p21312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340a66ac6ad19a915fe2bf84650f031dfc3adc7810eb5349e015836d0792139c18b4d0d894e3432692c38706d530c62158c309a1b0db46864d23869e0d6c2264d21808603544bc810f002601ac16782dd00961e0e0d5822889bb1d743c144cf899e13742e74d1f86da0bd41df831698b319cc2bf46fd804e04da0d8c059161905c617a836d077e00ac188413d841616cc62c86fc826b05c4114400d827a003409a404f808600e40d8804e9a3308fc124807e986310a42e74c25984a0dec1be8c308e07082c38b87028db31e8c36c4995808610cc071899498970be41b54c1585ea00ac1894c0d981a190460a4c2183c6312a4cbc86710ee1a3443747538ea61e0438f49959a32031231ac6350cfd261e4ca89870d1a265a5cacb9507563082130c1e3055e098212fc1e304bd347605a810a8f131e242d94d1b802a04da68cc013009933f62208c2d8ea21ce23b1c7970ec51b5e36b87a10e31156e2ae855b0b9d014602180509857109c67e4c258e8230ac1bf8c248e830de41bb8c2c8d9b1b343a04b8180ae2e0268bc63104bd345617d85ce9a2712142214d1187960202687c2b5036d34361df844c8ea31e8c3a84d0b884e11ea684c6090c0a11fa2e6c2190b9a142a295c52b0609341e2b9828c8db71e0436d42d385a60b841144d0583ce07940124d0380520db41e583109a03036c06f8228993f050c620447d80560c5223cc47d06b611e2461c6050562327a33fc6050cfd22a6127817c84bb078c12e487186ce0d5c1e1845290db21b443888c3115133fe253845099fb127422847358e6a0d3267dc71b0e710976157825c998f0aac17347ad998e1eb267cc2ab0d560bb2049c36706be024c155847499ef1ebc3d6486d90e221b267ac603049e1882069c42501a602ea679c21f05d91c6e3d1871a8f571d5c3d087368e2b1c5438b87aa8de71e6437941ed80e207b2382c7af0e0933c602c8a6898372df402c8c1a8a6f14dc0a64cef848205f20a6c14d0a191c3e38782be99db006400480b5010133961538ce499d70ba410f80b899d302441cb83da9923180c1278c9099cf1814235867f043e0faa672c14903a606d229fc6030a7e188266cccd905d9338e3018c9099c30ecc2e74cdf8bde15bc33348ad8bf608c44564cdd8a861e1a66ac603049e179c66a4cb98bde32e2463c24705560764173486590ca231a66dc2e719b308740ba4cd78c06093c66ac5430c41334e03e844c98ab082c62a86de90eb2834114486590ca21d237cc357003a00241f983fd06211b0e36186f883db07740f6467b8c0a18ac33d4cd188fe12b2667c795199b1ea43a04ccb8032002403f4cc983c20a0411f85f304011bee10586150df6331e3d78792997f08ec2fd8cbe8dc71e1437148b18b2e31e243ac8750d3222c23cbc7990f2d33160c08ae09987012452f4cc18d821e72432c68d0d1e2192654c04503c632a265fc1650c2a32f637187850f3532ee0f0823f040132e62b78668915b18540f586f10f2921c643888ad0d2a2192438c6930d3221c2641c05f190532de1388a82996b102403f4cb3957e01545394cb1823a2b5a5d0c5ef0ade13a42e28666972f2e5c1298ba0995f17cc3354cad8d861c52655c05915111b3e3cc86ce99530a9412e4ca78cda15bc09b4ca58c0617a465082110c411e1e30185ed048a1882366c7a90d991b1636287870b65328e37886cc994312c428646f18f521bc264fc6370cfd327636286fb04151dc63d78770993704842928ad6993301c453e4a85951a2a1419d8a86992f082c62a86ca992b05542c4850e99270afc36787990e2132462f38620991f2c74646cb2b06762cf2645c05f158532262e48228990f08e40b280a90dc61e14368409386ce0d7c0228043003a006c008800908ee024c08180e8990b17dc1014c8380b2297a640cab900aa29b2369cafb15f20ce457b46c18d821b4a63fcad106722b325e9c1e30c0a18dc2e741ff83c207fa101c1e104052eae5d5818d033e2f4a63ec1a1179131ee14c8181177f189c12ac1df04a92eae5df81951755230e34b88c298f331e4030804300b2299263cc04314da31de02b8afa98eb05943b887af0dbd1d163d7874498e718ac33e4c7195ce065459f4c6f9656016453541bb8376067c0c68aee83772b1c0ca8ad8837306e410e81ba98db129c635c0b5022525ee4bd807298d304540ac497b8e3e1b1e3c086c692f310b4062466f83c6097c2df822883fb07840fe466d8cde16dc33644f183c60972275c60702a212d428542ef89d616e427842eb85de083c175497792f625dc346897898cf09340be42df85be0b44114477787c60cba295c7210a561af635e87768ef71dec38ec7910e393196123817d18c7087417343dd8c020f72375c20b0dd61e6437f433185ee0cc2463c8c711521a4443646ed8f0a1bb20bfc14d0a1d05e60bc821102fd024e04a809308ee0d9c0124c618086013a411c51b0a4e208a440c1550962142a40bc8170a3a220262fc23f05d131763c0875298b715541b54c598f521e22391c7a10e45315e10586ef18ab1ebc37d4c4f856e18ac6274c538f421b5a3b2c7670ec931461cb83d8989f181423786a10cfd3136303814d0451312e158863704c131261c780528b1f18142c78c4782aa1442622c14d0a15310e11581dd024609d40f54c41895e13da307c5fb0c1d) (ReplayFast.packedGroup 6 0x1c00a813a9b9306cc06f80509b8f0bd41b6836a8d4318ac35086669b8b176430a4d45807635124dfc6250ced1a7e2ee823504ee07b229fc69f056a162c29f49bd8d160a5c16049818b0a1a024bfc071014925f64de898112fe14544be49bd937e148c28e89bc937f270428c89be9b870ddc1ca87ab08c13706315867e9a2710846894dbf884e0e2c1b54dbd9862193c2254d1f8056347a393c2f30e4d36e6241839493ef27dc57a8db915c136ee24683949b730bf41a481950b3e2c526dbc63f08951b8637186f4898f057c37084c69b6b0abc3b34db381c20442370c75d0dc136b61b2844c93ef36b44fb40b1816e02c41144db1869a317421f4daf81aa042a6acc4331ab136b61a38b089b570e34070804c9b5303640874da785c6044a6d2c5590aae0f241dcc3b90b9d368e37f87368e4f0c842a5872693ef0d244fb802b1b432b840c68aca9b3f13940064d1f89ca347a4fbcb0b1b222b840c68b0d06ea0d2419b89f715ea2c544fa8acb09ca347c18b8b0f074a0f142ba85a10c7e2c642468395088f30b42234d9b9b361eda6cec38d08ed366e01c8d929b33128423b4d9781c21ea26cac0d512f134b60708d2c9b271ea40d78d0105ba05b40ed4d0d885a34326c8c19515c1363e21980ec8c7318e41b54c2580ca08a2380cc250e0102fe69780be9aa70df46a94d8d8f061cb6072804c8e4f1c9c3964d8b85ee0d143bb4d7980c635e2158c637056219f26c4c4d109c2173a6c3c3bf06820c426c2c37f0dfd1e0e026878318c1360e1d185ce9b03090c1004d7f8776356a3c1c2b30f0534a62438d289afb019c0644639819218e412f4d7b825200926bcc0cf084a02ea6bbc38f009935d601b803904511d1e0158353086e10d4273831686430df419043d9872e0f641d68ccd0e8d35ce158863704bd35c61b783c7062135be00a81389adb327436f81649ac70bdc6b14d6b807e08a26b4c06300e5359e1ef83a2879b0dc432f83cd08a535960a481b69ac7155469242618c6209826b0c3c30105357e25484508f6f0e3c3db4d5d86fa13d418e4d5b8ab2155c2e74d5981b20312069c06301a5355e099813709c608026aacc310b9e15641b54d538aa61caa6a8c52111ed353e17a836f06d51bf61b786fc982b007c09b46fd89ca305218fc6fd040102261e9831e8107022400580829a9b00ec1c4879918c206ac68082dd1a9702dc0894d4786e2138c2698d468adb193c2e7430d86de1344270830d1862114c2b6836a9a9310d42e74c4b8cbe193c6188c4b0b9d135e06a8822899b0dc426b84cd1a8f30c4228844d0c9e33826a2c38918c1350e19d8d4189860c1269fc3ab060534f612085f9040134ee01584e5062d1a0e15886370d0534e6258850a8e5f131c3b7872e9a6f34040268051006e06b41144d35809a00dc1144d33878e0c5a698c59f09d934be36d834c9a5b0e3423d43c58ab2155c1dac3b5078a173a695c423017d34a621084408a5b14b408f85289a4f018c05d409b812e026c0124d1781ae032467fc76719fd33a638c84230dfd32963a7844099430d141984c9f86b618ec02881ad04bd31ce08a80248f6b108c05e470b8e161ed2628c029062d139e26a84e70b9d31061d58306984b13742be400398a6108c05d80030dfd265621188ad80c602fa190c4f506411ca6190857d09ba1ca2411c0670189205e1b6802907960c5a3dbc1af18c11ebe1c3832e8f5306bc3d3c38f00a11e8e1c4803b00a51e8603380808f330e2401d804c8a570bc429547918bb222b23c7c60119d11e362ff8c9e8eef0e143bb478b9046205a3c2c5ff188113e62ff84f889f717fc27d44f78bfe13da181c2f106050c1e178830686030bc4180430585e20c121ebc60107ad0f6630083d88edb180462846138bf6184a30bc5fb0c2d18462fd86108c2b17ec30a43db8c020f6a33cc5fd0cf119de2fe8676863b0bcc18e432185e60c820f5c1dd03d507be0ee81ee863f0bcc18f476783c6345a38bc71718491d061c689948e2f0dd43a0470b8e2e1c2a372c7170dc91b5638b86d48e631e6439846bf8f321afa386c7990ed9001638680048dbb1c3436e46c98e1a1b22395c7a30e551d2e3b3874a8edf1e143b747898f521e223b5c7a90f4d1d763d4876a8dd31ebc37447578eba1eda393c7910e4d1bfe3d086fe8e671e843ab45b38f1e16ca398c78b0b651cbe3c685b2869b1cc41a6472d8e5e0d32395c72d06991c06399834c8dff1cac1a6420b8e02082a35fc6ff0415001635f8004829b181c0a645378c0e14da29fc60518e5093e127853e88fb0bd423e4c958c0e3252298c531194931263038ca0918f1aac4634979808a25e2440c607110105fe303817e818f011406340c3808a030a064c0450191032e02280ca866b0bdc19a432d85ee0cb2025c0430095311e0218c4880a7010c029426583c60992131c1e304c51a0e30286828cfb181433e40c5808a03121d1c2f907451886301862086230bd418846818c0a1a02036c1e700d908060f082008a1b181c2864c438c0e311a288c6070a21142630385088bc7178c6214c458c0e3112285c6070a15143e303850e86670bdc199432f85ee0cba25bc2fb096d0c3e17a830e862f0bd418b431585ea0c52189c2f5062504660f28118809b010c02643eb8c120faa2e6c2f51a4d013e1c7804e8b87170c2e64d0385ea)) (q (ReplayFast.packedGroup 6 0x120c55e478d80760f8c19a430189720c023c4c087003e04ea3b9c7890ee61e3274cc0e30f3137962118de482d705ac1ca40bf884a02fa157c0950451025e04b82ae855b0ab40db4e69803e04ca70bc1f7010532961c48e16988f0e340718e990195039e0d980e7188d121e7348421090e0eac652416b9bca1cda09ac16b02693b1e0338de69d8b10b40634e738f3239cc6a242af855e03040754ec3991a0cfc19c8b308cc737b42268663186137b62288ded089d3b0619f8abe9afb2b9c19f8aec9af710b46be4c15826235ea396c00b182900de01b872c9d7f108c221447f8c0a1824070847e9d7b2bc40c88b169d770b641464d379a6e088c75cc0390f053ade01d879901b61e0a70bc6070c1200ec19a4cff86e2385c2ba497981aa10b44bc80c7002633fc06fc1ad01be012a551c42308422a8a36bcd3f0dae349a75ac37906ea2cd2759c483091a2d52072c2d905c62c62057c37506ee2cba04fcac5091a2aea032c03701ca0f9403280af013d3ac630383349aab0dc46aa4eaf86f20e52756caed03222c4a755ca89153e35e459d4ea986ee3a9e21286fe9d4b00346e581d518c13a8e5738b3b1682361621085531b093a860b68e8e9d3f079c0f180c89d3b0e34071804c9d3703544bc8e99802601326a4c4371a913a5e1a98e9586ca15d2749c38d01c20142748c00f004604ca747c1f100190d761a7835d0ae93a362fb81fe9d133a2419a4d359a0234d2745c3b308a53a26304809d045130ae1b88665185531661bf8c589d0f0cfc73b4e85812a1e0a741c1f700191c563458714937b19ec4de426d8d2a09b2707c37f1c1d3a061bc8dba9cbb176c72e4e098baa382272ac19b18f92eb60d08bac8f2307743c84677855219da118c2311ca9391614e8e449c37146470d4df7895237da6e2c2311b8937261c78dc89acf10bc6b3478d8a321e32729c2811ca537be1218dee849f17a4127431f863e003273fc33b064139f6216845088c7108423147ab8f5611926f0c4851bc131162fb84e88a6712c42998c449c4b009c7124e7b8856362273cc42d08a539de1bc8d4319f60e5273ac25701ae030a739c2b3036d14ae27a852a8f2f1e5c383405b80b62c32738c37f0e0139be1b8844c9cdb01e40124d8b8076362a735c36b1a2b0be468a477780761dda734c2f308420dec37f4e6788de19fa699c0291a6534ee1b78d3a9b0f0db46c34e6588423612385c33d064119de08182e884a70a7431482550e1619da05fc2530aa602fa731c067018531ce17b803f18e526f634088c305560a2238ac6250e2a26f272dc5db1cb5082622d82089cc317e403e8d809cbf175429186118476184272ec27b024607aa72dc5650c4e09cc3244e5987860802720c29d1c81395e04780a88f4b1d143d242c1811e0292136c2370ba609b431382c10e2b1c543244e558bb207aa729c23f0be607fa5d2c19f031a2e92728c05915cd393e15a86809c9b189433c4e4b855a0992724c76b0f291fde28e87f69c8f19742284d11801200646884e458c5219e2721c2410bee04b41014e418c52117433c4e3f80c601d271ec2450401331e12285ed03fd324e64980a28f03092c3538cc68b0316043c084609c7707dc6f34e398cc6173a71bc03b004938d61b185909bc70bdc6f14e33871200ec3cc832f019a0f4c23141fd848607f2710c03b0e7a388426e834b0af538c601883209c5f19146dd8c2d088538b60d78d449b47368c1ca4c1197ca064460849a58d22269268dc0071a3538ae25885089c53028424081109c4f0b640894e2583ee04ca707c5531c1d388e27184d30b9d15fe0268c61019a06942bf4e2187121cf439b84dd0e66119423080cd07a6014c19a81a509e6160270fc3791a7e33ec6dd415d8472057270ec1df05361c0a70dc14309f312bc27c472f8a9615443974dff868e0efc6ff4e19835a06ac0588d010221385e1b883650ad6114a21fc753087d38560268111006e00e41694e1398ae1a7a708c52f110135ae06a879892ff03843cc477785ee0d043bb43b1845e25fa104c0910ed902ae21e85dd0761028e0558209014500f601e8d6a9c1f19cc2bd4e0d82be382e65e86149c13148430a43ad872e0eb2703c523197d349617b8d24827b12bc09e4e0580760e2419742e984920ba2701c6150eba1e526b7c0071add33ae1248cea9c030db418b4dff86da0c3a6fec46f056e1a026fdc4e71bf300ac18b4c17834237e25fdcc1717f606845ed4c17832a064460b4bad833e06545d64df9832206745db4c7d832a31f26f7c07d1bdd287e02b8061143d2836506833f13f137a66f48b1c9bef19742274df589820cfc1824df38c12180c20c4a6594ca31de02c8c769be3181c30285909bdf17e41014ded878230c26f5c6c30b651d8667b87609bd30cfc19e8b1a96f7015c5bd4de7804e01fa612c027010602040f08c249bcb152c1bc86fe88cf03341e984669bc700ec3bb40bb884602ea22ac42106ee1caa227c44f06a611526dac0c91b6a03126f0c67308c9377e4ca807504e21112693c4231a4d377625582db0225376e18187530881345e68b80c49bb304cc09b85390f0d375e2ea860e9bab05542854d058a4e32fa0a7c0251a0a053c1144dd3811a03d4054462f8c5a18bc1b54d7180520d046b84dd18ae214ec6e7c30909d13736150867694cb29940308a6c9b97) (q (ReplayFast.packedGroup 6 0x16845624e9b80be2b02742ca03140a010c1d283c51a522cec1c68d4f083e16842208491168513661b7834709b20c3a71cc19d161938a602f8ab49c3308ec0af4d959ab62ee23d5c6730f55032e06a804d06b6032a619cd5d08b215ea3afc6dd0ebd2ebe0cf8195175d30be617819d03222eba617cbc1031a2f52614c67108e90cee6178c33067630a2617c339067e30ba01bc38d006d2f1636c875908c929662e0811894af295c52c8228976b36545da81911789294606a81089447288c02f8a509b03199473e46538ca638e2644c6030c0e16d42e08d80925b24b44ae868b12bd2f1e2df8c88975b2eb45e34e0d956606445574df5877601a4040478983ee1e225b2cb6503222d8a3c4c0270f1136c63328ea69b1f05b43964bdd9b1e03225e3cc1717ba06345e3494791da251c28e89489b43154c577416d82da05a41144789860a0c0c25c83a50f1136560c6819d17b5364e69f871f18ba1b1c1d586d700c63b940668e2900e52d665ac8b0c9afb36846a6c191033a2b1a67fca67194306445314bf797ee3c5c6504cfb9d662d142448b4c887f016421f4ca194e62fde2cf8b8897e31b540524bef86ca114a5b6c19116d92e263bd8b9917112fb64f5818d13c52fa6556818d155d2f6626d8e82977319941b88574973706345734b9980b22cfa5c4c77b14e92e1e3328cfe96b3017c02c8b6495bb079c77b4a7980b22e7a519c1a11b2128c6742804c864300bc1904a2d80aa298a515caad00aa2982514c1e11dd91dee3bd8f0e944f33dc33c477b80be06540728aae8e2f017c562454d80b229e221fc05515710396788843f1a8a039438b8ec28a572d0c19c8b36887f14ac78881af01ca10fc2a6475796b60cec59b454d866e1dec6468389194a00ec19885c3168612ac6a6452b8b463c44072843f15e615340d781a516860cdc1788339166e2d841c4897f0f3200ec1988b5501aa13cc7388aaa81cb03942cd8f1101ca10fc027819f032a2ee45188a331b25130674d834f12f103960ca8af11e2210fc0cf81a10982351407281951e1a2b84572852b1e35039607281db0b4605bc56e44c19e22069438b81950eae3c3426083050e4213745728ae709ea15f23abc54b05e225fc3cc80d515da130477d4717887e06542d18af2887f10fc788819f032a1d5c0278a291762289c6c9443f887e3c4438b877b86720cfc19b82fd05e228345988d7d0d360e243cc8d4500760cc42a68b4f01aa06940d784f3154a39c45ac4757887e158434285a48e2f06540cf8f110e2e065421f8f1106f21d5c4f3869a8eaf2bb45758df519f63c0238bcaf1009e27ac56389e71b2514ae260815b0a5510fe38b843f0b322d0221fc717087e3c4419c87571e291c5e21f8f111e0e05bc3bd87171e2206540d08a27161a2fac51482d91e3636c40d581ad17d202c425381128ef73c4419c8757832a06844f38ae113d62b941c4803b194214bc7508eb68e2f280c34dce93035a12840708edf1b5600e41c68f1c8ac708ec706443f9e0e05bc78882f1032a3c7c21f8bed0ac61a6c1bb8f010e721c6c78184548d3716645fb45639e223c7c0d0819514563c440ca82f106ee3c0439c87370e360c1425c85630e5a346c75487b7173636545f8443f9e223c1c0b78f1f03420654178857717321c5c3ab86410ef612e4006869b161a2fac0fb848508422e1c1d5843e8d3719043bd84b90342065470f869b17123a0c5ec47579e223c7c0d0819514561a6c5f48b0d144e28a470c469b8ce6152c2448f010e721cf438d84dd0eae0c1462c8565034a1a6c15c81da94572fbc5158a2d17b2386625382d91e36389c05b8e189e3f36ac07084a1071a3a4c003801500723b7c0d6813303c23c760588d3505ba36ca5ccc54b071225fc3cc8d45068a00ec19880d5034a13cc78e8beb1ce22e6278ec3790afa137439e8f0115d52fb62cc8bec9e2b067c2cc8ada887f10fc181477b860a1dec78a4f1b85b2076a780c48907293bee1828efb0e31036606c8f008e1f1bc43874db186fe36c203bc71f0d8e01da53bc05914ed399602c8a609b0313bc2a34d2f8bee3602069c4251a5e034a6d8c6410a960bc424284211cca36c43bc82ff1e293c661d18013065d33a66748d3e90eb283c43a4f1780b22cf278ac54b0acd2da60cf81a116d13c4e02c8ad09e233c2c787c19515cd3c360ca8aec9e170164784c19514c53c1e0cf8f05832a2b1a781c56306093c061f1838508ed338622583c18782338277fca9107562d2a763c1f71d8d3bee5758ee915293bce7798efb15f514ae19d852a9df7066c77d4ea7894e0f0c227437b86f63a9a77ec05d15713bee7798b3e9df30bec08b80249def078404247618ec2124a128c1f104a115f61bc857c9deb129c2274ef380c23bc6581819515bd3bbe02f8ab08e5f153c3974eed847e08a25dbc197030e2eda738c4251ce139ce01d8389066235140aa8e729dd707cc0414ee986fe3a9a773c38d01c2014a2bec54b0af91d4e69f87531dcb108c771c3ab08813b860fa80829dbf182430284789dbb013c6e4838f03c208fc69a4edb9a463a6a70bc0b51c2d32861c48ca09b730ddc6dc4ed9874a348a76bc2d703e6044c20080829dab05240bb4ed3854e0b9a768c54b06fa1caa767c6bb05d5359e1558680876f0edc6b34ecd8a0e0cd26b3c0691acd3b2e08b84b69d93) (ReplayFast.packedGroup 6 0xb92472ca55034228f246cc1a11449019e12182a504be13c42db80670401208e05a8d4a80cf208c1ad836106a6019a22fc8d911ca253c22f895e91cb117422d895491b3236c46c845911c9354e01c81ab0095352e12182a50402350e2db825e96df2dbc5bdc06116f52dbe600805916dd34ce01c804a9a270eac4a540ed848602e204bc2a50cde040c07680970072009401380b88cdf04543374d01982a3a32647c07b1cd9051e0a5814698b70f4c3af4bfd8842120c5fe4c478b1606da2aec55d06d530a63208d1297fb0ce45f4c3ab1bb5051e0a3802497930bc46c246eb8dd606a2565c043071e316a0c7c18f15952efe1aa8dac976f172c2e28438858308f4160463982422b5a033c4f104be019c21b86388cbf193c2b5865f1cd50366250843301b11d7e693875f08c525ee031897b060526660a081c702c91fbe1228e58858f0784120822885870a6c5df4205858e081416146a58d4a27e213dc7ef04de09ec49347ef921a09cc48b47eb84f609cc4cc47d18fd61f4422d87ee933709ac13c827513352b0617a84d11aa90b8625582e093531a3c4d449d186e2274243ac19710e90c36078830c86f70bcc1bd4abf80c23bf2508c0611ddd0866652821884db0a4413649a385e6354a2f2c4d314210e7e12589a283df17940f7429d853a0e7a23fc38d08fd294e0658a528aff0dfc2bf4639808a18e22c0c37f0b012abe1bf8e208e4f0df43934a418c660daa50cc45b162128560278dc91a690b861708d4a9423045c28185c2941b16247084a0783362eda4ffc1e1048234024fcc58b056a19f24fac2a7056604424f0c689134d26a6343868d1351276e0e982471da5275e0ea8ed48b1b0b5c08944878b1a0554243425b886e096a4e8c6591abd27166368ac11ca63a9a4e0c4b1066126d60a884b50a19268e35b85390c4107be117807103dd1dce2ff84af0ee5246648c8199032e2f0248ccbfd033a2eea489c913121a09ac487491384ea09bc48c45c98b92244a43ac19d031a2f2236bc02703ee04ea2e4c26f123d170e2ab84b68b7b3184159804c873f18a412a421b89ca00ac09b421987123ada04cc39f013201b20f2c9b51481032e02c89d100c227bc4f380cb031a2782065ca1113ce2afc4fc89b503c22abc5068219069200ec0f287990196009c06689db13ae1b5c503819103c627d210cc5970b862854106821b042e086443a89e70b9216f45ec89ff09ea06442d089f51432188433e82d91382271434789a297b300ec1c48330958302d46b04abf9422279c0c6892f13c12abe0b784db0019079e332844e83cb010c0f281e705ee38da4efc55506e236fa0f1c1e303c2199414540cb83c6079c06549dd8a1a1642497c02b125d26d602f89dc925f07940f084e502751d561d284d88e770dc46b1471d8866311a294c92f04e2246226ac42d1d3d12ce590833f169d096e033825b019112b60158d86883f107c22844878966142a20fc3ed08a50fbe15b87a2878b017c78743198dc207aa04fc30d17d2027c18683c506320c34223431998e22b0204fc30d15720fbc55f833d09ea0f1418c8ab506921dec560841f155a39dc6a184c309021c8438c86bd0e4614a46ae85a10c160f4c04f83c30829107e186831915722ad43bd8ac1078a0fbc1a48e0d157e0cf427a89dd13be15dc01381f702fe2abc2a985a10e3a2b147508dcb1d4a1cec04f84ad13690fbe18683c507de3bb455a8c29155a167c5d243ef861a2acc0d08e7a861b017c20f83c50eaa0c3459c8f0f167e0fbc243430d9406281402184d515a2067c59f830d1c71135640b8a03140a13542728b0d14f7068459f4755883e0f143aa8ad1033e29ea3aac4df191d107e5ec8d330eaa107a699c05f06322f641a483c50aee121c59e80271a652f6602f83c5090e2c743bd816f167e2f64586819115cd35e63bd8b089a6713d449d817f82fe38ac2758136991f00a41e3834706290c361b782f50cca340c1e58817061a32361ad845298e313941b78d32985305bc26f8e8289ab07dc68183cb102e0db404184d5081e198a5cdc115063d270e22a87391b711d5619c833d1645121e5cd8ad0883f0c6464743c5878a35e418c857713862ae459e84f5083e2c741a48c8d0ef62cfc5738553090e1d54715893a8eab16845738b3d0aee2d0c75281911619121e544837d05e62ce42438d3f16761c6439186ff1cfe108c0178e9d153d107e20f8b391a3e31c220fcc7107df2cf427a837d05e615dc37e8d3b15ce154c742840107de1d543a784dd0dfe3a8c2bd841f071a30a253dc59f167d270e1e2859f18e11cee1c68d8c81c710cc0718d9c878b0f1417e8d79063236dc1a4805f06721dec18c857715822afc27a8aaf0aa629ec754871d957e13d419c837d063215dc25c8e2b060a1c8438e85a10ade137439d8ac5138615ec3448eae9d532afc2d08ac51c1a3a963328bb906ba155c75285090f0e27044e1897d0d2a07644d14a7b94f61dec5608abb1c3e3aa26dbc3c500be3bb22b3c36d0b9a00ac70084b909aa159c6188db6878b017c6bc8ab5078a3bee5608447832a2aba1e2c9dd13be34ec37e836f09ca0e9419b83bf078a168455d809f0aea3abc31f84469def137c6ff4d8186e23602776c77b1cf7167c5604d799dda2b4402f8aac978b10a473d40cf819e35e42128bc49ddb2e6c02f8be89d53)))) (q (q (ReplayFast.packedGroup 6 0x190e139892511fa23a40a0873e8c5b18b46068b148c5b19143218c1e8c5306440d08be48b8324cc49f843d126d161e1b582fb1241142e5d181911751139e60783b783222f8a02dcba900b62dda01ec513007a0d7e35b8786861b0d6c75c42a1927e09cc48d40ab855225a201ec1d900ce090c31686290bee08041af8587007a19dc05582a10ade02d417482ab061a2c641fe847908be06445fc42a19cc218a42fb835f0b0e00f4273862d015619dc121820100ce07641508a3b076d139e2278cb90b8a10ac6e8844c876f19b41868b1907fa11e422f81a118750c361868e63016a0ff423c845f139a208c28e8b9712b203e446f430d87fa0b4623c845f16210a8610e82a081d3147447840ab8bee090c1008513016a12c4174821d0a1614342cb80aa807b161c4aa8629025217dc0ec85130486168401e84b114aa02ae1a084e8807b255431485f70b0e0d7c73086b3089e0c2435585a10b360b8c16886850486075c31681d90a26019c0f080ab09d20d242e0803d18d228a2055c3fd048617dc1008e6100f206f41a089f70bee080403782fd0df20bd40f080ab01d20114064866f1a020c343a340e985ea17dc10081e101d203ac02183b71a02139c186c03911b2068452b830d149d02ae03789cd08be1474055896b0c4e248a37cc623178e31a401c866f01d2117c05589cc8b0f076465e835f048618a42fb820112aa04c409485131cc212c44b38a27043a142c28689850b2e161c37c832e944f2554730851306be18a430382430bee080403c81310252076451484b1016a10541748a550b4231cc37cc6f909d1259e0ab850d065610521afc9550c5217dc121820100f204c403381d70c5a07642898e6103c2041c35d82e90cee088410e82ab06be103c2b4c3f9144e15a425884d312ce16941c3838f008115a62b484e8944f0c44681834f06a633422b4c5690ade165c285892106b6259e028832d008124861d1863d0b9d0d7e35d810705d20aac10e8221048617dc100807912aa04c4289806703c2103c1fc835f1df230541b083631a2a18f43c5c2f50ade13a21afc51306be1e2c1978c488ecf0d7c1b485908c53019c4aa81d70c5a07643b38e611a36289c03d8137022a28ec4b38629081e144c4be89b509d60e1c1fc832e8c53255c490868d0a2618a44798903128a08ec28e85d70c2625843c984eb19ee15dc6e64a3b8c0a0aac51440ed820603b2513ccc900ce075c3b38a259242240c2df8cc493131a4c61c498580f23be464782f70a19143e19480410f4e143a316c1d70c590556153860702aa28a2316c0670c5a24924b4c66f01d118b63168181120d18b6483876712c607643168513130a041c35d82e90cee0fe410e893d11ee238428f804912d233fc7028c48930b24f44ad839315cd18b612189550ece258c2fb820100f2144c0de8e610ffa1fec680862d081e261418483491a7627dc139896d0d6619b2184c57106120dca4c2c44f1a461acc65c856f0c5e17146e7462d8ff60c8c570827312da1acc65c856f0cda1714215862d1b8e13a24c1c5b512eb02d4100476783b21d9a4b9c0f9172d1d9e25c89550a2625cc4ba802b06821d9c4da81368ecf262473084b912aa25d40338df91a360d3c0eb8c6106aa34ec289898305d21acc3b38b589307075c15582d1130925d64c4895512ea009c076497592aa12e409b8115131225d433b82e9054e12e468d804b130526162c885a493072d640c88a2d173e01645b2497580ce078416f85a10d661d9c51d877b162925ce4c484b912aa144c0338e61048611f468d80b900f604dc4be89b509d6161c19783f903ae262c292852112e625d44c189850726060417f8be0931326244c7898a9313255416784b9048626242db8b9b178d26261fe81d712aa0b8c16784b91a36040c0838067048602d41008cc90b6a28a408a8c69026e00ac28983490a0e19f423c89930a46273458c8b0d1622261c244868713112736474827311f1264e4b6899188f2117c49282731621263e2928d50931723ac291893c92fb262c4be498d840216ec0364955848607fc2dc85b51ca6331c746851300ce07844aa8a2905be0aac512898d0a16165c5d6498d931a25844b1851d11e526363b38b19131a146428a88f6931b25a429189910d0e264a4c5c98b0a2e1494290898e9317262c28d851f1319262e4c5852713992896121851302f525560fe821d175a02d42d082e8928f25a428c88f69047247c492868d12511d9e3b3827311d2148c492476791f2148c4b6466f97ba030a2dfc96504e62482060c15101810a8605a82e880cf090c15280671a8607fa12fc05914e503060ab8c8e812f3b0c5914067854a32a412181e10cde208c17482e500ce1d9c6b9825f0b7e16dc2e28623178e05b44aa80c1002e00e40ab80970542168c659473f9c32174c512449f961a01645bb42a19cc2127c22b8243040201bc34285130d6e168418f84e905fa02ac47c88fb11da23c415088e681571cfc4b5894712d225642ee823b0156333c309473f8a3a25b44a4896f12b6241c150c0ab0542289c39f4cbd997a352c28f851d1279352e49d852712d132f647b88f50a3623aa060c9551952090c152825f178e208c172806709e203042db820100f631cc0f085bf02da0ba4337815914ab168c2cd8e2b063d289665e860e92ab090c152882303ae) (q (ReplayFast.packedGroup 6 0x17744b6472d924a09cc4b646778282058a150c1bf0541142e349868912dd12d64ae88e308ba25c21b9c91f04e625721aac2e905bd0c464708049120d0ba64c789630a4e23ca171c60f0f5a391216fc98b127107f64ad89570a4623c2061c06701260aa406180c9018e0d6c0098053007a29920dbc1071d9d05a61a78c8c822b045c2e740ed869e0d4c23d4093848600f404940c9807a090c153809385ca260c514405b836a35dc0db403d83ae024c07683fd0622019c064864b05be05b401e8373043a016c0fe80b505d2168c1a9834f08ee166c33b405b86e6087409f809306a603b41fe8311069e019c064864b05be05b423b805b08260d441ab803d037a090c08d811502d231a464783550402332417185d113021f644c9437381260d4c07683fd06220d3c03380c90c960b7c0b684771476117c168819116d601645f543558486323c05c4309896a13ac1a2851085bf024c02d834f03ae318202dc0ed07fa0c440498353069e032402d8039147611d40ab805108be282c16f415782060aa4075405b83ae024c1a980ed07fa0c441a780670192192c0b6847700b607641aa803d1cc2142c020821d02ae0dcc2c886ab1b82346c227830886e703b401e831100ce0324325816d012639841a983fd069e11dc33b834706e6332405a8bf719062c721b9c44f0b3e0dca33bcb4f08be359c1718cb28a170d1401f8a3b03ff117c5a7405b848607fc2da805b05bf0a9c0a98a2880b7019c1888e611ca6090c0ff85d10b6a07f405a8e8d03b203b4209803d037a078428585a105be168c01c8c1700b5192e12180791319139e2dd820082db040c05540938c96075c121809302da39847468c5101da00f41a48d4509cd192e0ec81d70486024c0ff85d11ca6331c746816d01da00f40de80671cc2168c207850b889e19dc1fe80b505d20aac16885bf0df22734305850b04e6247a305c96d1212047c150450b88f2117c4c8843d1311127e346897087b31f6c0a087d683f700fc1c38ecc8127046c076803d037a39841ec809305ee0bd40fd816f0691024e049867702da02d415480c901d6019c03c80ab071a03b4021864b07fa3984121850b1a0231442d183488127192c0b680ed07fa103c1ec860b023600f40de8e610f4a07ec049834513ee075c3968c8f022a28ec22f8479032206842cf8bf4812705b43258e61037a00f408d83d901da1e940fd83fd081e1ecc153816d00f201ec01e8243012628ec24f82d081270a9c112814f0fa2024c5a747b39cc206f401e811b07b203b40b6864b0f4a07ec1fe840f0c161cb4647811514760b4422f847903222fca3d2c1d3025a05bc0258c5109cf2fdc273464b83b2192c68d473f9dbe1a8e22f8a0a8c9703b41fe840f007a192c15482ab08be11e429d8b4e8c9700f40b680b501da0ba429d895483f71f5c3f481fb0bae05542b181430ff107ee3ed87d703f61fa21ecc16d019203b40338e61081e0ff405a84131292192c51d83d90bba25b435186b305d11a8e4ad895112de116449282a911c20b4423c897287b303b4209840f12b60ff44a8864b147625bc22c8067124a39844a480b500de032435182a911c20b4423c809104122e5c1ec874b09221ecc72246a380ce03b420989250c9628ec4b7840f12b60ff44a884591cc2252405a806f05d21a1472287b1199a0eb421e86b312d9192e03380ed082624943fe87fb1cc225241fe8951081e256c05a807900de087408a82e9191e1a1401c80ab11c20244104845b0e961ecc722896f0d4625b42ee843d07b105b6076803d037a019c730824303c207f41008cc9023616d42e885ed0bee103c05c82cf02060b8c1fe80b102da04fc39f87d912da23844a8896312b624942b28627041209cc21e87a50c951f662b188e911f223c4139869316311cfe4a1894911da252c349873e8e5b1f9c3fd87d503f61f62064c04501da00f40338e6104861cb403c8e63019219dc08180ab06b60d841a98435086e0ff428585a303c20d246288e8d1bf61394472450b83c2329401d850b06691cb612180b9048608042fb85b503fa019c0f082cf020605b473180c30e5a07f2499c115026d1d1e1a88361089915a603c80b88a17030416f4311881e03b2150c1410ac507ee0a08e190476175c70540ed83f6090c076820100f201ec03381d703fe076401e8e6103c21d1c49989550cee0ba4110821d0556142c6a2804b00a2346c2b4834f1a460c445d08097054125562d08bfa9267075c2cf8599126624f66418c809267351453d805f1916237e04f8ab68a17142c02a8b6c8e8f090c0768974893f28a40c88a2e83f703b412181ff007a07ec24f8b130b3e137c58a80e51611127e0fd824301da07fc01e849f09be2c4a24fc1d70e8e2d643cc8051071e2c5c04f8b0a83f7090c07681d703fe076401e81e1063e346c08a81fb05be28a433b82cf00962d620fdc6030c0e151c51e40ed8b6a17442f985ed0bee03b40fd803d093e2ed23a3c6770b4235e458a449f8b6a17442f985ed0bee03b40fd859f17590c3673180c902060c3405540ed83b2075c01e80671cc2090c0f081fd01da11f468d804b01720b3c058813f144a127c150874709ce167c314449f837a127c58a856512da32fc47c449f8b3e127a46cc937127a1a4c49f482386aa2fba3a3c5bf05fe1be648e8273129519be4a086871279) (ReplayFast.packedGroup 6 0xb360308a428547017455d42a1848602e40fb8ac883f30104779416991f223c421e88ec829f0d9c1b08024824b28b453c8b6281f3281c5d540ed807a0a040768107080a208c020827d0486078405c840f00f207dc0fc841107f2129407c812505da0884155814f0b5e151c27e85aa829f30c4490412583c2090c01e80ed020e0a04202840f017201e40fb881708220fe42528871093209f407c81f91046010416481250a8e32244c08a29018214041b08920824b00f414080ed020e10140b48243081e02e413e8d7b082212640ab81e100f207dc1fc84a510e203e416481f9104604941128d53196625f4060898106a20d842c341259452181c4be8a2281f3076466c40ed807a09f4140824303c2113c6f7807d01720ecc1f9810305963b1403680ed024a04ac62680f9028f28ec39f8a2881f308941508147096e37b2076cd1b05b20a0407c8451069e03b207cc35b01db013453240d38702034a049c09900da0e6c20a4041812628ec01e82810082041c08182cb01da28a430486a28083010400a803d0502090c05c81f701260d7452c8a29059216f45324041848600f4140835d029e01042ce82ed05520a9c07c40418546024c01e82430172053c14082e505be323c13e8e9700fa07e403c8a3b06ba07840208a29157e28e2151c093007a090c05c814f05020b9416f8c8f04fa01f40fc80791476078415185131d2e0d74020c22105520b3415385ad0f4e155402085910c7a0cac2818d82854700f4289835f0126090c05c81f702ea28a430382d0829f00f404982c90b3e0764514835f0c0e0b445114093807a090c0a782d9012607dc05c4093848600f40a782d9012601ec05c4093807a37bc0f0824305020d740a783230b3e0d7c16c809305ca0b7c15180b9018232cc4be834907fa00fc19a4323844a3ae20a7c03d05020b7c1ae827d04860c9403d8079064605b401c814e86470d74191432586ba02e408183238296299218bc69305d3073458342e586ae0da42ba414f843a08940a742df86a20d8c2ba414f8086053c63042a386de0c5a0a5c039009903b61ae80ed1d2a11ea049c03d0292052c140835d18c20764532406792ca251421e8956807b090c01e8093043a0b940818067029234cc532414786ae0d440a342a186d20d8c0a34067848600f4049821d05ce1a141728103020e019c73082df05d20a84151891d11ae250c4a488ed0ba618443c98cf71c821aac4a642a3848600f4049821d05ca041c15082e905be0b9c08180670d560a8a171c76309250a8e31f87a50d0a0c8c4698929123e249415182e2864718fc3d280f10c4e0c8c46d895b12be23c414d823b0c221e4c3cd8cf70dc619e44df8577064a1e640dc899912010c9622f845704860fac05a84e6864710f419188e112de11743b08e40864710f431f87a50c1e1e743b28493092e117c1c9832307fa2502191c45f08ba0ff446a42a185d20b7c121803d012608741728103020e0b9c0338e610d66249c4a587a50d560a82174c243007a024c10e82e905c90b7e121803d0126087417282df05d317b44ba42df864e090c01e8093043a0b94081810705ce398416881551a660b7c05a8cc885bf0ba416f81fd089e0c9419188e711f22344476843d00921aac1fe837308f22e0a193c243007a024c10e82e50bee25d20ffc7630929024e0ff851306be024a07cc05114c9024e0ff803d0c86024a064c7f50fe60092061c7e30fca0092049c5bf03fe144c04982a90442032401e8e6103c206dc22780c305d207f416f82d10a1e012c192832311ce23e446888ed0d2610f402480f9170a0b4c5b343238a46259448188dd128a10f40248322864b25244b68907062223dc21e8323838e2dca168c2d1128e258a168c2d111e6145447a42d18a3a148c4b040c3818616fc730803d036e07fc289864b01260aa411080c91476019c1218e8d0df20c9419484b10b060c8c0288041064e0b4439689cd0a3a248c139896a86470c8c1a48d3b0b51160e12185f71d1a04c473081e11a023be41b0836307fa2482258c7fb0fee1f52194c2431d1a030c3258093055208840648a3b1cc20ca4258855b0ece30522adc3591c6912c63d38040865317dc0f082f7070e16441b483650ab6305419383a2864b17dc0f08c49096234e417b8329064a160c680836712411be601e81ff0a26024c15480c9197a31243d18a648c87144c63345bf807a332435985be83ff07fc35986428d732afc5088ba68c8700f40ff85bf19910b8e22e82e2896b250c349894887ff17542f0894885c7183c1718793124e33dc726437391f6117446842a192e212d44ae82e312d907fe04982a9019228ec01e806703fe0a8432181b71cc21be42f087ad089e0dcc1ff843d03222f3a1ffc92712e212d4171818112da2f441ff84788c87019c064803d14760a840e187ac85c71a3417142a18c862bd43d982a1036e1ae23d9caf503362c52150c59d05411ae657a8b190386242c483868d1201190e12185ed04021adc2dfc0b505d507fe064803d03fe2bd412185bf0386240a2dfce8d03362c5426d82a1830e2f6a0ffc067048616fc2fb8201016a090c746812d01260aa451d803d05d60a8435c861d07fe11e40ff42a1807a0bac08d8e6100ce1be406487a50f5a190c4b682a111f1190e342864304e606fc47447ad91fa09cc48447a58bae))) (q (ReplayFast.packedGroup 6 0x18c21183ab1a7e1c6438f8c530d8e31746ef42af843a083c0be42a3828a15e43c242a18baa381a14fc4271c8d0a6e353867c851f137c1a3847c8307060c4ca425580d2009c0fb83bb010d094e123825a848b0d941e68d7e84130d0437e40eb8b7a03aa01fc03f0a0e0cc2101ccfd072907fe2118dda80d701ac6c741f983ba0a5462b81888387092c31041a3855618d20cdc2b3055d06262ef827703d505ee12285ed063e331a0bbc1ef19460ec20b6c5ed1c7905a62f68245040505562ea8614829f048c2f081ef09921dbc37a40a7811e029a0a3c55306fa1cd209ac105009904960928a53032a279a092c56100f903b61c6849d01c2342a074c34117b1030628c8638817325dc4c3868b0d2a1a5c4e440938a3622da03ec0cb140501e64f78061140501de23982b7013a19fc2e383ea80830a7c0468c9c807b00f402082c9048601dc05c81f700f209f40f08bed14520b94092818d1455010601e824300ee02e40fb807d012603040208281026a03a4150818d15bd03a60e681690a7a05e203bc0e907e60ff40208243016a3214721803d05b2024c06084b9050202840f481f902d207345408adf00ee065457b86fd160503a60a38041016a390c1218c85007a0b6c08182d901260304076827d0502099c074816911e223dc0a788f881d3046c721817b039a2c1c0bb84b503f21774320843d129e256c48f8601012208ec34381df0536257c51d813f0d7e158c37380e9034605540b6417792ba25b4493894b12a61a342fd823b012208244b8874d147604fc70e4147808202d4721803d05b60b2c08182d901e20304076827d050210240a3414f8d262d320a3c14f02f605dc0a3891f124a0c5c474417b91c6238446d831711a1051e0ef814f0536051a0a7c8eb11b20ba20a3c177028e23dc0a7895a82ef257447c814f8726073457d4147829e051c4778317129d053e65e818902aa1a4c0bd8b06828f02442e9814711e20e4c349845b03fe183a0a3c5fb047618543c98c9d027e051a049c0c101da01042fb803d04fa0a04121844f1bde01f40948131017210241f982d902060b2c76280930386053c0bb819a8387070c302873e838728a401c8a64833711441ab8c148313256c4788527126d05ee0e681c311cd05de17c82f506a211441e8416d923e060448040e992b203a44ad41578c7a3452060c2430082041c35d80c1025a076429e82ed043a05da0a9cd3109dd030635d81070486096c06088e702a6103c47f4153807a0a04484827d11fa189c07689070ba6041c35d82670486066c3c987950e0a1dac0a981bd05da0a3c155825512160624343864882a700f40768907050224242e985270d7632fc1408909027e050c51d89051216181c3438a2905922c1a060c10701da00f413e828104ce090c0e180c112da249447b8299030231ec0a087090dda06a402383110ad205b2060c03d050209f4076840502ae030420782d104ce05ec0a081c302a634143c9893f12361c1463d40c182ae00f41408107048609f4020826711f21f5c47487d511f6060434382530aee15e447a852f1a72030405c4157807a0a04076840505a2090c13e86bb0386099c51d83f902ae04fc20782a311f223a44688299030231ec02487090dda06a2151c5fb038608ec68282a285a31e942e9894a8547070c48d88d5126a077c14c818100920244375417b8546249c4a5893f12e206043d2817b03350a8e33785d30d0e24a40cd879718f5096e15381d705d9066e11d85270c29055e155810708de19fc0ab825b0171054e11d840f0c26185c2eb85d30a4e26ca03bcc41075601da076c0410bee0e7a033c38d02950106033840b00ce01f401e824305a2019c03e8041007a0a0412180ed017210141f9810305b60a8c0cd832312ae25744ad85650d0e257c51d8b51064a054c2c58dab03710c8e246832315f50c967498a64864707340e183230d26142c47b8907029228ea191c96d11f224243468149147625c20cdcb0703362d7a151c45708be26f451d804f14c903b607681f8812f025c7618de882f71e4c382829c80cf019c08382430172019c08381fd007a07dc020817b05460154186ca61033e29d2151cba5155905ee01e82c903ee01e4020827d048607841728a2913c6067c509413585462bf203dca6502060132033c13502f6010401e827d05020c8c03385c100f60c5418682ff064e0c940ec8354864b06f40338b250aca0c92193c30d05fe0c54095432587fe07640eb860b02d10c364a5891d129212d42908e5b1c92375a095cb25033606545e5407b80f600f4140832302f6010412182d101f2019c23e812b02d207345818a8115ee159468942d185b202e209ac13506bd07f65088abf15f504d63018041007a187409a81f7016a07f416480f883fb01e401e827d048607841768a2905ca24f209ac03d02f617b4208860301da0104140824303c202e410182d9059604d423e81f900ce05a40e685c116062bdc2b282ff129507e61688afc82f7104c01e81f905b2090c05c81f700f20a04207832300ce0b2413e81e1127a0b94514817b0a8a05a408f89e282f705ec0fe42e5844a0c341728d5283fb019c0b4811f15ae148c0fe8949087a25b2191c1f9007a0b2416c80ed04fa090c0f080b900f22824514830d05ca354c55d805514dd0b960b680eb071a0c8a168c0611671) (q (ReplayFast.packedGroup 6 0x162417a84c9107606fc5ff8c01067a13f444244c985ee144c17d8253014e0da42c185090b0a017417a85270991160e28982f505ee160a1b4c0a704a6144c055805d05ea005c1ac8369117a140445f88250d0e1a4c12388c1114e33e4082804d16dd0da617d82f706d21422298c2fb05ee22d40a6882086d30bec17b814d0b0a209c41486871055029e289836306a20bec17b80a70a1a14c41088ce30ae90af61a4888683db20a4345882a814f144c3c38603024a094c17a8023001e2124053856f1922179c1688137104a116c08e858710d5029e289878704a6212402e88bf0bbe07b44608689114e104420183f70f922244053889c83db094c45f8603024a144c05581ed10d61e041b482da83db1e1c42485df00ba0bd4007802104561a5c13b88a70822100c3e48085112207b403886f717161b0415e837307ee22721e6c6050c563452129c253079a144c16f8c9109fa024a2e1c86f0a2a21a22e0c841031308ac0c445bf93b6231c2ad45af86c60d64295c3ff048e096c2c840938a56024c43f452b8a2e14aa2d5c8790a2e223a053c22f014d163628f834910fd0f3612981250a2602ac17a8023001e0b7c09b83cd1042145441386030f0e338c16888130496048c40a858784ea2f021e6c51305ea146428e88b70f0e338c423824b023a21a40e58bba84a7144c055805d05ea005c1ac856f04a615741e68829104e1a1c41585ad16de14a62c58c60879b144c17a82f706920f32053c071014d0f3628e851f1109094e1e6824f0ade02ac17a801706b214a417a858b15ee017417a801706b2161c46288c916f6073c344804d10de22ac08282528b0f144c02e82f505ee146c264c349099115b605582f5002e0d64294cc6116dd132644288870d0e22221e6c513015616b21dbc3cd105d02ae264859f0b2e02ac1db45038a0620a21dbc3b70a52064417a82f7181613d4609452985ea0bdc5ef84f517cd1326294856f05ee167c17d85970a120bd400b83590ada20e42c6858718c213222c6c05d049e0764280458785ea0bdc412855d0b0722f429385688abb0bec17a8023001e15722b6c05d05f60bd4011800f03aa075c280855d9bb217a427645298b3e02ac17b82fb0b2e14241db8529116a0bd416f855d192222f429085698692220a2aec2f50046003c09b8c2e876f0bd460782f5076d14a61b183510aea167c055855d0a51158e1a488188abb0bd4011800f05ee04dc1a48097192221fc295c515110914a617a8c2e8a1f008c007878709cf093c09944c998462f8c0d38b7c8157167c02e82f50992291c0558597149102ae17a82f7147e181430182270c0e0d841ac802109ea22f446086870d1e19cc45f886b148a0b6413f8d09013e02aa264c59f00ba0d8c1a882fb05ea005c1ac82f7024a165c16885090aea132427685e909ce07540ec8c610a02306c17a82f70a1e13d460c805916f1143e17a8c1d00b22dfa280c501117d139e17a82f7012e0d8c1a8812505a215d417a82fb09da17a42fb82f70b2e14241a484e6887b13d421e44e79032221442088830a3a32c2264c36306a2167c09282d10aea165c011800f09923764273450785ea0bdc04b44e785ee0bec28484e68a07205434a88268a0322f434a886a89cf0bd417b8349012e206444288830a3a2c8a264c05d05ea0bdc12781d90692025c258c85f110a1a54443405d85ea2ca42588b5f00ba13242cf81fc80bb132402e84fd0962139c2648501187a2fdc2cb809f187d140617b87570962139c26482fb0a02165c284888309ea1c5c61b45018e2e30d227ec2f705ea0d22258c4b10ef613f207acee51ad203d469344fd89920176583805d1589139e17b8b36899f09ac1398872899b181c11082250c0a06d42c844c985ea2ca426684c9099e2d6c17b82fb0a120bd41a48883166e13d45b044cf968612d458380170f6e1532266c4b5160e13340728b5e899b12d42cf8b0689930bd417b852b165112d60308b4289630bd4594449d871a010c218855c892f084c67944958a5209a413b892689270db41df8341061d11f6022842d0e75117e1278dd885cb02d41e182e488bb0ddc78043a380b229ba197c00700160f841d1835b065d116e35781c2889f10bc71144158c06105221ec37d0e51066e126819a863318ac2f3869d0cd1057611c85df023a0c640ae43ff848e076467c43fd85021acc11f81d71da50f3641e86951075071e0e38ab080a30aa415380508793175c30a43af811a0a5464e40a7872e029c36683ae87771b8c0b243b38bbe04740f586e10ced0e7e2cf866c87372bd40c88ade87031adc66b4373811e0ec2162ccad058905ae1bc816a858b072414982c486d317a41cf41638286147c0b14367877e113a105c60104161d2c1ee435f9aea014a020c5ff00810b8e1718612808305140204357811a3872052cdc519820292056c0ad00790d561498141046635b20cdc14903350cc6215862f08a5045632886611a7613941de81150dad0cb61df8ef4865734d4058858c865337b433183b30ca50c9e304860706590c965e28e968647039458a431f899e37fa188c36d085210ac267830f07920d6c1b28c3109fe0c4425b431786e219942668ded08a213fc1ad85c30623005419842e99392272c34a89aa85cb2b7461883711bea15b422942db85be0b4632886611a290b262f982008567) (ReplayFast.packedGroup 6 0x71428985350a72150445388a510fa0c6c63a84f8811b163c02e869701e605ec41a8809023a207c04681c183821574452408d838a01740bd82fb05f2144c29a8541114e21f42ff8587081617ac3e28bd3011a21540fcc1df06a9070625c881f0046003c3c382530272211406088a6823b0a4c02e8697014e0bec17b824f19ba150c67a8537114a21142f588a703ba08ac44685ff028a0bfc43e8413023a1f12079c58f014e0bec17b840d0aba0b7c20180f319ba150c29b84110382159419d8831100a220c42087c10bfe05141158123011a07e20e0c88f106e202c45a88470f8e0a4c2ff814503ba08ac08ec69f011a315a079c58f0806157420680a701e6144c29a811d111e20dc405887f104222d41fb81c10466050444d8091072e0c6c1ed83bb0e9104762ed8565023a0bfc1d9411d903220c408e8882876720cc40d8891023b07041198141023e12bc26340f38b1e157420680a705ee10443c3840301e63b0c13c8889103220c4420825304660ecc28c888281e7223c40587c71042211c079808d023a05da2aec24f0a721572307c80b05fe201a305cab706722ae22fbc2fb05ee220c29b88188bbf29ac19c8a6c8b1f017434a87fc837301340dc42b7856e399a2c3c0a7111a14e417f88a48b0705ec43b88730d12219a286c5f307990a1e143899689cf143434a868f1195136e302862b024a3452229c2fb05ea311218cc023001e139c09d4287850e22cc34788aa850f1a6434888c8847b207c34c882683cb207c348882a8393229434c88b682d30c6c1fb889a829f0ad42c581d51ac904ae6fe880e8193005c1ac804d18c2162c6fe40a7847a029c02e87e1029e03243fe812b0d2e1a443ff88010bce18ac333412b83921f7406487fd0fe21044010800f080602040b48787014e0bd4011812b02de37620e4c7f101921ff40a7823d014e003c01081e903921ee403f81e50ffe19b42f386670c620a0a0f2c1e901921ff40a7823d0fc2029c02e82fb05ea0be431f868b0c5a20041438b2517a619042f58b9100e21fa20e4c0c908221ff2064c14f047a1f84053805d0046003c00b8359004208dc34a86990d1e1ffc3f888010cda1a8429f8c4f0c56337c13385f300a61f6c3e980c90fba072407bc0f71985072614980f103920afc38886f30bc5053e11e87e100ba0d8417d82f505f2005c1ac802108a6053c3fe86990d1e1fc440086050a7e313c315812500a61f6c06287d30ca6345461085f30fbe1f7413484da829f08f43f08453014e017417d82f90c06053c3f88691100204943298318829f08f43f084530bce180c17d82f5001e0be40108449082202043f487b9094e07943298d1502da18c43ee814f0fbd114e02e836106a211443ff84530d2a100c3fe456d811a029603880a489b701245ba446f8502317a11ec23d014e11bc00b83590993075c262cc61127908f6053823d05b211be17a812a87fb11bc46142bb801e008403f8405010d0a9e5d78b2484a70bec17b8582847b029c17a8c11032a18a45ea42079052221c45c8c9b109906fe0df8834826b04d410388b30d0e22ba103c68d0d26232a09ac8c511921a2445540ab802e0d6409a40a781560734053416785f60bdc2c48c4282c3059c103816083db047408f8846815702ac17a8af682f705ec4658691115d05ee34b868b1165053612988c50d3222ba053c0ab00ba05342b681ed047a029c0bd84030a860ff440f417b82f60a9c2a1881a82f7180c01181e105a2331c26d854302f50a9e2a1860305ea003c010881307fa207c20887bb010a01c415382bb17150ff6348853f10550a9e17a8b8d14420b420a7c26900e22e32053c1ed0ada14fc153823d03da15b40a680a70156158402e836106a20bec17a801d06b20bdc09285931886131441388b7117a23242a284af0d22221445585870cbe0b44264831b113e0fe41f687cb1126053c4258caf0c620ff442c458785ea0bdc3048a3f0636227a262c2370d1e22ec46085d5095e380c26242a78ade07b211ec1ed0ada0a9c0a680a700ba20542a1853f10de158417d82f710ee1a342b785450a6e219c434885f10d6175425784c50ed21d743b887950b0d055611e81548b0f175430a8207047a13e43df831b07f2218a0f6c14d059a07b2286c8c90d162312264c2f505ee2ffc15d8c0a83db15b4153814d014e158402e82fb05ee2054414850303da1a5c2c7881f104a164c2a085391bfa393c40c88211006115c23585db095e2074262831b01221da43a283dc87fb09ac584436998c22992153c14d0fae0a9c166c53d05bd0a9e3eb824701560bd415382e7024a0b441668a34854f02ac00b8359054e0aa40298a6484a71a5434b88aa829b029c17a8b22814f02ac2898253014e0da42b783fd05f60bd4011800f05ee22f445b8509029a162441381371076047c0df8bba87fb0da42b7812504a6144c055836306a20bec011800f003a0d64264852307fa18143158c4b05a232bc09d850c8b071614284450d85ea24621fec56f024a01742c3868f0b06143441283fd0ab616b21fec2470046003c1fe813b13ad143617d82f70c0e1434168821118c5161e17d82f711820534415458385f60bdc435814d102913262b7812500ba0bec17b88b50c0e1424286858505a2084410e88bb05ce1a3c434436985ee144c17d80ab04a6029c1b485830a12))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc0794105802e0d641248a3081ff021407f81048243050c682410580ee200207fc0c9127903160f688210246204a060c12d04960214060408d8aba21a4053840b10c20bfc209885e810b04b40908077011a100c06282d901090316010800f020e02041b08105018a05b440087dd0fd21ee46108071196e1f7a046c12100ee0d8417c835905ee03fc10f821705560aa4152808d059622cc42e881108f617b41f5884f114609c450c40ff8272048412582e7024204e42ae82df01fe008c007828b19ba04dc07c40ff81fe0c6407c413985b20484011800f0aba076416f81371759048600b835900ba1ff43498121025a04e402682d9059e0d8401080c509e204f409fc1b114cd04f613987de827304143f84121824204b602487e0824301743fe8693010a1fc207fc2a5047e09f417340f38282057203bc0770ffe017434387fc8183096c00b8359098902361b1836104420a940ab40858156299203bc67100ba0d841a8800f06b2008403b808d082610342a084070f9a0fec4578787112a112c4508475109a021422c808f00e208bc3b68b930e9a12445f8408d8aba01dc45c8671014e0d841ac82f7110e0bfc0bd8895018214d41f888af117e228423a845906362cba03bc55d024a01dc338805d0d120234452840301e610442ae8847081a21fc201888f001e008417b87c7010a01c407f8535116a05a454340ff8806223c3e3807110fe0bd417b8a84811b0174344808d081a1fc2046c05d0d1201dc33885fd06c20d6417b808d01220304446840b0bd60fc43e281c30702226423a8535103e023c45382390636050c70d89fd165e1dd433a87028183100c3f4409190fa100c43c408d8c4a0174344812500ee092c33885fd014e0e9417f887d011a144c29a854311062064079884101220fdc43d4091824208b40a1805d0d12029c17f887d0bb618941cb80c10d861b9404881eb02be1f0413381bd036d03ce301836306c2003c01084110bda345431e827d010205b2060c4af0bfa1dd42d982a303ba077c418884110a2075c13e8ed2811b029c17f83a50bb61574092860300ba0bd4007802108221e1c1fb87c11082021443d81dd00e20e5c04680910e8616cc1d684bd0c8a2e5416d8b8e812308bc3618e5c811b077426184bb1bd607ba03bc6710092029c02e8583080621842ae840d10d20bfc42f4049814e017415c80490ce21a2c2c184e7081a100c2ae8887112a0bfc45c40498572017404688cb0182231402488b900ee144c28a82530a0101de04688cb00ba030415c88c5046e012445c85d5012201dc3b887930c29024604688cb00ba03040a682b9118a08dc02488b901e612c41fa88a10baa17ec6fe82b1101e216c14a81df01221bec02e82fb05ee04fc07f85110a0614042a281450b5a07541db40f3918a029c02e852105fe225470487930f3e1dc43a280771bfa203c158885b01e60fb445040f38bf6024470e805d05f60bdc09f85110a02051418d83b707ba115c72740778aee162c2c283b70a0205143c240498092017415c80c1011a232c0958501029a231411b80f300ee140c07f84b1056a162c4fc86811bfa18dc22b846b101e216c450829503be0c6c048820a8093017415c80c1011a232c0958501029a231411b80f300ee140c07f84b10a4e005c1ac83b7038a059409685771bfa203c0298048825b1b943cf86df0ee213dc2d886148093029c17b80490bbd04ae297825281ff050c0a0850102ce0eda03bc05d05f60bdc29b850100ee05140a783b680ef231402e84b105f60bdc29b85010a3601dc09580ff112904ae28d85d70c2a1e4c3b8874507f2228418d84fb0f1e15dc0954077918a017425882fb05ee14dc280851b0bf61f3407f889507921e7c20d82f708d601dc461880f06ae216a07fc53d05f60bd417c85f517a613b442d811b025a133c3c8884c81e70bd417b853b069103062ae808d1172029c06088af081a221c17f84031129030604688cb027a22fc45c80a705f60be406085430a8220a444382ff112a102c2f587cd17a603fc079885a81830234465813d117e17fc3c3884d03ba08ac0bd8887080e22540608cd707f6104c2db88a10f9a1a9404780ff107a0ec41498145192d030642688b90046003c4148139018105ee3c388b9014e008c007833705fe22542f58cd70272081a09ec53504a503ce0a185ff0522077c20587cd046a0fc4450808f192e395a046c05d0d2e1fc4046858f014e100c2ae840d02ce04741fb82b50b1627e46fe86810b6e188c31b84570822335c079860f052a05ec40d88910f86222c09e885282f70bfc41088b50f8e226c42b813d8466050c047831b03be082a079c81910f221fc3e0887b10a2220c11981430bba023c300839703be0a4409e408d8b1e029c04680f3080605ec0e0840d03f3157408e41c1814e0fdc1fe8dfd056e188c208840d0aba15dc0e0881910f221fc43d88510b0a17741cb81df0ee6220a0e0c58503f20bfc41b8821116a1f1c44d8857038a17fc28f81c083f320cc40d88910f8616ac4458853038a17fc0e0c08f03f105ee053824f081a047415b85b719ad047644488bb05fe225a079c05d0d2e029c17d82f702f620d403b829311321804079824f19ba150c67a8537114a21142f588a703ba08ac446814505fe21f420987c5011e384a079c05d02f6207c0e082330282) (ReplayFast.packedGroup 6 0xb243ee401d803a005c1ac85bd020d00760628049003a00f404a82ed041a034201ec01d00f6012414080c5001e00f417a82f9004201fc3f485f107a2199407c8049007a003c14080230fd217c417a802100fe0be41e8866505f604ec099853d09d10076062804900b602b4024810305ea0be400e410380920314081800f0042346200ec5f107a20124062835106c60bec00e835900f204d41738ef3042a312a09ac36113a23bca083c0c514c901ee062801706b201ea081c6b305cd03461408215048e0b4474880f8818b01243598049024a02b42f883cd100203441ac801703ae31840ec80a70092017400780230d1a1ff42ae81351bb2167c72980c5127a039456c40d18fe2012417a8023001e0be40ec80ad089217c41e882bb0502329c72940ad807a1fa204ac6b30091016e35982ea807b012402d8cc9074a003c0108081007a02b410f86b308dd016e04a805b074a01243a3810701a21acc05383ab02b6008c00787dd00e21ee4124825b0fb605740ad8023001e09fc3ef8133020606045d9410780921acc05383a5012a1d1c007805b02b6008c06883ab020e05760998103178606445d9410782b6008c00782d90266040c0e68bbc81a3012400783a50042021c02d815b0046003c099810314f9027602c8a5a812b0e94024800f00420254664809d0102087c01e4095801e016c1d280490042021c04a80d102060572068c0490d6a041c675409580921ad402d826704fe040c0ae8411020e016c024810302ba0924011815b001e04cc00b835900421f743ef87fd04b6077411681cd0bf608c463087db07b21bbc04a82990302327437487d3035203445ce415d82b6008c0078133074a008404387dd19321ee2081c15b0046003c09982fb05ea03142f780ab8ade13ba04eccc90d6a003c010846f020e020202dc0490fae33540ec82fb05ee14dc092815d0d0a0e9400b8179079a05a42df85af0ab60b2c0a48ce500b636ac055809d020610620b4c04902ba1f5c0bc81d9048e1a141d28023001e05ec0b681690502089409d817482f714f42b785a682d305743eb8179074a01240b6828102d105b60ec82470d0a008c007802105ce05b410f813b007a020465d41798092008c00785b50bde17cc0b4813b02db0764342824719b505a60ec81250092008c00782d1027603e204ac2a9012a25a20b2c0a70aba103441082ff1031057602486b300b904b650f8a1d00b228da042c8b70a3a22d2024c15d009204b4042859d039a04aa042c12d010a0734414404982ba01241b1835105ea0bdc0af8165010a221c1a4853b0ae905960ae804902be0bec17a82f70b3a16541a4850911062c0457c84f51609057e17a82f70da505760248ef282af1f0c07d886082a72be419c8afa825b055c096888705ee054c17a809682b3084c0ac409d85f20bdc04e83ea82b3088c0be412d82a60bdc17a834902a60124096821502b104b60928153025a05740ad8049002e0d6428385f710be057c2bb85790b5220c42b0814902ca066c0dc41658f82056445480fb046a090444288410ba609dc38a415f825a057402481530a0e217c14b80850d0a26fc3d886f102f2056408d82410b8105760248153048e0562049c0930a62220c29088bc82b3005c1ac815182fa05241b4412d825a054c024801706b231840a4815702a20bd417b80971111055e0a984fc81fb055c07d80fd10cd055e3df81010f89054e02482cd1de504b653280498092076409685a30092076409685a10d0a0d6400b81d518c2056c0de82f505ee054c08d8349012e24f42fb885f110e03c413c82050e221c3437981891082114c43f85db0aca12bc5c484ca82a701240ec812d0b4207541ac801718c2030617a8b89054d012602480850b4603020a0c0fb011e321a054c08f01f602a2060c0c102570bd417b80970ac5030602480850b420bd4060811b05de047e17a82f7012e0d2408f887e8183030402480850b4204ac2298e90825704ac060c049010a0bec17a82f715ae01dc2cd85a10a120bbc2c688b480ef146429282fb05ea0bdc2cd85090ad1012617d82f7105201dc45c81410092054c56b8519117e14242cd80c082a701dc45c811f1051012603b88b91052047c02488c50a82050417a82f7110e31fc567414180ee04ae011800f026d01de02488c505f60bd42f48077025613a42d0850e8257012429c88c480ef012446285e905f60bd40a940498092055c17a8023001e16842d1845302660bba024c04910e6075c024887300ee232c155860502ae20a411d85fb037a0bec17a8023002e20f40608141056219f442d85b703be0a640a9812b02363a440ac88bf145214740458c551c31055e41481bd1172055c41e81410541055e41481570286059c45f4157917220a429181570d0a397c3cd86e3047606f40b241578092075c4394151856a311a064c6a90191053e24d829e828f0bcc0a3414d8bf21fba0a2c2790fd504f6155829a8273054418441358bce116a01fc387007d021631f8084817f0dfc05f410585e63b4207fc0b51dad03ce26a8d208183021417a82f70b32025c15e408580ba021409680c101fe04d4302812501e6092467c8105127903ce0968085002e0d64264812d010a0bac133805d018203fc09a8cf9047e08441ff82ab188e03cc34987cb104e20ec07e81c681e7207c42287c5106a)) (q (ReplayFast.packedGroup 6 0x1de49e859700ed022e31d8262810b1084241844280ff10842418dda80f716ec21c407791be2b0a038c137001a045c2fc85ce80bb17e465d405b885a39ba024c00f0c6a290433f40419376359c4d0403d80b22dc2011c59d0691008665a8086803b182420a4017842a0884173400f811a01dc02e803d003a01240078017081a100420788930d1e225c627853f0192201c419810901ed005e007808d00ee00f4240801d00920bd417b80170806104466a855d07ee02440ab87c31036223c445809703a214940478535190e050c4484017801e023403b805d007a012417a82f7002e224c43c868f112e313c29f80c9100e022c4194017811a049403b80a7007a012417a82f905ee17c422483ed080a0f341e8806f004208d407d80410046028c25086d50d821e7c38980970a26005c03888c90ade016c6e2866d03ee213a038c12500920f3404680fb046a144c00b88c902aa22ea00bc2f7024a0124046807700ba0bec17c868f052e227c00b8a011656173c0308631057e09ac42c401780ee0174046868f014e005c1ac833906362cec45e867302ce2d04630807e8083023403b809500b9008e07d860a8043023403b808500b9003e1d2808d00ee029c02e803d008201c420883f900f6003c08e868f110a0bfc45b400f8082008c00780170042030c01e80c9009214fc62783a500ee029c020807108220fe403d808d05ea0bdc17f860f106e022e07b84a10cf6025c03fc59914c901ee09280490bde0f3403d8093111101ee02485ef00f614bc29e805b0236023403b805d05ee1a3c44f8885104e22f41cb823303a2057c0b1831b0b321b7c59a87450ce60f5a038c041011a01dc02e803d00fe0fdc0528071011602163e5868f0f9d01c61d2808d00ee029c02e8071010a047417f868f1109029603b803d00920be417b862b19cd022e046812500ee017402485ef079a022c04ac8850d1e2222045c0490c12049417d82f90bde173c318807b0a5e14f4289805b0236023411a807700ba00f417b80930bfa1a3c41388bd10b203ec0e881630286077c36f8c87075e022c406846d07d5024e02485ef00f614bc29e8125079a0234464882b1182175c0e88120810b023411a83a5024a01dc053805d007a012417a82f7116e21fc07d868f012e04742898c4f079a202c2b6808480ff01041d2808d024a01dc053803d00920bec17a82f905ee106c30185e719aa15742e783cd02ca188c318811d046607442fe807101f601fc43f889b012e144c29a8141028622d203fc2ff0bc2214443d81df072e395c36586d10d8a1b8c25d84bf02c101c63e082ff0f8d0106046803d081a0fd42078041046a08dc3e54041811a01dc02e803d009201c403f85ef010a22dc3e3889b03ba03ec347808f06e622ec05286cb189e14fc289880b106e094c02088b480ff023403b805d00920bec17a807f0d1e22dc2b7853b09d101fe0928049079a01fc29d88ba810b17bc2f9884680ff049402483cd00f622ea038c2f505ee01c4289834880e301fc04280710f7102162f087fd011a049403b805d00921a3c30a879d0d82021404988a30a1a210a049c0a90119021609280490f7a14343e7407f8bc20234092804900fe1ff430a879d0d82024c1e685f3108602143de409380ee0174046868f11461f3c042c0fb058101fe046807f113e1f2c07d808f024605da03fc5e1011a18543ca86f10bc501ee02482fb0f1501de02486b1007b00743f0803d003a01241b0835105f60be403b807f00f6099c092844d0be20f342e782870c620534489407b824a012401e836106a211342f8807b003a01dc03f82fb05f2194c1e682870816044c5594077807a012417d82f900ba19543268077024a0f342e7807b0c06182421d87f10ffa1f7440087ed046e176422c82e280f704043f84077809200f432686550cba0bec17c81e10b9e08541648077078637ca03bc36106a2334a01ec03d00920bec17b807b010a17bc2f3809300ba166c2d180768127056c00e8049050e14fc0ed408580f61fc4092803d00920f34042805d10021a44046c01d0fc1021602482fb05ea0bdc2cd85a10b461ab427480778a12023403b8084811b168c0ad8023001e04dc08f8ad680f7049401e801d009201ec1e68093102a07940464093824a01241e6801d05f60bd400b835905ee075466a853718c20a1c02e85a10b4613a417a82f70692024c5fb8c1a80f700f400e804905f6008c00782f70bde179c2f9807b10de21a440a883f0a6e04ec43581230b861e4456b82670b460e7a03dc0490be6179c2e887f1007a040403d884b10261a6411b861303aa1e7c162882c80f701242f3803d00f608f4046c05d0b4604aa03dc22b0fe2040402485f30bce17bc01e81bd03aa023402e8699039201ec41d85e305261c3a046c023007a07541ac801718c201242f785f3001e04ec2d080c080f709d4425405b85f60bd4055403d803a00f408980fd0d7100f600e8049007a016c32b85e700ba1fc43f086990ff9016e3f8803d009201ec02d801d0092017404a801d011901ee024807b00ba029c34880ad0816104c03c83cd03f102b600e8049012b136c143407f8c061814143407b807a012402dc65b1de500f601e802100920d846da403d803a00f43f087f102021ae201ec049003a043c13087e10fbe073c00e87e100922bd413480b5016e) (q (ReplayFast.packedGroup 6 0x18ec132821d03662772008c593002200544588094802f125c1578247189a14aa00ac59703fa005409580110aaa005c1b885970bca0e1c2ba812518f2312a00bc2210031005600a80170022088409585e509c6085c618873b00360024107859705ca0abc6ab4017802e00661c38555044a32946f885970369005e008856100fa165c09584e30bca30c463c873a802b00442cb81e3002a00fc5324015825600440f1866509c611f41b885e5070e0a2400a822104b230c47458e22802b129c332837103ce11446188227194a0c9c20480ef022100462cb81fd0022128400b40118b2e005c09580150bca155400c80450aea049433086510022070c2e74011870e0fa421784771a4a11d4008816c808b04ac00c8597002e01e45328ca5024100662cb81fd0b2e005c1a98a651a5a162c6a24017802a165c03c80690032005c2ca838702b600ec01f849701d500fe652838705ae2852010c24700f5005e00b859703ad005e03485970032005c2ca8020803304ac00a85e50aaa01146b181c3086a10dc03c8d491c46066a00bc5970256005403485950aaa005c2ba86610ca2021c00c8d6308720e740fd81d118ce3a3c68d804c8033002400d8865026e0abc6e040178ade04ac00a80b900d204ac00a85950116358c271859714ca005c08b803f025e049c0ac8018822f1e1c3108285041e18ec13240b983ee0a32045c0090036117c43640698ae601a2043c78719ea0032034c5550b2e04ac00a8069010e070c0f8812503fa0e1c16581d4810f165400a808711860a22043c59703fa04ac00a859700d215541c3812503e201ec2b88d1b038a021a01fc1c7017200fc09181cb13521a4c4d84087824a0e1c0e640698ae2165c09583871b960034034824702a101ee157815902fa31340a4859080d30a3400a403f807e12142468c06807f30242448c04804312d458340178b160fbc31a4015825601ec27185970bca155409285710ade00540e18179002e32ec63c8d63011606fa00bc01500f615c409584e30b2e005c1008129026234bc109820f003231e40fe81130212358c23480ee8033010c01d81170149005e03d856f0ae2165c63c8020802b16542cb8019002e165c2ca801902560bac63280151dba299200ac1b9002900866b1808b007d00662cb8019194a04b200cc07b0ade15c4092812b0b2e0084009801900d2358c711863b007e07d4026c04d14c900fe0a2815e804304ac0928597070e00540fa8196802b009c04380211bce00fc6338133002a058a0dfc27b02bd06e60058e68832f07340fe4179808a05e2026c387009a16f40e0407b8b2a165c1c3812b18f2065c2b980911ac632bc6e58a6503fa01344bf807a832f165c2ca81bf03b20abc63283870ac229940a681fd007601346a2804f032e27fc07880d50b1613c40e481b883b322a40fd83fb007d06fe0df812b070e165c0fe8079001a346c12181c5039906fe0ec8597037e04ac2cb859505520b9c0edc23f001907662cb81fd0226075e0cb8a6482af15cc0ab800c83ab06f4532407b81aa01ea0e8c39d073210620e4c1c91259065e01d838718c216240cb41cf927e246c1388910839b285453241c98a16127c4b6416d870e16140b6415f82be2c320e3c2e91352271c34589a6838b182475841c3870e329426641c1824a0e1c6a2804f0b123a220dfc79914c906f60278d3483732c6424a8915121e245c136890c836f2c4c19f8b08828b266c0a2899d04de267a0d8c93f04f224aa0d4c06d0049066e3308574832f00ec5ec83f50669062657b833f160105ee2478ec882f335246b1417795c60644584417580c22c020b6c473066905a61e9846080ef017c03b40eb81d601320b3c37702cb120c3af416387e61eba01ec03d1702300a01ec0610079047608e859703f904762cb811d15ce061c57d411d825615542b080cb02b6165c0a6816306e2029421584291c462ee408e41638b2604ac0ad859700c22c0419e85610196013c6e4814d06ea2bf40b18af7023a16545838dbb0e721c6c0588d3f010605520b1c15b0256158406585930b2e0576038814d82ba2812095c14d0b2e04aa0a6c59700c205320b0c665065904ae0958afa82bf018457a415d80c227ca0adc59714c9055e0488cae82ab0184540414d95be06345644143885a345a0a0ce3b003e1b5a086c0d5021904d606a8e628257065c0c38bb08247072c4d689e1135d01ee048807b0cd5045e01283a100d901c60218555071e353c69d8399005613941b7857500e202440ac82af022e0ed2090c0a5001e113a08bc117096e1414163813a823f02d4015836d079637d468884a71be6348c0538dfa81fb129407e411d873606640c38ae0823702d476340ab9a760f3c1de8d5b06de139405541158dfa100469d41078b9a00ac7008ecb0771020e0fb8de70106007c1d283010dad030e2ac80c282070d1c37e41018956369a07ec65d06cd03ee05a8e2681f329cc34d8b4e81ef0c946e340d18176033423c40c9894e0caa062cee11849030e218808e8183019c15640ad8b3e29ca03bc0771df502ae08a85748153181c3018546801f003c24e40a7801e0cc204dc00f013502960078aca812b003c4ef4093801e3552048c00f0c5d023e007836a804b003c0124071801e15d43178070809311c4024407780ee1ae2046c4251ce2051c0c086dd1159) (ReplayFast.packedGroup 6 0x1ae5318191031a04fc53084e500d5032e75a8a7718de01645388107015a108424182f3067a368c063c55314c5000e04d80ef1c5a026c07781250196000c1a080c68197026c077803b1d3a03bc09280031916000c06580d79d360f1422340cb800605ec1a08bd91c0a13cc1e980290b4235142108717034a01e633985808053017c55e4003887625fc10c8d6b1a8a1e6410980cd000600a403683d300f22a445a98167155101e64bf8d6b0f32033421d8219000600a46a2821300da0f4c1bc80cb01ae06941a08bd909e615f43bf875b00f2065457540d796a22a9c0b28a8e819710ec4bf80cb01d100a61e3808e80073af46b58799019a0b744bf8aa306f200a406b811d0a9604846c886470006110a090c43b05c233ea001c74f0006064c54a40d788763514109806d1a8a0d0405b8bd902260fb406b40299a8a0d040148bd8823b2bbc0c88b14822f0164083410d8c820432077c059020e0d0437e80ee821b168c2a641079e1229d2077c05914c6063453040eb8b421532073c05914e9032e6a28d6b0712010c2cf8dd5090e032a047c219016e3baa036c3890076010c70283350686375427584870b962edc047806d0616009206bc36f09b2220418740cb976e353a014c34100520f1c506831480270b6406a8a511aa602c406f80131ce9021e219871d1ae6021a03cc3770906118a035c43300f201ac6ac40c79c0a0e2401d83e707c603aa05ccd9b035e37c204dc09b159a063457140ab801a0296592819515c5026e02f8059156a2b8c04d859f032a2c9204dc12513f629a46cd8b270aa62c8c0ca8b250b422ca4246809b163600fc1798e8113861cdc5908723064236aa04dc97f1ad600ec1c48b21154619cc2bf4095867a270a045c36d029d021619c8e1e80eb108c0318d27132a11140398075058608bc38386cf1ba501f6303833280f736e4616808480f3035c12b80c680e30d046a2849311022f62034c389007619cc1bb84890e6e01445578733034a13cc3d184670669014e02f8a5e80a30e2401d848906fe19cc39e8737155e137439984f318b20cd41a58168809b0cdc7398152802f129c00b404980b22752022c0b5028100362c9800c80430f7c010403d86b60122010c38d0115006e49780aa802f0d1418b401585e233a2008c3430621003e04d80ee801b16542b0811d0022014400a800d0cca165c026400d8256158408e801100a200540ad8043004215bc00d8597071e15542b9800d014a003c03d8159055e005c03e842f00f100860088561023a014400a815b0ade04ac00d8597071e010c2aa8573014a068c010800d801a0a040ab401b8036056c09585970ac20474008805102b9006e2cb801b0716014c2b0811d0022014400a812b0aaa00f4021804500d215cc061808f085e01c40ac82af00f601f42e78ecb0a0a32541638dcb18c101f6330804c80f70854112817c80f3173c7658505192a0b1c6e58ee680e30d244be8d1b03fa325477340458f0e3244006401b808a165c00d811d002200f41c7812b0b2e158408e801100a200542aa82af00e2370410a807a808b165c08e8011009a158408e801100a2005432886610b2e04ac0ad838f00363244029855506920abc6e0807b00f208541268dcb0ae602946308c951d96011200dc0530ac204740088051002a04ac2aa800d00fa086c4da801b0c9e199440b8107042a0b2200dc59703fa04ac2b0811d0022014400a807d0436006c37e8d3b0ae6056c1c780a501220e6421c81150812043203ec15b00a604ac1c7811d002200343c38d1b06922cc44be8c9518c1014e2b0811d002201442b7801480a3032c52540158b2a00542aa805302b615d4008812b023a0142029c07d002a0e2c095855502b6025412385970ae2005c03d80e100a502560ad835300fa005409585970ae2003468d823f01ce0bb407084a100a634b2045c0e11b3101f62ca8015002204ac0ad807d0692165c69d8115081236cc0fe407d8b2e07f4045807d02b600540708597055e0e2c2aa8e9708fe025403c82410b160d7a04ac12b1b9636aa045c01502b601f42cb812b0716004408e800d1a361e1c6308c9512fa01a2043c4a11a5901f6095801502b6004408e857100a3280409040158b2a0052026c04d15ea061c5eb404d833206445e640458b9e0e741cc841a802b004402283490aaa00541b78574808b00542cb80450256004408e807d00790116022804d025600540088597023a00f42aa835d00a2091c0ed405180a201ec17681bd0c0e25f45264053855618141c7858b00a60d7c1238d1a808b04ac00a8597008a299403ec04f071e162c6308dcb19de346a022c0110b2e04ac01f8015008a0d742aa85750256004408e8d0700f207c468d803d029a07f42de81bc80f3090403d404d8f0e04ac00a80110b2e0474026803d071e013c4548d6f0a5101a60ba8c26809b04ac2aa80150022165c08e803d071e1e1c043800d0c3601ea01fc3370dfa025a00cc941003226a44d240158b2e04ac27184d30ae200fc00a812b0022139404b8349023a00f40a681fd071e01440de8edd05ae073c0af40158b2e004408e8555007a05340528d49002900fe2b8811d0022165c09584e5012e0d2427184d30aaa00f40a681fd071e02946e48d49037a005401f80458362057a01fc1f1050900664dd89b90d0e26da00ac38f1186)))) (q (q (ReplayFast.packedGroup 6 0x347200eca651b5600e4017800105fa25fc3698af9006e03841c689f3024a128c1698e15016a055469f8d930e322a5c391808901c500464e283c30076329410c80df01660844062400980a21172002cd45071a3a84506878c800300140fe800900022bf4008838f001a2c0c6e4804f13e604940648c7c8023001457b800115fa004400e8d1f160500760088005160a07f40048af713e6000457e81250a96007457f802b15f20efc68684a70ace012c54b402b800a000457e8af7095a004200ec1fd0086109c1c680ed1d26371c15a86331caa022c33e4011800a07f457b800115fa2b240088b03077e129c0f38874802300140cf8ac880132994002c001000a2c7c092800901562c6c008809716460164534805f156a0dd417989fb164e13d457185530d362c8425380f3153610944d18da30e4a1df461940118b3e0292004c00500022c7c0928cf11c52086405b84a71c4e05da002c001000a00240088077007a032a008c00500ee00140008009003a00445ae8d1f00562b6a008c001000a00740048011024a00d401f80531a3e05846be405380d60bcc34d8aef16a22d5c547855309ea34340468aa6807f167c092869b15de2d4401f8a8f1a1a154c5538425028e268c36e877d115a168c0c08c5916bd00fe092806a806b2b94599819102c22c2a00ec009003a158451980fd0b490076004819f1dee3c12008c93d1e16039c68f805914c205840ce813e80130024006806d169100265a58b2d06ea0bcc504812500b2017c5378abb00da2d2457485530b3e2d1c19e800700262a8434d8b45084a368c2d08cfa800f2ba40c88b0e800b000409280051c5a24f4006807d06da016453a83411b0e0efc2498171000e00745b44005824a000403e80590012001402980430712329401f4005800a0026008893d00e20e241a08d87000e00d41df832f00120db4053831e80230d040b8801100e20c32008cd87000e0db41df8493068200740088a750342299a03ec06d16922ba40c6820915a501b60ca8ae8807b1edc003804f0b320efc2538e0118922efc6e487a906da06bc1c780431b8e16442cd803c80d7047c4e2405d87da3812025c37b0ef100fe6c3834109260efc19784e1158100461a18bd909fe0e240218ca50022371c702836d0abe024420f4005877e361c1a08493094e0cbc00240358c1201f200ec4a7003a0ca469189c080371a0c4de865b0511001626884e1077e0dbc00e8dbd1b1100060008005001a3bc2002c0011de2000457b8a65160a07f401a838d1b5625fc0708e93029600bc57c82f3007e2a5c211801b02aa018c56f81470dba060c002401b93e62b7c0c8818d15ea006c564403f855a1c7201ac00115ee2994582837915fe120c2108035152e00fc57c82f315be36143a7818d08822b241d28d3a807f120c0fe843b1a8a1e6406680db1ae2055462d806c806b108424181fd01aa1e6457c82f315be268c6c287390e9e03a422087551601000e74980c10e39000604d800300d60494077800100ee00346cb803314162d440cf8d9b15a900ce2cc838f001a0bcc0dd80b91b36152404a8a0e800303bc0358001013e322a000c0ef00d60494025805d00022aa40198b5d032a2bc2019c42306ea10ec0158adb0b3e00fc69d85a1074a1a6c67d820280570634578400180d60494000869b1546048c0dd802b00660d1c0b784df1e3624cc0548ea1062606b41a78d3480670bcc019833d15da06545ab4033890605ac6d089c2800301ac092869b06ea0bcc0358047024a2a8c000859f01f20cf457585531b461684759400195460b642cf80010dfa34ec08a84090225000624182f30002361439b80e9031a2b5a000c48306ea0bcc4f489e5152a2bb456384f5067a03a46d187390e7a1cdc2a785510ea21b6435e87230b423afc3858d5d15e614b42e98001006600d41ea860d0b6602ec70e8d2a80bb049402e8a1700250176092805d0e820494090812395d606545a8412181aa0b6408782f3024236143a780130956284c6148a1a824327ac009405d81aa0b6408784810e820bcc0098a0b13d6361439b859f01d2283a025c0ef00d60494025805d162e048434d8b1082430dd4570855305e62a64211834d18ba268c39c8483088203a41d28b1309b20a3c0c78b1480bb0174519811c80bb1a6c21d8d4d0dfa34ec638840908020404085811319f6097402e85c8822f0644563404b9466012a086c0d509ae327c09a404b80962c541b789f70dfa35f2025c04b020f0644577404b80d603546a686fd09ca34ec63884090802044402e8d9f1b96074c02540ef81de0416006810681df01ac0928eb501de2a74082810796660654572410588462b94082859f007e34ec2d083a5166e12341014105831a2b3a077c0d100ee280400940d196160644572406b80d6032e006811680d73ad40358a77019631bc02c8a5d14ea03bc240848d0726120c2a68a7101a2168c53940d185e6108c2a5834d0db604143be872509ea1c9c6ae857b00020f4c33880d081df0bcc6f2874f0e6e01640748ebf021a29ca065ceb518de016452e859f14e6032c21189cf13a60bcc27a833d01d2368c10187390e6e153c2a88553074a1d4436c87231a763afc385831d14c217740008397033a1cc405d8d2b0e0e0b0a065c48d01d501ae092893d019601640838059009201aa074c33d1d5d) (q (ReplayFast.packedGroup 6 0x660008b38802f00045a1401380022ae2008c00115f5003e0008ad08013000453640078dae14cc7124005894e31b41e180b5138a009c676808102161e8400f82a9001d0006000800500ed000e06a8002800b0184009400180c2004c00e8001000a035c49e800d00be00a46458d45034a168456280090b3e3b02002c013000e007400081250022005c00683e3070a0bf449e8043194a00ec6f18d8b00320cd409c8d45006e1e0c6ea80050b9600b40d44019801a0f8c1c28ca50076362c03283351a8a1e0c6ea82d503e617147258282802f3a6449e4013802e001c00e82d90002049400984a70032012419c8c6d022602dc5c482d90226028408780d501ca284c5478aa71a6e3b644bd4019894e0b6417e800d1b620dc43328c2b0b4236040f38ebb08a2006c1d281e91d2e167c25c809706921e1c18280190e3e2a4c55586c71c7d004e009802b004a008c009800d14ee0bc402c8a6f14e2031c4e14023802600f4250801305b201646358da900a1004e34d80130046012402083390906108434d80af05b20394017803316ba02d40848101019a2d7c3d58e808027004c012c59f1d85004e00685a10d3600e402580250026285c50489d9010a286a012c00d05b2006c67d82fd009e00942cf8349007e2d143398940807f02bc1ca803f0e6d012e5968b35150e387c59b403f80d600fc5e48a7e8073003434d80af05b20bf417880b518d6006c528810902021204066804b009a00e45a58b610b3e0d2449589410d1601ea01cc2f1072a1ce439b871b0e661e240298ad31d0e00e2029caa31386154c232867315e50136006869b168a2d4c5518da30aa62baa025c00d165e2cdc59a859f0ce60d244a0404981ca2cca019c0e5151e2ff4599402f8066041200bc007003a00040928016804b2d345558d931525005e026833f004a129c71380b70432012412f801700550096026839307220cfc17e8025005e00aa012c33705b2010c4bf8d6b007635143cc8219009638145ec81ab019a02dc1e9809900a605cc30f84ff04a20464016802480a712cc5a38a8d0ebe2a92026c053009a129c71380b704322e22026c05317120b646b5804b01ca0132029c05306e2199475d84a71dea389c22884091bde0d6c74b83271a8d014e00680531ad629dc06c85a10a9a2fdc67d8eaf0e721c6c6a08e650236027470f83a280a70b6402e806900a6003453b80b50b422fdc67d8eaf0e721c6c6a080831cc901a600682d91a8a012c0d285a1009e33ec034806b168a00245a6406b95462fa2034ca8b00122a4a02ec2d912fe1284635805380b201465378a5d1b26296a027caa91696364c548404d954e2d246c98a8e8097086416c8c6b01fe017404740398b3e2d1a003c00700be3832008c77b1d35001e00e8001000e004401c84c1171100e61b88979027e0dc44bc8038808303945a8401180960074000801106460bf4020859f036d01060068b1716222a641788ae10aa63ba439b85a108ba2c62008c04b000e0074000812500220cfc072804c802300e4072819d022e041c020801103222a52020c00d1d7900462cf800d05fa004425385a103222bac53f8af3084a1224339845d0e7201a436c8349115a09ac02040118b3e0034013801102fe0d2449d81911d5a13d4572404d820e167c0c88aec8097012c00e81250d3604fa025c01d024a1a6c01c403d867231ba01ac719188100ae07280e6800f001c000801d01ca0472011c0e51691001e0038001024a00740158339004604fc000801d024a001c01583390072008e6b580d0800f0004092801d0096001c015803d15460ce419b800d05e2008c58b8b1116162b841bc84831c66154c22a875880470ce400682f1006a2a8c19b837901a235145ec8e050726069427983d30e0216842a9802300f22baa025c001024a0074015869b007b0cfc017c059015900ae01e802b074604fc02c8a71005e03aa015c03d0056001c0868d6b001a01340258b1115062ff4585404d96a63bfc03f404b9ad6168401f8191005e2bca01fcb2f151602145aa403d8056021c09f803980b23282017c64500f500ae003802b005e2c440068b1705e22b842a989c2805f00ac006802f006b0644578402f95460de42d08cfb1c5e008a015c0590d3633fa011c19115e500760fe8ef300020034532804d001a0074532802315fe2c1400089f113da0bc40158b07091219cc22e85ad0e721cdc289871b06060c141d285e1094e3b6c0f38a9715ea1094774819d1b860e5c397402b801a0074532802315fe0dc40008659095239f454b8ea702aa00ac57a8df71bba0e94050897a8057018c0068b0500020bc405f8ade804736ac0768e930072343a00ec00d160a000457e8a65003a2bfc241842100462c1c339802b066e054c5ec8e051a8a13cc1e981a50b0100ae57e800d160a000417889c30aa62b7a011c00105fa008c2ce818880472bf40068b05003a2bfc210848314ca00040118be902a9008e0068b05095601bc05a802b004636bc54b40238956120c0068b0501e200044f889ed05fa0bc40ff83a9074e270c2a785510d8a1b2c0518023119d00ae210848306f200044f889ed05e21e6406680d5152e07fc1d483a71d5e270c03d87390e6e153c2a985510db21ccc39887b508ca1c1c139829c803b29941bc800105fa25fc07086d3003a2c1c70f8a810942) (ReplayFast.packedGroup 5 0xdf400a83370046018c21183ab00de002407084a1006e04947498067007e014c4fa801d0142051c3648072807f02dc085403b800a25fc00440238056006c04b837d0029001e002801900120124015801f005a004c00381fd001a01446f183371a7e1c6438f8c530d8e317401f8e990049001e0028009003e00b41c6800d005200740fe805107c600ec6f183350272013c01980070099007e0248019009600a400e81910066015c1d2801f002206140078e17157d007e00b800500560bc4006802706fe10842a9872b0efa0d343ad8009003e167c0668e0f00461e6427a801a80af00ac0068027032200cc5e4874f0e3234a418380130972011400784c3030a008c2cf801080970034013801908420124015801d17921d3c7718187090a004400bc5a1002d012602b8049005e007402d8049005e0034025802d004e006400e859f0046108400d89a309ea16843be8e0f002d016e1a086fd009901560c8803280970014092800900961ddc02a80578022061c00e40558d360142025c01d001a0654017404786ca155c2ac856b19c100f625383288073172c2dc84d31b29005669f871f18ba1b1c38c8c5307560acc3a980150aa601d2005c1f7199605040618e22800b002c655801d000a015c0c88055002200cc0258012803f10846f04005803e0e0c2bb800b008e00b401480570022015449e8005016a0064210803904ce0b647138ddd021212046fe8017019a19cc23287590db200f408d805c809b0634007403d804a02f449888cd046a0a44649400b801610fa018c3e108523c62005c035001600ac02e800d004e1bf4081833706820074011801b034e154c018843c8073013c0194035809200ba00fc04d004d002e63b80e5005e002c0238c77006a2fdc01c8d3f0e321c8c718838305e2006c00f86ff0aa6007201ac05f05fa025c005801f004600e41c182f1003a069c2a987010dfe145c01a401f8846108401280d90059002e092806f006e00642538371003a01846c0805b028600cc005801f007a062c789403d9a8e00f2030c039003a154c178804f004a00cc0698c2b0059017e2cf8c7680bb003c02cc18d0039014e2508229016203741f2841d082e044423c861907a2171c09e403985fa00e40134051804e027c00d404f83220072026c00d17320654728404b894203ea01cc00d00ae004401c843e8093065400e4041977209145c34021885e008201fc3ab01e900f609b8d3d027500e601780e5005500060008eaa806f0004502403380022c32017c001167d00b60008b3a8057000458e402980022a22013c001168100960008a9e8047000459e401d80022b9a00dc0011655))) (q (ReplayFast.packedGroup 3 0xe40028051071200a400387210e3213746298d45001237543c68000800f000c0278033024a00dc01c80050712010c00384b909c60c141838093066e0e940184007809e00cc0018125006e00e4006802706e219945dc80470ab212641e0802d1cf2001c0124009800a0034013801d0aa6351474c81a5005a316400b4005800a0022003c67306fe122c067400380060124017802b0ef63bca001c005006e0024092801f005a0e34003869b004200440018029016a007402781850066003c00585710089000e002801f005a00240068125000e1a6c00a800300490056002800d004e01240158019003e00b4003803b0036) (q (ReplayFast.packedGroup 2 0x400e805500060dc401b812500b2003c01c803c8003004c01a80f103fa0174002800d01e201441c4804f0066000c3328043006e04940008d3b1b4a03da000c04f0066000c0928037000a010c00680f100a20e240038001002d001e01c804104aa138c04940018006013c019859f001a03c40158125006e) (ReplayFast.packedGroup 0 0x6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21312 : (runProg 6 (evenMask 217) (s21312,get4 s21312 0) p21312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h22 h68 h78 h85 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u2 := (R u22 (R u8 (R u6 Z259 6) 8) 22)
  have u14 := (R u22 (R u8 (R u6 Z261 6) 8) 22)
  have u38 := (R u22 (R u8 (R u6 Z263 6) 8) 22)
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s21312 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4188 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1356,(R (R Z5996 u4 4) u68 68),Z1356,Z1356⟩,⟨(R u108 Z2260 108),(R Z7644 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z507 u78 78),Z4570,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1539,(R (R Z6752 u4 4) u68 68),Z1539,Z1539⟩,Z2435,Z3262⟩,⟨⟨(R u8 Z797 8),(R (R Z5108 u14 14) u78 78),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1733 u38 38),(R (R Z6825 u4 4) u68 68),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2624,Z3578⟩,⟨⟨(R u22 Z1044 22),Z5379,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u37 Z1973 37),(R Z7137 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2831 u56 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1389 91),Z6194,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z7763,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3100⟩,⟨⟨Z565,Z4644,Z565,Z565⟩,⟨(R u27 Z1571 27),(R (R Z6773 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2468 108),Z3293⟩,⟨⟨Z898,(R (R Z5132 u14 14) u78 78),Z898,Z898⟩,⟨Z1788,(R (R Z6843 u4 4) u68 68),Z1788,Z1788⟩,Z2661,Z3639⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),Z5710,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u121 Z2109 121),(R Z7418 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u120 Z2900 120),Z3866⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4432,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z1422 91),(R Z6538 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2351 u14 14) u38 38),Z3172⟩,⟨⟨Z656,Z4708,Z656,Z656⟩,⟨Z1629,(R (R Z6790 u4 4) u68 68),Z1629,Z1629⟩,Z2553,Z3337⟩,⟨⟨(R u27 Z941 27),(R (R Z5156 u14 14) u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u120 Z2690 120),Z3708⟩,⟨⟨(R u22 Z1203 22),Z5780,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u108 Z2155 108),Z7512,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2936 121),Z4084⟩⟩,⟨⟨⟨(R u8 (R u6 Z369 6) 8),Z4520,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1496,(R (R Z6734 u4 4) u68 68),Z1496,Z1496⟩,Z2403,Z3202⟩,⟨⟨Z759,(R (R Z5070 u14 14) u78 78),Z759,Z759⟩,⟨Z1651,(R (R (R Z6807 u4 4) u68 68) u85 85),Z1651,Z1651⟩,Z2584,Z3509⟩,⟨⟨(R Z1012 u4 4),(R (R Z5178 u14 14) u78 78),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1898 101),(R (R Z6883 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2753,Z3758⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5974 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),(R (R Z7589 u85 85) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2954 57),(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1365 27),(R (R Z6008 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),Z7673,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z511 u78 78),Z4588,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R (R Z6756 u4 4) u68 68) u104 104),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,Z2443,Z3267⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5113 u14 14) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1750,(R (R Z6829 u4 4) u68 68),Z1750,Z1750⟩,Z2641,Z3594⟩,⟨⟨(R u22 Z1099 22),Z5402,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u101 Z1997 101),(R Z7222 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u120 Z2839 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1393 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R Z7773 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4662,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1585 91),(R (R Z6777 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2477,(R u120 Z3298 120)⟩,⟨⟨Z918,(R (R Z5137 u14 14) u78 78),Z918,Z918⟩,⟨Z1801,(R (R Z6847 u4 4) u68 68),Z1801,Z1801⟩,(R Z2668 u56 56),Z3649⟩,⟨⟨Z1169,Z5736,Z1169,Z1169⟩,⟨Z2134,Z7440,Z2134,Z2134⟩,(R u120 (R Z2908 u104 104) 120),Z3875⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4452,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1426 91),Z6564,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2367,Z3180⟩,⟨⟨(R Z669 u78 78),Z4728,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1634,(R (R Z6794 u4 4) u68 68),Z1634,Z1634⟩,Z2565,Z3420⟩,⟨⟨(R u91 Z967 91),(R (R Z5162 u14 14) u78 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6871 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2700,Z3721⟩,⟨⟨(R u8 Z1209 8),Z5851,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2160,(R Z7567 u85 85),Z2160,Z2160⟩,(R u121 Z2941 121),Z4104⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4532,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R (R Z6738 u4 4) u68 68),Z1501,Z1501⟩,Z2412,Z3206⟩,⟨⟨Z771,(R (R Z5076 u14 14) u78 78),Z771,Z771⟩,⟨Z1655,(R (R (R Z6812 u4 4) u68 68) u85 85),Z1655,Z1655⟩,Z2588,Z3536⟩,⟨⟨Z1016,(R (R Z5184 u14 14) u78 78),Z1016,Z1016⟩,⟨(R u101 Z1903 101),Z7084,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 Z2780 120),Z3775⟩,⟨⟨Z1307,(R (R (R Z5979 u4 4) u68 68) u85 85),Z1307,Z1307⟩,⟨Z2207,(R (R Z7606 u85 85) u104 104),Z2207,Z2207⟩,(R u121 Z2974 121),(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1380 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z7694,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3074⟩,⟨⟨(R u27 Z531 27),Z4604,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1554 27),(R (R Z6762 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2451,Z3274⟩,⟨⟨(R Z828 u72 72),(R (R Z5117 u14 14) u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1760,(R (R Z6834 u4 4) u68 68),Z1760,Z1760⟩,Z2646,Z3616⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),Z5410,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u8 Z2018 8),Z7251,(R u8 Z2018 8),(R u8 Z2018 8)⟩,Z2858,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4384,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1398 27),(R Z6446 u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z7810 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z598 108),Z4670,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1592 91),(R (R Z6781 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2516 121),(R u120 Z3304 120)⟩,⟨⟨Z929,(R (R Z5147 u14 14) u78 78),Z929,Z929⟩,⟨Z1814,(R (R Z6852 u4 4) u68 68),Z1814,Z1814⟩,Z2675,Z3666⟩,⟨⟨Z1193,Z5752,Z1193,Z1193⟩,⟨(R Z2143 u44 44),(R (R Z7493 u85 85) u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2916 57),Z3882⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4476,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1446,(R Z6616 u104 104),Z1446,Z1446⟩,(R Z2379 u78 78),Z3193⟩,⟨⟨Z729,(R (R Z5057 u14 14) u78 78),Z729,Z729⟩,⟨Z1641,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1641,Z1641⟩,Z2573,Z3436⟩,⟨⟨(R u91 Z977 91),(R (R Z5169 u14 14) u78 78),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),(R (R Z6875 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2714 37),Z3743⟩,⟨⟨(R u8 Z1218 8),(R (R Z5958 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2168,(R Z7573 u85 85),Z2168,Z2168⟩,Z2946,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨Z475,Z4546,Z475,Z475⟩,⟨Z1507,(R (R Z6743 u4 4) u68 68),Z1507,Z1507⟩,Z2424,Z3211⟩,⟨⟨Z777,(R (R Z5081 u14 14) u78 78),Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2593,Z3564⟩,⟨⟨Z1030,(R (R Z5192 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u101 Z1939 101),Z7109,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u120 Z2791 120),Z3784⟩,⟨⟨Z1344,(R (R Z5983 u4 4) u68 68),Z1344,Z1344⟩,⟨(R u108 Z2252 108),(R Z7621 u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2978 121),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4276,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1384 91),(R (R Z6026 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),(R Z7733 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u91 Z554 91),Z4624,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1564 27),(R (R Z6768 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u108 Z2462 108),Z3283⟩,⟨⟨(R Z878 u85 85),(R (R Z5127 u14 14) u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,(R (R Z6838 u4 4) u68 68),Z1765,Z1765⟩,Z2651,Z3632⟩,⟨⟨(R u22 (R u6 Z1109 6) 22),Z5587,(R u22 (R u6 Z1109 6) 22),(R u22 (R u6 Z1109 6) 22)⟩,⟨(R u121 Z2096 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u120 Z2892 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4404,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1402 27),Z6480,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z7836,Z2325,Z2325⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z612 u68 68),Z4688,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1606,(R (R (R Z6785 u4 4) u68 68) u104 104),Z1606,Z1606⟩,Z2541,Z3309⟩,⟨⟨Z933,(R (R Z5151 u14 14) u78 78),Z933,Z933⟩,⟨Z1819,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1819,Z1819⟩,(R u120 Z2684 120),Z3690⟩,⟨⟨(R Z1197 u85 85),Z5772,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2148,(R Z7500 u85 85),Z2148,Z2148⟩,(R u121 Z2932 121),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z4504,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1477,Z6704,Z1477,Z1477⟩,Z2388,Z3198⟩,⟨⟨Z754,(R (R Z5065 u14 14) u78 78),Z754,Z754⟩,⟨Z1646,(R (R Z6803 u4 4) u68 68),Z1646,Z1646⟩,Z2579,Z3443⟩,⟨⟨Z985,(R (R Z5173 u14 14) u78 78),Z985,Z985⟩,⟨(R u101 Z1894 101),(R (R Z6879 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2734 101),Z3752⟩,⟨⟨(R u120 Z1245 120),(R (R Z5964 u4 4) u68 68),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2193 u44 44),(R Z7583 u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2950 57),(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z488,Z4556,Z488,Z488⟩,⟨(R u22 Z1515 22),(R (R Z6747 u4 4) u68 68),(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2431,Z3234⟩,⟨⟨(R u8 Z786 8),(R (R Z5086 u14 14) u78 78),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6820 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2618,Z3570⟩,⟨⟨(R Z1038 u68 68),Z5370,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1961 37),Z7128,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2824,Z3810⟩,⟨⟨Z1352,(R (R Z5990 u4 4) u68 68),Z1352,Z1352⟩,⟨(R u108 Z2256 108),(R Z7626 u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2982 121),(R (R Z4172 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1357,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1357,Z1357⟩,⟨(R u108 Z2261 108),(R Z7652 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z508 u78 78),Z4572,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6753 u4 4) u68 68),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,Z2437,Z3263⟩,⟨⟨Z809,(R (R Z5109 u14 14) u78 78),Z809,Z809⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z6826 u4 4) u68 68),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,Z2632,Z3579⟩,⟨⟨(R u22 Z1047 22),Z5387,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u37 Z1974 37),Z7158,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 Z2833 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1390 91),Z6336,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z7764,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3105⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4648,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1572 27),(R (R Z6774 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2471,Z3294⟩,⟨⟨(R u22 Z901 22),(R (R Z5133 u14 14) u78 78),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1798,(R (R Z6844 u4 4) u68 68),Z1798,Z1798⟩,Z2662,Z3642⟩,⟨⟨(R u22 Z1117 22),Z5712,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨Z2112,(R Z7419 u85 85),Z2112,Z2112⟩,(R u120 Z2903 120),Z3868⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4440,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1423 91),(R Z6540 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2353 u14 14) u38 38),Z3173⟩,⟨⟨(R Z665 u78 78),Z4722,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1630,(R (R Z6791 u4 4) u68 68),Z1630,Z1630⟩,Z2557,Z3339⟩,⟨⟨(R u27 Z945 27),(R (R Z5158 u14 14) u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1847,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1847,Z1847⟩,(R u120 Z2691 120),Z3715⟩,⟨⟨(R u22 (R u8 Z1204 8) 22),Z5781,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R u108 Z2156 108),Z7516,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2938 121),Z4088⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4524,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1498 u85 85),(R (R (R Z6735 u4 4) u68 68) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2404,Z3203⟩,⟨⟨Z765,(R (R Z5071 u14 14) u78 78),Z765,Z765⟩,⟨Z1652,(R (R (R Z6808 u4 4) u68 68) u85 85),Z1652,Z1652⟩,Z2585,Z3512⟩,⟨⟨(R Z1013 u4 4),(R (R Z5180 u14 14) u78 78),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1899 101),(R Z7069 u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u22 Z2760 22),Z3760⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5976 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2201 108),(R Z7593 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2955 57),(R (R Z4150 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4232,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1377 27),(R (R Z6012 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z7688,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3052⟩,⟨⟨Z512,Z4592,Z512,Z512⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6759 u4 4) u68 68),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2445,Z3268⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5114 u14 14) u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1751,(R (R Z6830 u4 4) u68 68),Z1751,Z1751⟩,Z2642,Z3596⟩,⟨⟨(R u22 Z1100 22),Z5403,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u101 Z1998 101),Z7228,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u120 Z2841 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1395 27),(R Z6430 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z7774 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4664,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1586 91),(R (R Z6778 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2480 108),(R u120 Z3299 120)⟩,⟨⟨Z923,(R (R Z5138 u14 14) u78 78),Z923,Z923⟩,⟨Z1811,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1811,Z1811⟩,(R Z2670 u56 56),Z3661⟩,⟨⟨Z1180,Z5737,Z1180,Z1180⟩,⟨Z2135,(R Z7489 u85 85),Z2135,Z2135⟩,(R u120 (R Z2909 u104 104) 120),Z3879⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4460,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1427 91),(R Z6570 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2376,Z3183⟩,⟨⟨Z670,Z4732,Z670,Z670⟩,⟨Z1635,(R (R Z6795 u4 4) u68 68),Z1635,Z1635⟩,Z2566,Z3432⟩,⟨⟨(R u91 Z970 91),(R (R Z5163 u14 14) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),(R (R Z6872 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u37 Z2703 37),Z3722⟩,⟨⟨(R u22 Z1212 22),Z5852,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2161,(R Z7568 u85 85),Z2161,Z2161⟩,(R u121 Z2942 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4536,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u22 Z1502 22),(R (R Z6739 u4 4) u68 68),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2414,Z3207⟩,⟨⟨Z773,(R (R Z5078 u14 14) u78 78),Z773,Z773⟩,⟨Z1656,(R (R (R Z6813 u4 4) u68 68) u85 85),Z1656,Z1656⟩,Z2590,Z3539⟩,⟨⟨Z1019,(R (R Z5185 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u101 Z1904 101),(R Z7102 u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u120 Z2781 120),Z3776⟩,⟨⟨Z1329,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1329,Z1329⟩,⟨Z2222,(R (R Z7607 u85 85) u104 104),Z2222,Z2222⟩,(R u121 Z2975 121),(R (R Z4158 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1381 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),Z7695,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z541 91),Z4612,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1558 27),(R (R Z6763 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2458 u44 44),Z3276⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5120 u14 14) u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1761,(R (R Z6835 u4 4) u68 68),Z1761,Z1761⟩,Z2647,Z3618⟩,⟨⟨(R u22 Z1104 22),Z5411,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u8 Z2029 8),Z7278,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u120 Z2886 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4388,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1399 27),(R Z6448 u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z7812 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z603,Z4672,Z603,Z603⟩,⟨(R u91 Z1596 91),(R (R Z6782 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2525 121),(R u120 Z3305 120)⟩,⟨⟨(R Z930 u86 86),(R (R Z5148 u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1815,(R (R Z6853 u4 4) u68 68),Z1815,Z1815⟩,Z2677,Z3668⟩,⟨⟨Z1194,Z5759,Z1194,Z1194⟩,⟨(R u108 Z2144 108),(R Z7495 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2929 57),Z3885⟩⟩,⟨⟨⟨Z352,Z4480,Z352,Z352⟩,⟨Z1455,(R Z6618 u104 104),Z1455,Z1455⟩,(R Z2380 u78 78),Z3194⟩,⟨⟨Z739,(R (R Z5061 u14 14) u78 78),Z739,Z739⟩,⟨Z1642,(R (R Z6800 u4 4) u68 68),Z1642,Z1642⟩,Z2574,Z3437⟩,⟨⟨(R u91 Z979 91),(R (R Z5170 u14 14) u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),(R (R Z6876 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2716 37),Z3746⟩,⟨⟨Z1232,(R (R Z5959 u4 4) u68 68),Z1232,Z1232⟩,⟨Z2170,(R Z7575 u85 85),Z2170,Z2170⟩,(R u57 Z2947 57),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u14 14),Z4548,(R (R Z481 u2 2) u14 14),(R (R Z481 u2 2) u14 14)⟩,⟨(R u22 Z1509 22),(R (R Z6744 u4 4) u68 68),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2427,Z3219⟩,⟨⟨Z783,(R (R Z5082 u14 14) u78 78),Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2594,Z3566⟩,⟨⟨Z1033,Z5337,Z1033,Z1033⟩,⟨(R (R Z1957 u70 70) u104 104),Z7112,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u120 Z2793 120),Z3786⟩,⟨⟨Z1345,(R (R Z5984 u4 4) u68 68),Z1345,Z1345⟩,⟨(R u108 Z2253 108),(R Z7623 u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2979 121),(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4280,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1385 91),(R (R Z6028 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),(R Z7744 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z555 91),Z4628,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1565 27),(R (R Z6769 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2464,(R Z3288 u56 56)⟩,⟨⟨Z883,(R (R Z5128 u14 14) u78 78),Z883,Z883⟩,⟨Z1773,(R (R Z6839 u4 4) u68 68),Z1773,Z1773⟩,Z2655,Z3633⟩,⟨⟨(R u22 (R u6 Z1111 6) 22),Z5596,(R u22 (R u6 Z1111 6) 22),(R u22 (R u6 Z1111 6) 22)⟩,⟨(R u121 Z2100 121),(R Z7330 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u120 Z2894 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1403 27),Z6496,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z7847,Z2329,Z2329⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4692,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1621,(R (R Z6787 u4 4) u68 68),Z1621,Z1621⟩,Z2544,(R u120 Z3310 120)⟩,⟨⟨(R Z934 u86 86),(R (R Z5152 u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1821,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1821,Z1821⟩,(R u120 Z2685 120),Z3691⟩,⟨⟨(R Z1198 u85 85),Z5773,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,Z7502,Z2150,Z2150⟩,(R u121 Z2933 121),Z4060⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4508,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1483,(R (R Z6731 u4 4) u68 68),Z1483,Z1483⟩,Z2389,Z3199⟩,⟨⟨Z755,(R (R Z5066 u14 14) u78 78),Z755,Z755⟩,⟨Z1648,(R (R Z6804 u4 4) u68 68),Z1648,Z1648⟩,Z2580,Z3446⟩,⟨⟨Z989,(R (R Z5175 u14 14) u78 78),Z989,Z989⟩,⟨(R u101 Z1895 101),(R (R Z6880 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2738 101),Z3754⟩,⟨⟨(R (R Z1248 u72 72) u86 86),(R (R Z5966 u4 4) u68 68),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2194 u44 44),(R Z7584 u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2951 57),(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z499,Z4560,Z499,Z499⟩,⟨(R u22 Z1518 22),(R (R Z6749 u4 4) u68 68),(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2432,Z3258⟩,⟨⟨(R u8 Z794 8),(R (R Z5087 u14 14) u78 78),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2619,Z3572⟩,⟨⟨(R Z1039 u68 68),Z5372,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1969 37),(R Z7129 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2827 u56 56),Z3813⟩,⟨⟨Z1353,(R (R Z5992 u4 4) u68 68),Z1353,Z1353⟩,⟨(R u108 Z2257 108),(R Z7627 u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4178 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4216,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z1363 27),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),(R Z7661 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z509,Z4580,Z509,Z509⟩,⟨(R Z1548 u86 86),(R (R Z6754 u4 4) u68 68),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2438,Z3264⟩,⟨⟨Z813,(R (R Z5110 u14 14) u78 78),Z813,Z813⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z6827 u4 4) u68 68),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,Z2633,Z3589⟩,⟨⟨(R u22 Z1096 22),Z5400,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u101 Z1995 101),Z7162,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u120 Z2837 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4296,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1391 91),Z6340,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z7771 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z588 u44 44),Z4652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1580 91),(R (R Z6775 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2473 108),(R u120 Z3295 120)⟩,⟨⟨Z911,(R (R Z5135 u14 14) u78 78),Z911,Z911⟩,⟨Z1799,(R (R Z6845 u4 4) u68 68),Z1799,Z1799⟩,Z2663,Z3644⟩,⟨⟨Z1148,Z5714,Z1148,Z1148⟩,⟨Z2117,(R Z7420 u85 85),Z2117,Z2117⟩,(R u120 (R Z2906 u104 104) 120),Z3873⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4444,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1424 91),Z6552,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2354 u14 14) u38 38),Z3174⟩,⟨⟨(R Z666 u78 78),Z4724,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1631,(R (R Z6792 u4 4) u68 68),Z1631,Z1631⟩,Z2562,Z3341⟩,⟨⟨(R u27 Z954 27),(R (R Z5159 u14 14) u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1852 108),(R (R Z6869 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u120 Z2692 120),Z3716⟩,⟨⟨Z1206,Z5782,Z1206,Z1206⟩,⟨(R u108 Z2157 108),Z7518,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2939 121),Z4096⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4526,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1499 u85 85),(R (R Z6736 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2406,Z3204⟩,⟨⟨Z768,(R (R Z5072 u14 14) u78 78),Z768,Z768⟩,⟨Z1653,(R (R (R Z6809 u4 4) u68 68) u85 85),Z1653,Z1653⟩,Z2586,Z3515⟩,⟨⟨(R Z1014 u4 4),(R (R Z5181 u14 14) u78 78),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1901 101),Z7071,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u22 Z2771 22),Z3762⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z5977 u4 4) u68 68) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2203 108),(R Z7594 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2956 57),(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1378 91),(R (R Z6014 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z7691,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3070⟩,⟨⟨(R u27 Z518 27),Z4596,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z6760 u4 4) u68 68),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,Z2449,Z3270⟩,⟨⟨(R Z826 u78 78),(R (R Z5115 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1752,(R (R (R Z6831 u4 4) u68 68) u104 104),Z1752,Z1752⟩,Z2644,Z3613⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),Z5405,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u101 Z1999 101),Z7238,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2845,Z3839⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4372,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u27 Z1396 27),(R Z6432 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z7789,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z592,Z4666,Z592,Z592⟩,⟨(R u91 Z1590 91),(R (R Z6779 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2485 u104 104),(R u120 Z3301 120)⟩,⟨⟨Z924,(R (R Z5141 u14 14) u78 78),Z924,Z924⟩,⟨Z1812,(R (R Z6850 u4 4) u68 68),Z1812,Z1812⟩,(R Z2672 u56 56),Z3663⟩,⟨⟨Z1182,Z5750,Z1182,Z1182⟩,⟨(R Z2140 u44 44),(R Z7490 u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u120 (R Z2910 u104 104) 120),Z3880⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4464,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1428 91),Z6588,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2377 u78 78),Z3187⟩,⟨⟨Z724,(R (R Z4920 u14 14) u78 78),Z724,Z724⟩,⟨Z1636,(R (R Z6796 u4 4) u68 68),Z1636,Z1636⟩,Z2568,Z3433⟩,⟨⟨(R u91 Z971 91),(R (R Z5164 u14 14) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6873 u4 4) u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u37 Z2710 37),Z3724⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),Z5854,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2162,(R Z7569 u85 85),Z2162,Z2162⟩,(R u121 Z2943 121),Z4116⟩⟩,⟨⟨⟨Z455,Z4542,Z455,Z455⟩,⟨Z1504,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1504,Z1504⟩,Z2415,Z3208⟩,⟨⟨Z775,(R (R Z5079 u14 14) u78 78),Z775,Z775⟩,⟨Z1657,(R (R (R Z6814 u4 4) u68 68) u85 85),Z1657,Z1657⟩,Z2591,Z3540⟩,⟨⟨Z1026,(R (R Z5190 u14 14) u78 78),Z1026,Z1026⟩,⟨(R u101 Z1936 101),(R Z7103 u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2784,Z3778⟩,⟨⟨Z1330,(R (R Z5981 u4 4) u68 68),Z1330,Z1330⟩,⟨(R u108 Z2250 108),(R (R Z7610 u85 85) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2976 121),(R (R Z4160 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1382 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),Z7696,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u91 Z544 91),Z4616,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1559 27),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2460 u44 44),Z3277⟩,⟨⟨(R u65 Z859 65),(R (R Z5124 u14 14) u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1762,(R (R Z6836 u4 4) u68 68),Z1762,Z1762⟩,Z2649,Z3619⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),Z5415,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7287,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u120 Z2887 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4396,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1400 27),Z6456,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R Z7816 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z604 108),Z4676,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1597 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2529 121),Z3306⟩,⟨⟨(R Z931 u86 86),(R (R Z5149 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1817,(R (R Z6854 u4 4) u68 68),Z1817,Z1817⟩,(R u120 Z2678 120),Z3670⟩,⟨⟨(R Z1195 u85 85),Z5769,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2145 108),(R Z7497 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2930 121),Z3886⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z4488,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨Z1469,Z6692,Z1469,Z1469⟩,(R Z2381 u78 78),Z3196⟩,⟨⟨Z752,(R (R Z5063 u14 14) u78 78),Z752,Z752⟩,⟨Z1643,(R (R Z6801 u4 4) u68 68),Z1643,Z1643⟩,Z2577,Z3439⟩,⟨⟨(R u91 Z980 91),(R (R Z5171 u14 14) u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),(R (R Z6877 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u101 Z2729 101),Z3747⟩,⟨⟨(R u120 Z1234 120),(R (R Z5960 u4 4) u68 68),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2181,(R Z7578 u85 85),Z2181,Z2181⟩,(R u57 Z2948 57),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u14 14),Z4550,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,⟨(R u22 Z1511 22),(R (R Z6745 u4 4) u68 68),(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2429,Z3221⟩,⟨⟨Z784,(R (R Z5083 u14 14) u78 78),Z784,Z784⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6818 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2600,Z3568⟩,⟨⟨(R Z1036 u68 68),Z5360,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1959 37),Z7118,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2804 u86 86),Z3792⟩,⟨⟨Z1347,(R (R Z5986 u4 4) u68 68),Z1347,Z1347⟩,⟨(R u108 Z2254 108),(R Z7624 u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2980 121),(R (R Z4168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1387 91),Z6124,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R Z7746 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u91 Z557 91),Z4632,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1566 27),(R (R Z6770 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2465,Z3291⟩,⟨⟨(R u22 Z894 22),(R (R Z5129 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1786,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1786,Z1786⟩,Z2656,Z3635⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),Z5606,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u121 Z2102 121),(R Z7398 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u120 Z2896 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4416,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1404 27),Z6520,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z7850,Z2341,Z2341⟩,Z3155⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4700,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1626,(R (R Z6788 u4 4) u68 68),Z1626,Z1626⟩,Z2547,Z3326⟩,⟨⟨(R Z935 u86 86),(R (R Z5154 u14 14) u78 78),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1824,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1824,Z1824⟩,(R u120 Z2686 120),Z3694⟩,⟨⟨Z1201,Z5774,Z1201,Z1201⟩,⟨Z2152,Z7506,Z2152,Z2152⟩,(R u121 Z2934 121),Z4072⟩⟩,⟨⟨⟨(R u8 (R u6 Z367 6) 8),Z4512,(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨(R Z1494 u85 85),(R (R Z6732 u4 4) u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2392,Z3200⟩,⟨⟨Z757,(R (R Z5067 u14 14) u78 78),Z757,Z757⟩,⟨Z1649,(R (R Z6805 u4 4) u68 68),Z1649,Z1649⟩,Z2581,Z3449⟩,⟨⟨(R Z1010 u4 4),(R (R Z5176 u14 14) u78 78),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1896 101),(R (R Z6881 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2740 101),Z3756⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5970 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2195 u44 44),(R Z7585 u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2952 57),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨Z501,Z4564,Z501,Z501⟩,⟨Z1527,(R (R Z6750 u4 4) u68 68),Z1527,Z1527⟩,Z2433,Z3259⟩,⟨⟨(R u8 Z795 8),(R (R Z5103 u14 14) u78 78),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1712,(R (R Z6823 u4 4) u68 68),Z1712,Z1712⟩,Z2621,Z3574⟩,⟨⟨(R Z1040 u68 68),Z5376,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1970 37),Z7133,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2829 u56 56),Z3820⟩,⟨⟨Z1354,(R (R Z5993 u4 4) u68 68),Z1354,Z1354⟩,⟨(R u108 Z2258 108),Z7633,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4180 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4220,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1364 27),(R (R Z6006 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2263 108),(R Z7662 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z510 u78 78),Z4584,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1549 u78 78),(R (R Z6755 u4 4) u68 68),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2439,Z3265⟩,⟨⟨Z822,(R (R Z5112 u14 14) u78 78),Z822,Z822⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6828 u4 4) u68 68),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,Z2639,Z3593⟩,⟨⟨(R u22 (R u6 Z1098 6) 22),Z5401,(R u22 (R u6 Z1098 6) 22),(R u22 (R u6 Z1098 6) 22)⟩,⟨(R u101 Z1996 101),(R (R Z7219 u85 85) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u120 Z2838 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4304,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1392 91),(R (R Z6418 u85 85) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R Z7772 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4656,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1584 91),(R (R Z6776 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u108 Z2474 108),Z3297⟩,⟨⟨Z913,(R (R Z5136 u14 14) u78 78),Z913,Z913⟩,⟨Z1800,(R (R Z6846 u4 4) u68 68),Z1800,Z1800⟩,Z2667,Z3645⟩,⟨⟨Z1164,Z5735,Z1164,Z1164⟩,⟨Z2122,(R Z7426 u104 104),Z2122,Z2122⟩,(R u120 Z2907 120),Z3874⟩⟩,⟨⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R u91 Z1425 91),Z6556,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2355 u14 14) u38 38),Z3178⟩,⟨⟨(R Z668 u78 78),Z4726,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1632,(R (R (R Z6793 u4 4) u68 68) u85 85),Z1632,Z1632⟩,Z2563,Z3417⟩,⟨⟨(R u91 Z964 91),(R (R Z5160 u14 14) u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1858 108),(R (R Z6870 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2697,Z3718⟩,⟨⟨(R u8 Z1207 8),Z5850,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2158 108),Z7519,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2940 121),Z4100⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4528,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R Z6737 u4 4) u68 68),Z1500,Z1500⟩,Z2407,Z3205⟩,⟨⟨Z770,(R (R Z5074 u14 14) u78 78),Z770,Z770⟩,⟨Z1654,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z1654,Z1654⟩,Z2587,Z3530⟩,⟨⟨(R Z1015 u4 4),(R (R Z5182 u14 14) u78 78),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1902 101),Z7076,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z2774 u38 38) u56 56),Z3763⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2205 108),(R Z7595 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2973 121),(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1379 91),(R (R Z6016 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z7693,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u27 Z522 27),Z4600,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1553,(R (R Z6761 u4 4) u68 68),Z1553,Z1553⟩,Z2450,Z3271⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5116 u14 14) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1759,(R (R Z6833 u4 4) u68 68),Z1759,Z1759⟩,Z2645,Z3615⟩,⟨⟨(R u22 Z1102 22),Z5409,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z2000 101),Z7244,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2850,Z3841⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R u27 Z1397 27),(R Z6436 u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z7791,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z595 108),Z4668,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1591 91),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2490 57),Z3303⟩,⟨⟨Z925,(R (R Z5146 u14 14) u78 78),Z925,Z925⟩,⟨Z1813,(R (R Z6851 u4 4) u68 68),Z1813,Z1813⟩,(R u120 Z2674 120),Z3665⟩,⟨⟨Z1184,Z5751,Z1184,Z1184⟩,⟨(R Z2141 u44 44),(R Z7491 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u120 (R Z2911 u104 104) 120),Z3881⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4468,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1429 91),Z6592,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2378 u78 78),Z3192⟩,⟨⟨Z728,Z5014,Z728,Z728⟩,⟨Z1640,(R (R Z6797 u4 4) u68 68),Z1640,Z1640⟩,Z2570,Z3434⟩,⟨⟨(R u91 Z973 91),(R (R Z5165 u14 14) u78 78),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),(R (R Z6874 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u37 Z2712 37),Z3742⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),(R (R Z5957 u4 4) u68 68),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2163,(R Z7572 u85 85),Z2163,Z2163⟩,(R u121 Z2945 121),Z4120⟩⟩,⟨⟨⟨Z459,Z4544,Z459,Z459⟩,⟨(R u22 Z1505 22),(R (R Z6742 u4 4) u68 68),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2418,Z3210⟩,⟨⟨Z776,(R (R Z5080 u14 14) u78 78),Z776,Z776⟩,⟨Z1658,(R (R (R Z6815 u4 4) u68 68) u85 85),Z1658,Z1658⟩,Z2592,Z3563⟩,⟨⟨Z1028,(R (R Z5191 u14 14) u78 78),Z1028,Z1028⟩,⟨(R u101 Z1937 101),Z7108,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u120 Z2790 120),Z3780⟩,⟨⟨Z1331,(R (R Z5982 u4 4) u68 68),Z1331,Z1331⟩,⟨(R u108 Z2251 108),(R Z7618 u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2977 121),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4274,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1383 91),(R (R Z6024 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z7727,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u91 Z550 91),Z4620,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1560 27),(R (R Z6767 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2461 u44 44),Z3280⟩,⟨⟨(R u65 Z866 65),(R (R Z5125 u14 14) u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1763,(R (R Z6837 u4 4) u68 68),Z1763,Z1763⟩,Z2650,Z3620⟩,⟨⟨(R u22 (R u6 Z1107 6) 22),Z5417,(R u22 (R u6 Z1107 6) 22),(R u22 (R u6 Z1107 6) 22)⟩,⟨(R u57 Z2067 57),Z7302,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u120 Z2889 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4400,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1401 27),(R Z6464 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R Z7817 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z610 108),Z4684,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1598 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2537,(R u120 Z3308 120)⟩,⟨⟨(R Z932 u86 86),(R (R Z5150 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1818,(R (R Z6855 u4 4) u68 68),Z1818,Z1818⟩,(R u120 Z2680 120),Z3689⟩,⟨⟨(R Z1196 u85 85),Z5771,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2147 108),(R Z7498 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2931 121),Z3891⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z4492,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1476,Z6702,Z1476,Z1476⟩,Z2382,Z3197⟩,⟨⟨Z753,(R (R Z5064 u14 14) u78 78),Z753,Z753⟩,⟨Z1644,(R (R Z6802 u4 4) u68 68),Z1644,Z1644⟩,Z2578,Z3441⟩,⟨⟨(R u91 Z982 91),(R (R Z5172 u14 14) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),(R (R Z6878 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u101 Z2732 101),Z3750⟩,⟨⟨(R u120 Z1236 120),(R (R Z5962 u4 4) u68 68),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2191 u44 44),(R Z7579 u85 85),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 Z2949 57),(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z485 u2 2) u14 14),Z4552,(R (R Z485 u2 2) u14 14),(R (R Z485 u2 2) u14 14)⟩,⟨Z1513,(R (R Z6746 u4 4) u68 68),Z1513,Z1513⟩,Z2430,Z3233⟩,⟨⟨(R u8 Z785 8),(R (R Z5085 u14 14) u78 78),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6819 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2616,Z3569⟩,⟨⟨Z1037,Z5366,Z1037,Z1037⟩,⟨(R u37 Z1960 37),Z7124,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2806,Z3799⟩,⟨⟨Z1350,(R (R Z5988 u4 4) u68 68),Z1350,Z1350⟩,⟨(R u108 Z2255 108),(R Z7625 u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2981 121),(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4288,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1388 91),(R Z6140 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z7756,Z2276,Z2276⟩,(R u108 Z3098 108)⟩,⟨⟨Z560,Z4640,Z560,Z560⟩,⟨(R u27 Z1570 27),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2467 108),(R u120 Z3292 120)⟩,⟨⟨(R u22 Z896 22),(R (R Z5131 u14 14) u78 78),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1787,(R (R Z6842 u4 4) u68 68),Z1787,Z1787⟩,Z2657,Z3637⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),Z5661,(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u121 Z2106 121),(R (R Z7415 u85 85) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u120 Z2898 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1421 91),Z6536,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z7851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4704,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1627,(R (R Z6789 u4 4) u68 68),Z1627,Z1627⟩,Z2551,Z3327⟩,⟨⟨Z936,(R (R Z5155 u14 14) u78 78),Z936,Z936⟩,⟨Z1830,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1830,Z1830⟩,Z2688,Z3707⟩,⟨⟨(R u22 Z1202 22),Z5776,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u108 Z2154 108),Z7509,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2935 121),Z4080⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),Z4516,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨(R Z1495 u85 85),(R (R Z6733 u4 4) u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2401,Z3201⟩,⟨⟨Z758,(R (R Z5068 u14 14) u78 78),Z758,Z758⟩,⟨Z1650,(R (R (R Z6806 u4 4) u68 68) u85 85),Z1650,Z1650⟩,Z2583,Z3508⟩,⟨⟨Z1011,(R (R Z5177 u14 14) u78 78),Z1011,Z1011⟩,⟨(R u101 Z1897 101),(R (R Z6882 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2748 u85 85),Z3757⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5972 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),(R Z7588 u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2953 57),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z506 u78 78),Z4568,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1530,(R (R (R Z6751 u4 4) u68 68) u85 85),Z1530,Z1530⟩,Z2434,Z3260⟩,⟨⟨Z796,(R (R Z5105 u14 14) u78 78),Z796,Z796⟩,⟨Z1726,(R (R Z6824 u4 4) u68 68),Z1726,Z1726⟩,Z2623,Z3575⟩,⟨⟨(R Z1041 u68 68),Z5377,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1972 37),Z7135,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2830 u56 56),Z3822⟩,⟨⟨Z1355,(R (R Z5994 u4 4) u68 68),Z1355,Z1355⟩,⟨(R u108 Z2259 108),Z7643,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4184 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21312 ok21312)
