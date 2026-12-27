import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s27841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 57349) (lf 57349)) (node (lf 99517145063587) (lf 9150341752166807830558) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 1062947927746248716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676963) (lf 120956211920916) (lf 15906676963) (lf 15906676963))) (node (node (lf 113261375897743) (lf 3244369) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879686285) (lf 7084360466799689891884) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 2023504) (lf 1925327) (lf 1925327)) (node (lf 69826572574823) (lf 7305703376888051138596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 828750302635278484) (lf 8855139800492854706200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 8855337974269622157364) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553951430) (lf 103363488743436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 8781713131959281877052) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 8264925057125391384604) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 9150666034429723279432) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 8781442890692871716878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527069))) (node (node (node (lf 10872832134) (lf 3178773) (lf 10872832134) (lf 10872832134)) (node (lf 6912548903) (lf 9298113863140357341214) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 1112518859862933518) (lf 141300197728417) (lf 141300197728417)) (node (lf 1108012517094375590) (lf 8707655920994969059354) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 9298023798844391161900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 78074720927756) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 1071946878650286116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981886983952621714) (lf 8855337958876459368472) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 8855392020763685584954) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510256153) (lf 120955675049996) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 9445795924111591833670) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 7822257242551085383708) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977629) (lf 9298239993616737894484) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862863) (lf 9530114062) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887615))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 8264925063722461151272) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302492360) (lf 16577200160) (lf 15302492360) (lf 15302492360)) (node (lf 62129722712165) (lf 90170691190816) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226767) (lf 9150593961442522431532) (lf 12819226767) (lf 12819226767)) (node (lf 16040714383) (lf 7305604284502109274124) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242032) (lf 8781541988576371720240) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 51129505521677) (lf 8264852999531353325596) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564851) (lf 9298276008120105762874) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 666610815545278478) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 8707863122861712195676) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910173) (lf 9298059818845317169180) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021037) (lf 9298185957018279116896) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 7305604288900155785236) (lf 6510338129) (lf 6510338129)) (lf 70927023808577))) (node (node (node (lf 112711552966797) (lf 3178813) (lf 112711552966797) (lf 112711552966797)) (node (lf 128655344124076) (lf 9298113868637915480104) (lf 128655344124076) (lf 128655344124076)) (node (lf 1035945575865442438) (lf 1112510066856788028) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307900350637) (lf 8707755003485306273824) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268893319) (lf 3473789) (lf 10268893319) (lf 10268893319)) (node (lf 7583703085) (lf 9150539919346505515054) (lf 7583703085) (lf 7583703085)) (node (lf 6241820755) (lf 6493992581253686394892) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 8117459208518689669180) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 6420241642551826022428) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715324264476) (lf 8117288046444081840142) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 68727329366077)) (node (node (lf 11208532131) (lf 9371954881531346681884) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 1112467182681440268) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 8781442893991406600212) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)))) (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 8855211861385427648542) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 1112479277443743758) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081079461) (lf 7305631313796454940698) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5435940877) (lf 3162451) (lf 5435940877) (lf 5435940877)) (node (lf 15906218149) (lf 8412526040109193527340) (lf 15906218149) (lf 15906218149)) (node (lf 6241787981) (lf 16577822828) (lf 6241787981) (lf 6241787981)) (node (lf 61030076833839) (lf 96768029491236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590831888008332066826) (lf 7895981166252251250712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483379) (lf 9298167918430513791028) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 8191246158425383026700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 1062958370958999622) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 9150368772665060474908) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 8855401042256591503444) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 8191201123528620867598) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3326229) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 9298167906335885885470) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 1112485875318915098) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315742819) (lf 8707709964190497603610) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 7896161321232462676012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465167) (lf 5682263784414951669772) (lf 5436465167) (lf 5436465167)) (node (lf 9372022478413690945710) (lf 122056797306916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477275) (lf 9150539907251877609496) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702322458773) (lf 8265105217603160948794) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510157849) (lf 122055186694156) (lf 6510157849) (lf 6510157849)) (node (lf 2040055) (lf 1071977664975962192) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843072142) (lf 9150422815860589019164) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33538661785629) (lf 9372081013107238862932) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699514015) (lf 8191345238716696985614) (lf 140202699514015) (lf 140202699514015)) (lf 9445881521099734106334))) (node (node (node (lf 13490266265) (lf 3359023) (lf 13490266265) (lf 13490266265)) (node (lf 11879653541) (lf 9371729708147047514152) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 16577232932) (lf 56630687899719) (lf 56630687899719)) (node (lf 68727060930661) (lf 8191147090228696973344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 9298194935630231552044) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223437) (lf 84671790792716) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107185) (lf 1062946276331094064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569877) (lf 9297870667660967264284) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564823) (lf 8265096213702441074752) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 9445399576558056931342) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 140752253354076) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 9150539909450900865052) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 9372026976508780085344) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 6493974571253223391252) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590897))) (node (node (node (lf 112161730035853) (lf 3547567) (lf 112161730035853) (lf 112161730035853)) (node (lf 33538393350181) (lf 9150548923247225389096) (lf 33538393350181) (lf 33538393350181)) (node (lf 647245) (lf 108863664291910) (lf 647245) (lf 647245)) (node (lf 132507057627309) (lf 999887084515360800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 91882494649641645491191848) (lf 8486511175887282241582) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510330785941) (lf 90169349013516) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 9445624781828193304636) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 7379472334386467536924) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 9298239982621621616704) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 6493992582353198022670) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658288700)) (node (node (lf 15235080355) (lf 9371972895929856196636) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 806241099718197260) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095008) (lf 8707709960891962720276) (lf 123709958095008) (lf 123709958095008)) (lf 141304358772929)))) (node (node (node (node (lf 548871) (lf 3195149) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 7084360459103108497438) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744829) (lf 98415820800014) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892455) (lf 6493992588950267789338) (lf 1892455) (lf 1892455))) (node (node (lf 3288604685) (lf 3195229) (lf 3288604685) (lf 3288604685)) (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241755149) (lf 5903597691702104670220) (lf 6241755149) (lf 6241755149)) (node (lf 132507192090855) (lf 103365099356196) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 102815008792731) (lf 7084360455804573614104) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 7896071256936496496698) (lf 1466531) (lf 1466531)) (node (lf 6510272585) (lf 9445624755439914237964) (lf 6510272585) (lf 6510272585)) (node (lf 16712114357) (lf 120959567364166) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 7084360458003596869660) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 8855446078252865290324) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186958) (lf 8117459183229922230286) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9335178535360133824700))) (node (node (node (lf 1171591) (lf 3277083) (lf 1171591) (lf 1171591)) (node (lf 15503581351) (lf 9372026940224896368670) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 806241101060374560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 999883785980477466) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3195245) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 666609716033650700) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946225) (lf 8191201142220318539824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237069845) (lf 8855446045267516456984) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002839869819446395028) (lf 8855446063959214129210) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792315561036808216) (lf 130851279847436) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2039929) (lf 1071978764487606352) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 7822284264148849655836) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 9298167937122211463254) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161129118) (lf 122055320911886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054))) (node (node (node (lf 109962438312070) (lf 3391797) (lf 109962438312070) (lf 109962438312070)) (node (lf 11745468579) (lf 9297996775047603634216) (lf 11745468579) (lf 11745468579)) (node (lf 98531217785703672605851654) (lf 135801497845808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623630630988) (lf 8117414157129253093408) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848893111279762) (lf 3449251) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695688749) (lf 9298276000423524368428) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298487368) (lf 6493974566855176880140) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507124990128) (lf 8781641067768174051376) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88521223397517) (lf 6862945485923151052828) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 8265105220901695832128) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 693632413309550606) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 123708011454617) (lf 8855401011470265925660) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996946589) (lf 9298240003512342544486) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 8781370836397368541204) (lf 6510321697) (lf 6510321697)) (lf 70926889525313))) (node (node (node (lf 5301854223) (lf 3260743) (lf 5301854223) (lf 5301854223)) (node (lf 59927477755949) (lf 9371954888128416448552) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 16577511494) (lf 876623) (lf 876623)) (node (lf 9298240007368016167084) (lf 1153009474127659040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 7084387492795500675124) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206549) (lf 8117360102938608271372) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 1071960072789819452) (lf 2056371) (lf 2056371))) (node (node (lf 121506572181645) (lf 8486276978811053899804) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 9372081002112122585152) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 90169483231246) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180253)) (node (node (lf 29140078370853) (lf 9298239962830412316700) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 1112497969007476748) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 8191246162823429537812) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 9298023791147809767454) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557171377) (lf 12013649934) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 792718202181648410) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 130304812916909) (lf 7896071249239915102252) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679501) (lf 7305550241306580729868) (lf 1679501) (lf 1679501)) (node (lf 140203907735727) (lf 8707755005684329529380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 837756402579759250) (lf 9150449835259330035736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 7822320309438543102010) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839069209) (lf 1062926485121794060) (lf 5839069209) (lf 5839069209)) (node (lf 16443547861) (lf 122059079008326) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 8855247889082935050268) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064438813) (lf 8855473099850629562452) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 8781541969884674048014) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061861) (lf 8264916056523206393896) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 135800424103968) (lf 680003) (lf 680003)) (node (lf 1958123) (lf 1153006175592775706) (lf 1958123) (lf 1958123))) (node (node (lf 83418980840616371656237074) (lf 3285391) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131404458762415) (lf 8855401020266358947884) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186193) (lf 8117459201921619902512) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143888187405) (lf 9372026936926361485336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564857) (lf 9298194943326812946490) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 6051198666989325418510) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 17180917840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830169) (lf 9150449837458353291292) (lf 6509830169) (lf 6509830169)) (node (lf 106115557187757) (lf 9150666042126304673878) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338141) (lf 140747018862606) (lf 6510338141) (lf 6510338141)) (lf 70927023841377))) (node (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 12550791331) (lf 8265096200508301541416) (lf 12550791331) (lf 12550791331)) (node (lf 1035945575865450695) (lf 16577331248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 110016824868412175078228012) (lf 891800692518862880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 7583703087) (lf 9150422825756193669166) (lf 7583703087) (lf 7583703087)) (node (lf 14295916691) (lf 8117288045344570212364) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 129754184122416) (lf 958563) (lf 958563))) (node (node (lf 103914386186389) (lf 8855193845887406506012) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639529) (lf 9298122889031309770816) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983244) (lf 9445426598155821203470) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2072701)) (node (node (lf 1008911880453079196) (lf 8412724189696705167388) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697948) (lf 9372081028500401651824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510223393) (lf 792714903646765076) (lf 6510223393) (lf 6510223393)) (lf 70926620958785))) (node (node (node (lf 113811198828687) (lf 3195211) (lf 113811198828687) (lf 113811198828687)) (node (lf 59926403915789) (lf 9372026945722454507560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 122057803939920) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 129753110380576) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805780631) (lf 1080980466318344203) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607913) (lf 7896071253637961613364) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376054855) (lf 8781442889593360089100) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 8707854098070271393852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414157133615939732) (lf 9371720694350722990108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819341499) (lf 8855401035659521736776) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344076) (lf 792711605111881742) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719037)) (node (node (lf 88255274414894044227608610) (lf 9372080982320913285148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 1112511163147206668) (lf 17114325179) (lf 17114325179)) (node (lf 1053968771944571042) (lf 9932767252) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141303956119745))))) (node (node (node (node (node (lf 90117) (lf 9482770506746634698944) (lf 90117) (lf 90117)) (node (lf 125905424130211) (lf 7084324430306089467934) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 1112518859728715788) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 8781641052375011262484) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 927837191354310790) (lf 3260753) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906250925) (lf 7822230229749414133804) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 135805658841168) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 792723699739787300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 8265105214304626065460) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951382) (lf 8707709956493916209164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 990900775847329862) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 8412499009715336232988) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325083) (lf 9298239987019668127816) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976408625308) (lf 7305757407988951777294) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527037))) (node (node (node (lf 1409392645) (lf 3195157) (lf 1409392645) (lf 1409392645)) (node (lf 11342766243) (lf 8855401012569777553438) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 1112485874916261908) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720617126) (lf 8117414153830718210074) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884109) (lf 9371810775139363586092) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 8707502790911056789516) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 1153011673150914596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 9150485864056349065240) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 9150539925943575281722) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120868937) (lf 8707854071681992327180) (lf 8120868937) (lf 8120868937)) (node (lf 1040503) (lf 999920069864292432) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 8264979100320919928860) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 9372026969911710318676) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025097375) (lf 1062927584633421838) (lf 123710025097375) (lf 123710025097375)) (lf 141304358756543))) (node (node (node (lf 11342651527) (lf 3309861) (lf 11342651527) (lf 11342651527)) (node (lf 11342766245) (lf 8412499016312405999656) (lf 11342766245) (lf 11342766245)) (node (lf 15302557896) (lf 1112518861070893088) (lf 15302557896) (lf 15302557896)) (node (lf 68727060930667) (lf 8781388857392947822624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 9298167914032467279916) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998018190) (lf 693631313797922828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323012656) (lf 990888681219424304) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 51131384602653) (lf 8412426952121298173980) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466535) (lf 9372080998813587701818) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 8117234003248553295886) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 9445732885811436437596) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021021) (lf 9298194964217533874272) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 693635711844433940) (lf 8657838175) (lf 8657838175)) (lf 70927023743073))) (node (node (node (lf 11544002701) (lf 3277117) (lf 11544002701) (lf 11544002701)) (node (lf 128655344107682) (lf 9371900844932887904296) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646665) (lf 999902483382517820) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 8781541979780278698016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 4362477609) (lf 9298113871936450363438) (lf 4362477609) (lf 4362477609)) (node (lf 7852499029) (lf 6936714439023520940044) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 8191246184813662093372) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 8191075022739054264334) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093)) (node (node (lf 1351843) (lf 8855464061865049227292) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 806232303625043980) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 8117414150532183326740) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969569)))) (node (node (node (node (lf 90119) (lf 3326211) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 9150359766565317345310) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 806241099852414990) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676901) (lf 720660608143589402) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288604687) (lf 3227993) (lf 3288604687) (lf 3288604687)) (node (lf 12684992653) (lf 8855247897879028072492) (lf 12684992653) (lf 12684992653)) (node (lf 7315529805) (lf 16577839214) (lf 7315529805) (lf 7315529805)) (node (lf 69826438324271) (lf 8707655926492527198244) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590957989897477251082) (lf 8264916047727113371672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 9371954894725486215220) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 108861046964236) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 1071965570347958342) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 9297942725255005323292) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 9150548947436481200212) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 103363622961166) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131196))) (node (node (node (lf 4764852231) (lf 3375385) (lf 4764852231) (lf 4764852231)) (node (lf 11745419427) (lf 9298194927933650157598) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 1112511164086730778) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255283307) (lf 891797393983979546) (lf 8255283307) (lf 8255283307))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521691) (lf 8265105198911463276568) (lf 51129505521691) (lf 51129505521691)) (node (lf 6936804533563976614036) (lf 9150548933142830039098) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967193) (lf 8707863078881247084556) (lf 8120967193) (lf 8120967193)) (node (lf 2089207) (lf 1153042459476590672) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 9297996768450533867548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 8486511197877514797142) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 120955809267726) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302))) (node (node (node (lf 11275534470) (lf 3178801) (lf 11275534470) (lf 11275534470)) (node (lf 12416524453) (lf 7822257249148155150376) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 1112492473865175088) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722662957) (lf 96767761055776) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 9150666019036560490540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 8707556834106585333772) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363505) (lf 8191345257408394657840) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51131384569869) (lf 9371657643955939688476) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023615) (lf 8855392024062220468288) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 6493947546356924235790) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 129757271130206) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677893785) (lf 9298113862040845713436) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557073053) (lf 9298276029010826690656) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329633) (lf 7305631310497920057364) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590881))) (node (node (node (lf 112161730035853) (lf 3162439) (lf 112161730035853) (lf 112161730035853)) (node (lf 26941055082509) (lf 8855446054063609479208) (lf 26941055082509) (lf 26941055082509)) (node (lf 745549) (lf 135802974240838) (lf 745549) (lf 745549)) (node (lf 139104127590605) (lf 10738073632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 9298194936729743179822) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916693) (lf 6936768482219049484300) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 999902477678149692) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682637) (lf 7822194192156302082076) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 9372026958916594040896) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 6936714440123032567822) (lf 121510733455517) (lf 121510733455517)) (lf 141304224768237)) (node (node (lf 1859747) (lf 9150620974244193681436) (lf 1859747) (lf 1859747)) (node (lf 8523341855) (lf 1112485874379390988) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668512) (lf 8781496937186935144468) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751841)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 810742502202319010) (lf 7084387480700872769566) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115691323553) (lf 135799216144398) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 738675006653104154) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088333) (lf 3244381) (lf 5436088333) (lf 5436088333)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315496973) (lf 6051171644292049518604) (lf 7315496973) (lf 7315496973)) (node (lf 132507192090799) (lf 8707709969688055742500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102814874558611) (lf 7822284261949826400280) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466515) (lf 8265006138411358617658) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 990868890010124300) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 8707854103567829532742) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 7379508363183486566428) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504365) (lf 9150593983432754987092) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 8191246159524894654478) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872510601273245884))) (node (node (node (lf 1237127) (lf 3326235) (lf 1237127) (lf 1237127)) (node (lf 15503515783) (lf 9372062969021915398174) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 1112485875721568288) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941739) (lf 10335420442) (lf 1941739) (lf 1941739))) (node (node (lf 46732801187861) (lf 3260781) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 9298113870836938735660) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 8117234002149041668108) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202577) (lf 103365904662576) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 33537051025421) (lf 9150593950447406153752) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857884217955877012) (lf 9150593969139103825978) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 140746884644876) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 1153043558988234832) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4362346527) (lf 7896071240443822080028) (lf 4362346527) (lf 4362346527)) (node (lf 95509714816837451367415836) (lf 9371954913417183887446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918370892693662) (lf 9445732842930482954254) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473))) (node (node (node (lf 13423149208) (lf 3359031) (lf 13423149208) (lf 13423149208)) (node (lf 12550791341) (lf 8265006128515753967656) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 1112510066051481648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630956) (lf 8191201133424225517600) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087250813074) (lf 3473785) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288719401) (lf 9372062976718496792620) (lf 3288719401) (lf 3288719401)) (node (lf 102157552558725185994768402) (lf 6936696424625011425292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837104) (lf 9445723854422925869104) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914654638235) (lf 7822176177757792567324) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 8486466149786613104704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 8117261024846317568014) (lf 53332555767837) (lf 53332555767837)) (lf 17114816699)) (node (node (lf 864779649745649816) (lf 9150548916650155622428) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 9298276032309361573990) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 738671708118220820) (lf 70925010313297) (lf 70925010313297)) (lf 70926889394241))) (node (node (node (lf 5301985295) (lf 3293511) (lf 5301985295) (lf 5301985295)) (node (lf 59926672416781) (lf 9298194933431208296488) (lf 59926672416781) (lf 59926672416781)) (node (lf 647179) (lf 1062958375723958342) (lf 647179) (lf 647179)) (node (lf 8855504637150434525356) (lf 120957017227296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797333) (lf 3211649) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607919) (lf 8264979113515059462196) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416725) (lf 8191147079233580695564) (lf 16443416725) (lf 16443416725)) (node (lf 1859795) (lf 1153024867290447932) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730837) (lf 8855211860285916020764) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751533025091634) (lf 8855392028460266979400) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218701) (lf 8707601871202370748430) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180221)) (node (node (lf 55528357437477) (lf 9372026939125384740892) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 98415686582284) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 8707754996888236507156) (lf 15772459235) (lf 15772459235)) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 1026919682631073957) (lf 8265096195010743402526) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115557171361) (lf 9530433550) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 8117360110635189665818) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3162463) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 8265006130714777223212) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 639588118269378572) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485231) (lf 999889283538616356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 981871590655615122) (lf 9298023787849274884120) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337364) (lf 9298059835337991585850) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120885273) (lf 1071933684510752780) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 8707863110767084290118) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 9297969746852769595420) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 9150621005030519259220) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195679) (lf 9445624756539425865742) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634616894))) (node (node (node (lf 11208351879) (lf 3244321) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145828) (lf 8855211866882985787432) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15369609417) (lf 1112510064977739808) (lf 15369609417) (lf 15369609417)) (node (lf 1925347) (lf 120956614574106) (lf 1925347) (lf 1925347))) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 9150548925446248644652) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 5903651734897633214476) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186161) (lf 8191246178216592326704) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537319477269) (lf 6420178592157042720796) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515687) (lf 9150666026733141884986) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 6493920524759159963662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708437688) (lf 1071986461069115472) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6510092321) (lf 9298023790048298139676) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472891) (lf 9298239994716249522262) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 9445795893325266255886) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345))) (node (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 15772016803) (lf 8486457129393218813992) (lf 15772016803) (lf 15772016803)) (node (lf 963883583378350214) (lf 1062947930162167856) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 110016824881924623227781164) (lf 8117459193125526880288) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 3288703017) (lf 9297996778346138517550) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 87970325725196) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 130853695766576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230805) (lf 9150341751067296202780) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 9371909865326282195008) (lf 12953526453) (lf 12953526453)) (node (lf 105180088500219139439820828) (lf 6493974567954688507918) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70926889492573)) (node (node (lf 1008911880453079192) (lf 8855446047466539712540) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401632412) (lf 9372081032898448162936) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010214945) (lf 8117360107336654782484) (lf 70925010214945) (lf 70925010214945)) (lf 70926084087873))) (node (node (node (lf 95668115988614) (lf 3260747) (lf 95668115988614) (lf 95668115988614)) (node (lf 59927477723149) (lf 8264925065921484406828) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 135804584968272) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 130852622024736) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 1080981565829988363) (lf 10805780629) (lf 10805780629)) (node (lf 864788446912544936) (lf 8265006135112823734324) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 7305757406889440149516) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 8707863105269526151228) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 6862972507520915324956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 9150548940839411433544) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 8117360104038119899150) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 88255274378863047984037892) (lf 6420223629252828135454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 12013633548) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1062930883168305172) (lf 1876069) (lf 1876069)) (lf 141303419248833))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 7895981169550786134046) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 1112519959240359948) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789605) (lf 122055723565076) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214715405) (lf 3293521) (lf 2214715405) (lf 2214715405)) (node (lf 12684992677) (lf 7896017206044386557996) (lf 12684992677) (lf 12684992677)) (node (lf 128657491869900) (lf 16577691740) (lf 128657491869900) (lf 128657491869900)) (node (lf 69826572574767) (lf 8117360116132747804708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 6641602569237720039448) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564863656) (lf 8855401024664405458996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108003719927611542) (lf 891789697402585100) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 999907975236288582) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915351) (lf 8486285986010308657180) (lf 52228882915351) (lf 52228882915351)) (node (lf 16845856923) (lf 9372026963314640552008) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 846754800640425998) (lf 1826911) (lf 1826911)) (lf 139104664395965))) (node (node (node (lf 2483134469) (lf 3227925) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 8412724190796216795166) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 98416223453204) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 8191201130125690634266) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 8265042159511796252716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 8781289767206029213708) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 120957285662756) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 7896161310237346398232) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702859460773) (lf 9298113878533520130106) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120868889) (lf 8781641047976964751372) (lf 8120868889) (lf 8120868889)) (node (lf 974951) (lf 14764703824) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 8412553052910864777244) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221912093) (lf 9298276022413756923988) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 1071934784022380558) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824415))) (node (node (node (lf 13490135175) (lf 3375401) (lf 13490135175) (lf 13490135175)) (node (lf 11879653543) (lf 9150368779262130241576) (lf 11879653543) (lf 11879653543)) (node (lf 15302557900) (lf 806241101328810020) (lf 15302557900) (lf 15302557900)) (node (lf 62129722712109) (lf 792721500716531744) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 9371954890327439704108) (lf 16040452239) (lf 16040452239)) (node (lf 6510223439) (lf 8117261023746805940236) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132188794928) (lf 999895880608383024) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 33537050976269) (lf 8855148809891132719132) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466519) (lf 8855337980866691924032) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 81373390077966) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 129757136912476) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910169) (lf 8412670146501176623132) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138605) (lf 9150666047623862812768) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338081) (lf 8117261028144852451348) (lf 6510338081) (lf 6510338081)) (lf 70927023743041))) (node (node (node (lf 13691486349) (lf 3309885) (lf 13691486349) (lf 13691486349)) (node (lf 128655344124066) (lf 8265105207707556298792) (lf 128655344124066) (lf 128655344124066)) (node (lf 5436416071) (lf 16577429564) (lf 5436416071) (lf 5436416071)) (node (lf 132507057823917) (lf 9445624766435030515744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 8265105211006091182126) (lf 7583703081) (lf 7583703081)) (node (lf 6241820693) (lf 738667310071709708) (lf 6241820693) (lf 6241820693)) (node (lf 2007219) (lf 8707755018878469062716) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638229) (lf 6862963500321660567580) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 9298194946625347829824) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 87970459942926) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419804)) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 1112477078286237708) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 8191201126827155750932) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969537)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 9371720695450234617886) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 1112485874513608718) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 8117288053041151606810) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436088335) (lf 3490139) (lf 5436088335) (lf 5436088335)) (node (lf 15906349229) (lf 9150395803058917769260) (lf 15906349229) (lf 15906349229)) (node (lf 5436448781) (lf 5460875833932270125068) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291503) (lf 8781442902787499622436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 8855211858086892765208) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 9298239976024551850036) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 8707754992490189996044) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 1153030364848586822) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 9371729701549977747484) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 9371909876321398472788) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 8707709957593427836942) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345000124))) (node (node (node (lf 4764917767) (lf 3162395) (lf 4764917767) (lf 4764917767)) (node (lf 15503515811) (lf 9150666011339979096094) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 16577151002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 8191246166121964421146) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 8486457131592242069548) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 6936642381429482881036) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202605) (lf 130852890460196) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 8855401009271242670104) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424759972) (lf 8412724206189379584058) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120770585) (lf 8781650055176219508748) (lf 8120770585) (lf 8120770585)) (node (lf 2023655) (lf 14898937936) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 9371783744745506291740) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 8855446079352376918102) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 8707854072781503954958) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230))) (node (node (node (lf 13423018118) (lf 3211569) (lf 13423018118) (lf 13423018118)) (node (lf 12416589993) (lf 8264979106917989695528) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 1112497971423395888) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930605) (lf 8707655924293503942688) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 9298239971626505338924) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 8781343810401557757964) (lf 7583965257) (lf 7583965257)) (node (lf 141303419347121) (lf 120958090969136) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85837127663781805736280076) (lf 6346436651858344083484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1368215) (lf 9150539929242110165056) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 6936669404126758780942) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 140752387571806) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863938201) (lf 9371900838335818137628) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472877) (lf 9372063005305799114848) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 720657309608706068) (lf 6510321745) (lf 6510321745)) (lf 70926889590849))) (node (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 9150593959243499175976) (lf 59926672416805) (lf 59926672416805)) (node (lf 876621) (lf 990900781685899334) (lf 876621) (lf 876621)) (node (lf 139104127590573) (lf 1062937480238071840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 9298239972726016966702) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482325) (lf 7305703363693911605260) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 12617121852) (lf 2056419) (lf 2056419))) (node (node (lf 121508719763613) (lf 8264916049926136627228) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 9298276011418640646208) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 738668409583337486) (lf 139103053766813) (lf 139103053766813)) (lf 141304224768221)) (node (node (lf 1351717) (lf 9298194926834138529820) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1112492471449255948) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 891794095449096212) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751809)))) (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 1026915284316102818) (lf 7822257243650597011486) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197744817) (lf 1112510063769780238) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219110) (lf 90170288537626) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219405) (lf 3277149) (lf 5436219405) (lf 5436219405)) (node (lf 130304007577765) (lf 8264979109117012951084) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810637) (lf 6493893502061884063756) (lf 1810637) (lf 1810637)) (node (lf 140203907735783) (lf 891802891542118436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 102815008776339) (lf 7896071238244798824472) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 8855301948771138011194) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 999876089399083020) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 8781641079862801956934) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 7896017197248293535772) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 9298167936022699835476) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 108861181181966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2089087))) (node (node (node (lf 1368199) (lf 3490077) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 9372080983420424912926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602263833815416992) (lf 1112492472791433248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 1062934181703188506) (lf 16040943843) (lf 16040943843))) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 9371900847131911159852) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 8191020978444014092300) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202545) (lf 8707709976285125509168) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129237069837) (lf 9150666008041444212760) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9298167921729048674362) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 9445795892225754628108) (lf 6376104027) (lf 6376104027)) (node (lf 140754200477940) (lf 15838576720) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6509830175) (lf 8486367050803601473564) (lf 6509830175) (lf 6509830175)) (node (lf 95509714830349899516968988) (lf 8855464093750886432854) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 129751902421006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401))) (node (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 15772016813) (lf 8855301938875533361192) (lf 15772016813) (lf 15772016813)) (node (lf 127008023060679) (lf 1112511165563125808) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016382146554406048989228) (lf 103364830920736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695688745) (lf 9372080991117006307372) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 7305631306099873546252) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 122057602613296) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 121506840682651) (lf 8264898035527627112476) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 8855401031261475225664) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 84671925010446) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 1008894837821505688) (lf 9298122869240100470812) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971869) (lf 9298276037806919712880) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555735073) (lf 90169885884436) (lf 53332555735073) (lf 53332555735073)) (lf 70926621089889))) (node (node (node (lf 81605370723245044522893318) (lf 3342663) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538124849165) (lf 9150666016837537234984) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 1112518863621029958) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 122056528871456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330428900450345598996) (lf 3277185) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 8855274923874838855732) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269653364884) (lf 96766418878476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859763) (lf 8191345264005464424508) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730829) (lf 9150359765465805717532) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 9371900862525073948744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 6936768483318561112078) (lf 139103322218653) (lf 139103322218653)) (lf 139105067049149)) (node (node (lf 55528894308389) (lf 9298275991627431346204) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 135799081926668) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 990873288056635412) (lf 15369789603) (lf 15369789603)) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8855392005370522796062) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 16577052686) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 8191147086930162090010) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5570207763) (lf 3211615) (lf 5570207763) (lf 5570207763)) (node (lf 103915460010125) (lf 8855301941074556616748) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 8117206980551277395980) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 11006509092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983952629915) (lf 7896107267041817853976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 7896161328929044070458) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256201) (lf 1152998479011381260) (lf 6510256201) (lf 6510256201)) (node (lf 16443416757) (lf 8781650087062056714310) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 7084387479601361141788) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 9298194957620464107604) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 990869989521752078) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985951))) (node (node (node (lf 13355835527) (lf 3277089) (lf 13355835527) (lf 13355835527)) (node (lf 1333096278779019300) (lf 6862972514117985091624) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15369674953) (lf 1112511164489383968) (lf 15369674953) (lf 15369674953)) (node (lf 2056427) (lf 122056126218266) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11745419407) (lf 9371909854331165917228) (lf 11745419407) (lf 11745419407)) (node (lf 16040845519) (lf 6493947545257412608012) (lf 16040845519) (lf 16040845519)) (node (lf 62129722499121) (lf 108863462883376) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129505521685) (lf 7822131141761518780444) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515671) (lf 9298239979323086733370) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 6936642382528994508814) (lf 14967087323) (lf 14967087323)) (node (lf 140754200477880) (lf 1153052355081388112) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87046201075363972919820312) (lf 8412616103305648078876) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665325) (lf 9372026971011221946454) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 6493947549655459119124) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808625))) (node (node (node (lf 3020136461) (lf 3506491) (lf 3020136461) (lf 3020136461)) (node (lf 102266259734690) (lf 8855392010868080934952) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035941177416278150) (lf 1112518862144634928) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091627) (lf 8191246169420499304480) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 9298023799943902789678) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380739747986) (lf 8707583855704349605900) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023669) (lf 140749300564016) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 9297915703657241051164) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 8855446067257749012544) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715726917660) (lf 7305631307199385174030) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492541)) (node (node (lf 1008911880453062808) (lf 9150593952646429409308) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 639588116323221516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106390194929471084095471648) (lf 96766955749396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 116061638510497148122693696))) (node (node (node (lf 113260302033030) (lf 3178833) (lf 113260302033030) (lf 113260302033030)) (node (lf 11879686309) (lf 8855220876281263800364) (lf 11879686309) (lf 11879686309)) (node (lf 1925325) (lf 655411) (lf 1925325) (lf 1925325)) (node (lf 62129856929895) (lf 140748226822176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416393365) (lf 1080987063388209163) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320616) (lf 9298023803242437673012) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976631447) (lf 8117414146134136815628) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 8781650081564498575420) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615890572) (lf 7822203199355556839452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107355) (lf 8855446071655795523656) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 96766553096206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653501)) (node (node (lf 88255274414894044026257412) (lf 7822176178857304195102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9396215820) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 1071938082557263892) (lf 59930162520101) (lf 59930162520101)) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 286725) (lf 9482761497348356702400) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8264916051025648255006) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 806232303759261710) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 6936696432321592819738) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457229) (lf 3342673) (lf 3288457229) (lf 3288457229)) (node (lf 11611185293) (lf 8264952087519248678956) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 16577708126) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 8191147092427720228900) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85231410240267290920763402) (lf 7822194189957278826520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 8855446060660679245876) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 8117459182130410602508) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 13288210502) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 8855220867485170778140) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 8265105231896812109908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 8117414147233648443406) (lf 53332690034775) (lf 53332690034775)) (lf 139104127525053))) (node (node (node (lf 2483200005) (lf 3293461) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 8855446048566051340318) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 135799618797588) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 103364428267546) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 8855337969871575646252) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9445372553860781031436) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 8707854084876131860516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 8265096191712208519192) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702859460757) (lf 9371900854828492554298) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967241) (lf 9445723834631716569100) (lf 8120967241) (lf 8120967241)) (node (lf 974935) (lf 1062970465587003472) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 8855274910680699322396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 9372062998708729348180) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 1152999578523009038) (lf 140202699612375) (lf 140202699612375)) (lf 140203773386943))) (node (node (node (lf 13490266247) (lf 3457321) (lf 13490266247) (lf 13490266247)) (node (lf 101716705222821) (lf 9297942731852075089960) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 12013830180) (lf 1630279) (lf 1630279)) (node (lf 68726792478821) (lf 8117360113933724549152) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 8855473077860397006892) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 8191048000041778364428) (lf 7583965263) (lf 7583965263)) (node (lf 141303419363565) (lf 11811815472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129237020685) (lf 9150296715071022415900) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564839) (lf 7896161332227578953792) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 8707529813608332689422) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 130856648556636) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954585) (lf 8855392004271011168284) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138589) (lf 9298240000213807661152) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8781343814799604269076) (lf 70925010329681) (lf 70925010329681)) (lf 70927023611969))) (node (node (node (lf 13691617421) (lf 3350935) (lf 13691617421) (lf 13691617421)) (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 1646791) (lf 1062952878165819452) (lf 1646791) (lf 1646791)) (node (lf 139104396091565) (lf 990879885126402080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 7583834161) (lf 8855401021365870575662) (lf 7583834161) (lf 7583834161)) (node (lf 14832804051) (lf 8117306059743079727116) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 8781541995173441486908) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 7084324429206577840156) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150666030031676768320) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 8781370833098833657870) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 1368227) (lf 9298185919634883772444) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 1112479277309526028) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 103364025614356) (lf 140752589668572) (lf 140752589668572)) (lf 141304358904001)))) (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 9297942726354516951070) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 1112492471583473678) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260004) (lf 87971265249306) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5436219407) (lf 3178845) (lf 5436219407) (lf 5436219407)) (node (lf 15906218125) (lf 9297969755648862617644) (lf 15906218125) (lf 15906218125)) (node (lf 7315628109) (lf 5682236762817187397644) (lf 7315628109) (lf 7315628109)) (node (lf 110621361578709332567638062) (lf 7305757420083579682852) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 87421711769747) (lf 9150359763266782461976) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532083) (lf 9372026952319524274228) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 8781541968785162420236) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8191345269503022563398) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326811) (lf 6862999529118679597084) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026781) (lf 8412724220483030745172) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 891790796914212878) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513899808129212))) (node (node (node (lf 4765048839) (lf 3195163) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 9298239963929923944478) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 1112479278651703328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 990876586591518746) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702671) (lf 8855392013067104190508) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 7305577262904345001996) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946257) (lf 140748495257636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537051025429) (lf 9150548914451132366872) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002857885867424759956) (lf 8486511182484352008250) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449786155080) (lf 129751768203276) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2023639) (lf 1062971565098647632) (lf 2023639) (lf 2023639))) (node (node (lf 2214846489) (lf 7379562406379015110684) (lf 2214846489) (lf 2214846489)) (node (lf 95507501207548606221221916) (lf 9150593984532266614870) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 9445723835731228196878) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766))) (node (node (node (lf 13423149190) (lf 3309873) (lf 13423149190) (lf 13423149190)) (node (lf 828759099802173604) (lf 9150422822457658785832) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98530627489893313900199942) (lf 98418102501424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792429613) (lf 7305757417884556427296) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733705035423890) (lf 3424633) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719405) (lf 9372026947921477763116) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 9445426597056309575692) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 8707854091473201627184) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88521223397525) (lf 6420223628153316507676) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023591) (lf 9298113881832055013440) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 7305604285601620901902) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 130857722298476) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454621) (lf 8265105201110486532124) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 9372081019704308629600) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 87970862596116) (lf 8657838173) (lf 8657838173)) (lf 70926889525345))) (node (node (node (lf 3154370575) (lf 3227975) (lf 3154370575) (lf 3154370575)) (node (lf 33538393350157) (lf 9298167911833444024360) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 1112510067527876678) (lf 745551) (lf 745551)) (node (lf 9298240007368016167116) (lf 1071944679627030560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3506559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9298276001523035996206) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832803989) (lf 792710505600253964) (lf 14832803989) (lf 14832803989)) (node (lf 2056403) (lf 1062952873400860732) (lf 2056403) (lf 2056403))) (node (node (lf 103914386137229) (lf 8412490002516081475612) (lf 103914386137229) (lf 103914386137229)) (node (lf 9150449853405299277976) (lf 9372062987713613070400) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 8191093037137563779086) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768189)) (node (node (lf 29140078338083) (lf 9150666010240467468316) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575599) (lf 891811141905858572) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8117459186528457113620) (lf 6913040483) (lf 6913040483)) (lf 141304224686305)))) (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 1026919682362613922) (lf 8264979101420431556638) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744801) (lf 1112511163281424398) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400238163494748198) (lf 7305703371390492999706) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436219425) (lf 3293533) (lf 5436219425) (lf 5436219425)) (node (lf 103915728511117) (lf 9297996777246626889772) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941709) (lf 6936615359831718608908) (lf 1941709) (lf 1941709)) (node (lf 132507192058031) (lf 108862657576996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073901723) (lf 8265006119719660945432) (lf 120409073901723) (lf 120409073901723)) (node (lf 64325255864357) (lf 9298023806540972556346) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120885321) (lf 9395896332) (lf 8120885321) (lf 8120885321)) (node (lf 16980549813) (lf 9445723866517553774662) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 8264952078723155656732) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 9298185950421209350228) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 8707754993589701623822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023726687))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 7822194198753371848744) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 98417028759584) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 1071941381092147226) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 8265105209906579554348) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 81373255860236) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 891809488611885104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51131384569883) (lf 9298239960631389061144) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 9371954898024021098554) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 5682263785514463297550) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 15972810832) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362346521) (lf 8855301932278463594524) (lf 4362346521) (lf 4362346521)) (node (lf 106115557187765) (lf 8855473100950141190230) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 70927023841393))) (node (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 12550774947) (lf 7896161319033439420456) (lf 12550774947) (lf 12550774947)) (node (lf 127008023044231) (lf 12013928496) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623630434348) (lf 8707709967489032486944) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087519273109) (lf 3219847) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362477615) (lf 8264979110216524578862) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 720652911562194956) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 8707863098672456384560) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 86322065875085) (lf 8412471988117571960860) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543129) (lf 9150548936441364922432) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 8707556835206096961550) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 8265006124671624773784) (lf 9371909845535072895004) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 9372063014101892137072) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838161) (lf 7305703368091958116372) (lf 8657838161) (lf 8657838161)) (lf 70926621089857))) (node (node (node (lf 96217938911367) (lf 3162443) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723173) (lf 9298239969427482083368) (lf 59927477723173) (lf 59927477723173)) (node (lf 99740291233317385855844362) (lf 135804450734160) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9298226494919463764140) (lf 8781650066171335786528) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893333) (lf 3309953) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607917) (lf 9297996781644673400884) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 8707655913298387664908) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 120958896275516) (lf 1728691) (lf 1728691))) (node (node (lf 6936696433977169445004) (lf 9297933718055750565916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11585104751532957909018) (lf 8265105225299742343240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 7305703364793423233038) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 88253503491431971867082756) (lf 9372062967922403770396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 1112510063635562508) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 999880487445594132) (lf 15504007331) (lf 15504007331)) (lf 141303956250817)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 9150539910550412492830) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 1062947927880466446) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108016365720846502) (lf 96767358402586) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 3244383) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884133) (lf 9150449846254446313516) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 8190993956846249820172) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 1062939679261327396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981886983818403986) (lf 8265042148516679974936) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447573) (lf 8265096210403906191418) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967253) (lf 8191345237617185357836) (lf 8120967253) (lf 8120967253)) (node (lf 9298276040562678857908) (lf 8781713137456840015942) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 7379535384781250838556) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 9150666041026793046100) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 999877188910710798) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887647))) (node (node (node (lf 13355901063) (lf 3326241) (lf 13355901063) (lf 13355901063)) (node (lf 1333096279248805926) (lf 7822203205952626606120) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14228750536) (lf 12013797408) (lf 14228750536) (lf 14228750536)) (node (lf 1941613) (lf 738678305187987488) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3457393) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 8855446056262632734764) (lf 16040452263) (lf 16040452263)) (node (lf 14966972559) (lf 6936669403027247153164) (lf 14966972559) (lf 14966972559)) (node (lf 70926083956785) (lf 8707755012281399296048) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 33537319477261) (lf 7895918118056491204636) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023609) (lf 9372026955618059157562) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 7305577264003856629774) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 122060555403356) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357631641) (lf 8855337961075482624028) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021045) (lf 9372081014206750490710) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 6936669407425293664276) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609))) (node (node (node (lf 81000834017453136196747268) (lf 3522875) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128654538801314) (lf 9150539916047970631720) (lf 128654538801314) (lf 128654538801314)) (node (lf 1035945575462789254) (lf 1112497972228702268) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127639781) (lf 108862389141536) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 4362477613) (lf 8855392014166615818286) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8781370831999322030092) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 891816085681651772) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 9371702679952213475356) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9150593972437638709312) (lf 12416622745) (lf 12416622745)) (node (lf 105181121517887267174711324) (lf 720654011073822734) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926889361469)) (node (node (lf 1335331) (lf 9298167905236374257692) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 806222408020246540) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 8707655917696434176020) (lf 141302345490653) (lf 141302345490653)) (lf 116061638501487749844697152))) (node (node (node (lf 113261375774854) (lf 3211601) (lf 113261375774854) (lf 113261375774854)) (node (lf 12685025453) (lf 6862999537914772619308) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 1466448) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 6936768495413189017636) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12416458905) (lf 1080987063388209219) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 8265042163909842763828) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976533143) (lf 8191201122429109239820) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 140750105870396) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 7895990175650529263644) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 9150593976835685220424) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811278492) (lf 8707655914397899292686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224522429)) (node (node (lf 88255274414894044227608580) (lf 8264898036627138740254) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 16577036300) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 1153002877057892372) (lf 64328745918501) (lf 64328745918501)) (lf 9482770506747171700928))))))
set_option maxRecDepth 524288 in
private def p27841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x419672c80911a094186830818b1c5604dc09790639e063e3c6f6506182463e6403e8f03003604dc0328e2b20bf11ec08d4fdf88e611bc7ef505b894211cc238846f08d23c247828e2b0cae12c44578f0b11aa20b482cd05b0215414e07d804ca06309c47844e8f833e40fa6e5cdcb033e414c704813319a9372e0918dcb19aa414c09d85491f3632ba6e5c123027e052c09981451cb6382481f8dca9be322e44314d9984e209bc686481990ce2062262c47108d212a425384a51d1e36640bf8df11b2e364c6c18657115e22cc46a88b9105a22542628095012e32646ae818f1a9e40c4091813700ca12746c8503188e611bc23481090aba026c6c88f8f1a7d38b607d80d09be336640bf84a5094e41640cb818b1e3a3b8c8188e2d115e23544168df120bb02546844df1894211cc237905b021604dc0978f0f1f1e37c282dc371058a18e4132801d00fd416625384a1012e398c82bc03120ab0b1403f504f8f3e14f424e81710bbe15ec82785aa907b22e441e5053827e04a4660489191ae2242827c4e90a0940f631c84849b3312a42538e8f094a1284238846f08d240f48238d991b2e364c6cd8d8320961e7c32b8d91116622e444a904f1aba178c2d885491a9e04dc262855ca09f11bc234904ea0a300e4282504f8baa4102826c8b31efe1572825c53d0f3e177c2d84e8f9d1e365c1388d829d1f099c8258ee51dce09b48248e8ea097099c13482711d323c7c824c2c50c723eca81ec7b3094a129c25484a108e211bc234903d0cae22cc45c8895098a025404b9045208e36646c98c991b06410c6c8855d0292048c09b8d3f00ca353c23d8f9aa08f128481c5045a0723572821c5e1093a05ac29e85b10af615fc3d287150f1541060a1855ca07f02843c9503d8952128481c8d96a07718e41325039806201f281bc0a10a92046a81acee90f3e3b9a818c47108d23c6c8188ee29f3312747cc503388e211a47308e4f206309c432b502f8e5e1cac2da502d88f611e4815c72f0e5616aa814c16d03b9409e15d807ea04b065c0cf8e08906322e4418502383c60a92810c6cb0d49407e0f18264a03b1e7c2d847798b9a32723b7c76f0ef21be280dc03708ce117280cc285202f078c10a501585220bea809c65720233fec44b500f882e109c1a9500d86260c440104f679ece195a805c0ff0099347e2e68d1ea01317346d44699900e1a64400484f9146213a803d007201217042e68f42a013401c79585b91e65401e2e185d70b9e3c8a802cf6306a6117422f8223096e008426d8502a0071254277843e9efb126c7be5001809e01341b481009fff06440ca83529ffb124c011805f1ece19527fdc8a3116916ce24c806a8b5f16cc23f85ae9ff3039c28148538e560fe442947ad8e561eb27fbc3c10e9a1e2a7fac73f0e461edc34287989fe70c34064835f065d3fc619e833903553fbe2f0857e9fdb206443388869fd70d8c0254fe991ae22c239cc7290e713f9e1b6873886eb0c2408283749fcb0c241ba48e591ce23926bccc95012635e27f1c539030e04227f0c1cf08613f7e04d81089fbb04247edcf6b101d3f660758fd789aa14127eac89b11aa21f242bc8e710ad3f4e69d8dd9011232aa428c2290c410c1e42883069fa31ca41b587388e6f1ca439b4fcf8d7e1aec35a8f3a9f9b1bbc3c64fcb87fa1a8a7e4c14b1bcd0c6e0a48cc4860f0c1c18d4fc78e561d1c3d44fc5861a0f241ad8717065d23067e2823e908f230442348cf91a2233a199c30d06653f1642388c111a5378e186835b065d214642888cc9b7f36fc09a8de29f8738ec69081271ce53f06394871106c21cda7dfc5f10c41214646e885090a71d4c3d6480d901a214c19b48ab91ce22aa45fc8c1117d1bc637883529f7b1c6c1984fbb8e560ff43d687af0de20ad41a9432d861a0cb2198c30d06610dce18483729f731d1c3d54fb78c663eca7dac16703b93ece0f1825e9f63243c28f89068f27150c08d432b861a0caa3c7c7930dbe1e3a7d7c72f01c613542814fad8e521c344944fab8e261e447d4c6ed0c1d3e8e3948fa29f4f1c543c84a5f8e52297a7d2c72d045a17dc30f44358dbe1bbc27a4431886a0ce42184fa386d61c3c39d4fa196c62f243eb8bcc9f3f2d9c5ea87bb17ad3e760b384ef0af53e6e050811a9f3305ac0324f9782c60192212c425082a0d4a7cac2a11f27127c0334f91868e10b27c7c49d02e2019239ec3670e793e2e3948f8a9f1b12640334f8b86d61cf2536c29300cd29a6114862292530dac39d4927924e24a4497850b126529961b6873c94bf0db439d4a5794ae29a4536850b14bd295e52b8a650a1a296252bc5130a3e295a493c9251256143449349258a26147c4924f89846217c430f4f878e1a1cd27c2c07d00fe013c02680eb07f60da47b14f8385621a8a7c0c8151eff22e444a4f7d8c6612127bdc0fb019d210e45188429ef3151437c47398e161ce27bbc2af00fd3dd6027804d1ee70da4127486b91aa21aa7b8c01d009d3dbe124804e9037235440d4f6d81f20d4a7b5c8d510593da641788d710393d9e45a88a3102d3d962a887070ed1229e45488a6817f02fc0104f638e5a08a41a94f6187f21d4c1c34f5f8982020a7aec20300413d6e24c84409eb3038c2828f53096e00dc024845c9eaf0d940e581009eab08a430f4f5381c6140a7a8c03f08c1) (q (ReplayFast.packedGroup 6 0x412c20285ab02fe03ac8278d4102763f7c1d88d5106e2057c08f857f01521ddc83c4f15893a11a423882710cae22bc46a882d0956128c2508f1518f231ec7348fef0eee1db478b8123025204ec7188df70a8615ec2748c7598ea1be278bc49d09423c5a7f7c4a3095639a424e84a11cb63c5e7c78df7207205fc0328fdf02be38c278ac49d08d211c41388657115e235441684ad0946128429e8f15207a3c5a7ecc1290276370a78bc4a11f1e37f481c813b02fe067c7ef8e369e2b12b425184a1187239bc825817f033e0684705904f1dd337340978fde9dc301c425784a31c9e01c462fcc5f1b23128482b4c5f895a128c62f484b80e212b425784ab094612843ac8d91093a3b846c8875900e212b425584a30942212c82b8f309cb7048c094857f0a8638c2425c49d04e212b425184a108e211a429e8e5b0afe15e4737812302e2057c26f84051bfa38dc04d8031207241ac0bf8067054e3f7c41688d5115e212c410865505d208dc025828701e23a840fa80b89b231d6403884ad095e12ac25184a1092a3644770cc131b3e369429e907c9b2301c424a8759095a12ac2518d910942396c62fcc5f1a35393e64d80911abd364668a80911cd1317e0488e6e898b037c8004071898a3b940388edf094a3b8c6c88ee10eb63ba462f85e31c9d3c3e2ad8ee7912221fa62fc4c51dbe129c2528ee31dca01c46c88ee10eb640d477484a91b063b9c62f84a11c9e065c82d807d0b5e15148284e619162235c43f4d91898a3b7c6c88f991c9f025c7274e5ba09606848324d91898a3b7c04a8cfa9a231254688482391ae208a6aec3490855344668885788c6b13b427386349a2313b42739078904b23244124d0d83c6085a63ac63b090931ce31e8c6f8c761be2636c1eb004113160388759094213146368f091a2209c43ae8c6f20ba01da41bc8d5106d31be786849d094214f42ef85790afe137c091816b02e2057c72c8ded1c56101404d8c6f006240e4835817f00ce0a9c7ef882d11aa212c41082e9046e012c14380f11d2a0c6405c4c6f8bbe14f463584a11b1e12d4785904b0f3e3f62636c071094212a425384a51aba34347308c6d012e396a636cd910eb2065c040807d007600e4636876318ea31cc78f8f0f1e4131b60cb8c6d18de3c5478b8f0fa01e0b242f1879f1002076c1b683529cc33c3c3b18f1a9cb739843b18e5a9abb13147cc8d5c9ccb14f47f74d5d898a127425284a7095201c43ac84a1012e39846ae8e631cba41143ae81a120ca399283fc031009d20fe433883ea0fb412c3cf85791fb33f642d5507b82e2160427884e920f318d424250658a7a177c3cf85790b5633563978fd68c6b18dc31a86f8898b01c42628cd5012a344282dc197203936463ae875f1e25344678487631e0534366cb87631b21335668687631a0d131603884a1098a3354688905a9b33099400e80829a2336643ac847308de11a429e85e10afe15e4091816702aa137c6888d051bda38ac011809b20ca017a688c4a920623442832c80f10262354464882d104a04341cb80ba99ab128466a905b80ee416c82ecf050966415c6c7505b894a417266ac4c519aa41dc818c4a11e3b065c81c4cd599aa02546864cd589523354688c09519313356038875d094e11ec2508197012a344480e8d0e898b419404a809719a901de0398f0b09623c12039c4a7094a3c72038c4c51dbe41e4262905b206201dc23884691e12363c32b8071096a01cc25988af11663c2c78288d5117220b444a8f991e0641ec715815100c615240a8818f0942407408e878f04a6283a83dc47308de11a409b8fdf0212157c6f68e2d8132137c0b18e2ca0f3131403b90779a0a021c6c750758a920472839c1eb04c940762f1901ca0e31e9c2d8506f8dc21bb43c850678f3e1a92831c70b0f213e7624a8f9ca0c30a1c035505b80ee1314833808b1b1d40961438fb297df078c1094077898a3b7c5f784c5094201dc8308e590276050c8314077898a2fbc818807720b64094250807d003638ac82fc15120be019282dc077098a40c4081904702fe065c82d4077894201dc835c03100fd01de823906b20ce1014262903100ed20e607881bc80ef01dc153817f08e211a47848e2b0cae067c4588f0511ae20e442682e9046e012c07885c5037941ae82384c52062419c202906aa0db0d94215506b894200c403f83fb054e040c0bf847108d231ac7848c6920b6195c0d088af1162235446b882d109a3f7c1748ded046e0af48375067898a3962819c5bd0ab92fbe2628edf098a2fbc8199047031634140998e2aa0672fbc6cc84c5208e40960bf81970316416a704c01d2075372e239846f08d222bc45a88d5114620b440b8109000a017a5f7cd99094240cc45888d7109a00c403e807f054e0fec8128dcb20da12c48358e090336419c202809102760ba45f78bf11a1e32bc11b82c720df41a4025506b8252419a812c4a1006201f46cc9033116a228c40b88b111ae213445788d5105a41ac812906d09621284018807f20de0b14687506f8122419a836ce5d01223422704d06d1c1140960cf902520db0244660506b894200c403e807f07f60a9c0bf847308de11a47ef8109000a017c66a8bef17e20b1465784051a1e0af417484b1046e342402581a120d303f41a95067858a398a819c47108d2195c81980911a19) (ReplayFast.packedGroup 6 0x3c8248dc6bb0d7a3c32461c8c31e12129c78f48c38d621af4785484b8a92067c42548b19162334c65f812b19f922c645881270282388a458ce51026a381a408c8d71021225644a8137029234da44acd43025e354a431c30f1ec1212e425811a909b1d443d6482d8ec6195a12ac25509091e9616083528d2700c40254387861e0fdc1c3446f88de04fc094814319891a461628f5e88df11bc0a58137197511be66c81331c1911a6238846f08d21d8c46145058e522992239c30f070d05c631e86f880e301c42518473094205c42578d8509563bac0cb84ad0d263bc2239c17100e212b425784ab0946128448d8c131b3e36946d1884d031e064c6a88473024604cc0978137193635046ce904f093a178429e857b0afe1c54274878b0a0a1e942d54473894612bc2558d9f031e35440bf8271095a3694239847108de11a443186911b3a1d8c32b88af1166235445c882d112a3f7c084855f1c5a3502348c4a3095e12ac6cf84ad1b4a218c0c78d5102fe09c42388469093a05ac73287590cae22bc46a882d1fbe1a42431c18f1aa2064c0bf82711826128423884691936372c32b87590eba1d8c6d38d9d0bc61e7c29e85ab092a3f5c2bc484d80e212b425784a3123636942558d9f02e21284426812310c6326c4588d9d026e05246a890371a81218e0918133028a052c6a88d41207e3672426c071095e128c48d8da304e212b46d284ab1b3e05c4250847108de11a44268c9b116236743b18657116622e443188950aba157c2db8c5f08060ec41da83710c7226cc6b683191a82058c07d81d498bf07640b184e51a8126d61438f8c93670a1c45ac1e304c522c68259042909b09c4166847308e211bc23489b51b3a1d8c32b88b1116622d446b88b9114621344318895102e15742af805f0b6e137c01180251a8235b407d81db08060ec41da8371062a034c31c81e3003626cc13249b5894211cc23884690bc214f482590711b4e1d7432b88b51146205c02f8023136a059c6a049b98e5e1412456c8d11159246e0b880710942415c48d49b583b207541b2842c936309c474f491b895a12ac25184a11e3a3cc20b8c071094605c42578d85095a364477848c3a09a195a3eec8c30db505c603884ab094611c4237846902e21f747918f2f1cd21d8c0a1827112351f7603884a30fba12bc78b8da291e718e435247dd82e201c425784a308e211bc23482710fba23cc6ce87630286246a479c8f30946067c4d88129028638ba4d8c4a120ae26c24d9c04b054e08dc17449b184e212b4251847108de11a44d88f2891e709c425784a308e211bc23488f3208e36744d8c7631237195c45988b9112a17442ae48f3824604a409d81431c5e40dc6fa47dd84e205c403884ad095e128c250847308e211bc2348e671abe39bc3b18657115e235441687dd02fe067c705813720b1212e00d807c906f0b1431c8d988fbb01c425184a1095e357c2568e6f0d270b1404045678ff625ca0b8c84b0ace17ac038884b18be16dc25784a30d2610140b88da30fba048c094813b1c6a3a3c6fd47dd895e128c6d184a1207205fc0cf8f8f1c6a20dc6fd417180e2317c29e84ad095e128c25081711dc23692348cf8f1a8105c6038884b18be159c34985b7094605c4348819f1fdd1a4609d8129024609c4202853d00e2128c250847108d240bc348875d0cae22c446b88f30fba1e542da8f8f1fb21e4c05480a50a091a466ff903f1c7105c6038884b18be159c16684310d26101429e849d095a128c2508e5b207205fc0cf859f02e226dc4d9848508961a444da4171893a16dc25184a102e215d448d875d16d22d64242844b0d222d9248dcdff106e38e20d7ca19035e246a349c53d093a12b425184a1207a39ba2b3c0711096317c25584a30bbe39a42b3813b1f1e37da2b3c4a30956177c7348405095e367c63d84ad1e620b34774817f18f21a4c29f85670ac614044db89b113661fd428689b898f3177c3fd87f907e210ac19e8365034e141c0af89d11202146c4f746938bbe31ec63c85b709421a4c0b890450fde26da349ce69093a12846fb88371c62057c4db84850d2641aa822c49d20f520de7ef80f3105a20dc0de4ee98956128c25790471b3d396e79e86d30eba26dc2ba8b68909701c425684af0956128c250884b18be396c6cf8ee91b493fde250903c9dd314f47704e5b98be127416684310956128c250847108d23ba47998f2f1cd21d7420382710cae22bc45988d5117220b4431903902fe411409181290276396c7188df70a8602842bd806b023e1c547fb5045895612b42518f31094211cc23783b5062a3b842a18e311fbe04246fb809902e203542b489ba9dd33ba481a4e9f84ce09a48248e9ea06b128c78bc4ad1b223cea774c53d18be128c250847108d209c47748f150cae22bc46a882d207205fc0cf8f171fdf3e3c7ec4f17893a12847c7903d095a128c71b8fdf1bf93c5625684a309421d7482b8f3c9dd309c462f84ad0946128423884691ce239bc3ae8657115e23544168f1502fe067c7058f8f1dd13c5629e849d0b62020434d848498bf12bc2518c5f1c9d212e03884ad0956128c250884b1e5e3cec736853d01223464770c49d2079212e03884ad095e12ac25184a108e211a4138884b0cae22bc45988d5117220b44318ee1093a3c546098c111b3e36946af853d0f3e))) (q (q (ReplayFast.packedGroup 6 0xa0c33950c390ee2272860c497090942fe2a68385023d429624b90a4a17b028c26e50bb803e085285cc6330506097a85bc4970c02181c21e84c70b02197c24250b5858a3b827efc18b1fbd41660969058a167127c1478066a16322742c948d188ba234422d50af897601fa82ac4c120a942b601890ab855e01ec0dfc031037e06540c890a991ba012a853c49b0ef619ba852c60b0881428e36484b90c5a00dc24b84671b9610fc027845b01fe03e47d790050f4e0ae435248c7806e125c2338dcb088210fc0278601048a187c463429b85363e32850c60b0889427e4038805213b1d1c3d8509b87f21d4c3d850998be2187a84bc479090219ca84ac07d00720d4a849c83108ed424629b810ca11f14d42ad4f6d81fe3db2823c535208d231e463845ea11b125c305908b88ce1102844c3f508e5421e2c988a110e1421624b86070cee1c5422250838cee420638a878ca0fb19dc2bb8444a0f70a4c03150738f3e16aa838c4c120ad419604d81310211418e3aa8386a0bb0d4c82dc0e501d2008282cc09b021141463ac8658a09f123c3ad86bb0cb5413600d804ca097110421f90498e32183a823c5b90ab5411601381ff0176410e2fd84df088940de127804a9153120c4545035891e1d6c35d8656a0633ebc22d50279112224a811c88f0ab540764d8804a9ffb0a1c03148b7905222da7fcc49900c93fde1408f8c9feb099c7c641ef8246018a00cc0bb03de00627f7c4830d3d3f9e21481d28643006c00e89b10642085c21e80d29fc710a40ed4fdf829e3e6a6e5c0371b953f761588fbe9fb314dc0854fd789d61be27dfc4290d960c0a7dcc85f11e13ede0a3802300bd3e2623a855c91eb053c47a4f878c0a183437c4f858a9222a27b0c0f911b9396e01b8e5a802f3dac29b801702113d66124832c9eab13942ad4017802e202a7a9c5e30d9e3cf612483049e5f03ec793c24900952b762098adc9e43125427784449dbf14e44624e8f85560d4a492c4b908b523de260903885770aec260808091eb028406848f38a7e150430286f891cf18e481d902304c12376122824d06a5236e25d803d00f9235e24a844091ab00dc70548d180623e12464c0551ff9231e26a8f58918b008c74748b984fa3b7a454c4bd2039228e25e907090f301647f1479b8a56249230bc7250c2d1856392861486ef0c241bb47338e421cca3ccc7230f35114e391879888a310dc229410780b2041a086c0590219042e02c810a889b10dc226444f886e1142084c059021101d602b807480ef10dc227405f80aa017a039c07300ed21a626088f280e7128c039485f90d2217a433c8d110f1006643380189067219c419482990ce20a240fc867103d21de46b88769083235c420453b915214ea41ac8a910691f7646e87dc9137237446d485991ba2162424c8e71091223645188f690cb228c432488b917223d2444c8c9111521be464886e89a72354269480b91aa202a404c8d5101121ee46a889a8db7231c36d4879918a1b6a29dc88d0a75134e44484d288ef21ec23b487790f211da405c87708ed006640580189013202400c4f1f8e523f9a78ec3e91fe9214639688509e37136c7fc4f178e563ee278ac36b0e6d3bce3968fbe9de31ca47c3473d8e521cf2494c72912513bbe3968f8894d31cb453447a98e561ea23d8c72b0f611eae39587aa8e771ca439d47358e521cd23d7c72b0f5d02ae18980aa865f0c3419746218e5a188230ec72d0c393bae3968f548c3f1cb430f46238e5a188a774c72f1ea5140639785008a131cbc28445038e5e140a283c72f0a0d0b1e26082c69dc30a247db4edf855e062c04084811f653a7e01e84bb1eed228645c88a09d1f0154096809b1fba017a733c0370492396e233804e9ca309f47d94e3584261c6c6f14e2d892a13b430684449c1b12e424244c78a82131a705c1e30041381e1268245031a06241a94dff806e03ec6e5c4670099369e2fa80209b3f0d4c6ccc0ff049a012a6c8c79713ad361607d8b658d2609341228fff16ca074a6afc4f908ee113c43c88d710d9354e23c847f0af534de15983529177228c45d4cc584fa0abc0f1825d1f66120431e8387010131e63cb868e98bf13048134b659ffe104c1778353007201ea42ac0fb10a92b7621189b1806626c2532c41305720c0a4d8c03506a5215642a80d0923714f425e903c9187059c07d84ef01a2092442ac01b0095212e31c82b104bd169e3b1855c80c301842d380711dde1aec77984a11dbe12b477884ab1dd61aac69b45a780e2128c35e8ee4858f00ec163807e8897066c1a9406180e201842258d9100ed131e29f86f880ef01dc25584ad1e61112e25184a50d7a3c6a030d03100e21284263891b094629940308123027e04a409d81431096317c6e18f8f1989018603884c71236128c2568c790d56128442a88f3094612b463c89b114ca101416684310942230c3c78aa113760b640488add18be1a7434d806116ca121422585a716b1230e532853d1fee1274461485580e2131c42a891a9187024462f48559e2a40d2263c4a100e21aac69b84c700e2230c2568f36866f0cdc43488549a6f1e7c47944c7898e01c2669c80320c62012662cf270d763caa417c8d7105d23ce16288f29977007c0694c9b8c7641ca63ccfcf1e79317e68c86bb1a39299673686bb1ce1246e48d8f090d7e) (ReplayFast.packedGroup 6 0x317c7568c4921c23aa45b28ea50a6a129c246805502ae37548d184771efe3852624c6271b3e3aaa5b2c16319d2025474480891ae2312462390ab16ca42ac0b18ce9011235c48708ea9012a3a2462f8ead0062468c6248c4701f203fc69b85c109763a5c28384f9139e071c2f2807b1d5e3eec6c84d9f80623124623862505060abc130807b04be0fdc0c881e71b3d42ae0b18ce9011235c404a8e890062312462390aaa0cb14dc8324e918c66098a0b1c16323653856272904682c712640b18d7121c23aa474e8f991d4a16ec29a848f02ae37548d1806500ce05440b482671c2a3a443b182810aba3a2444b888f0d7a3fec7b5865720ca189c0bf88f71d59058e74e808f1fee3a220abd0ad1f1e3a940ab8ea9236239040b1918f21c243a40318d711d563a743b1808f234d46ce8598eaaa36346c46b8808d1d3946c60ab8ea91892311c01884bf226601f40d09115232b3a2404b8e9ca32710840ee518fa15a3e5c0b191a32326465470a8d710142062c82f4157a15a3e3c7528535234616e474e8489094a46c40b7815702c63a4470a8e4100b2060404b8e8905363aac3b1855d111e005c3138ead0562463a8d8cff9215b33a48568e9ca357203c02f50ada356312462380950112024c7448d71215a39028d7c2af00f546ae6248c471d3a025404480931d1235c46c28e40a34746ac72091a3024646bc67480651f1e018c23c8ea51d3a46c4744808f1ae240e40c58e15026e0a2c74851b19f1e3a940918063052e3a4409b91351c2946be8d58e412346048c6248c471d3a02540448e891b0a35c2854c0fb0826107421190d31362027c85451aba35646b667480931d3946ae8d181231f1e018c7528e9d0286025c8d3ce91052e3a228d1c1231baa468c67491a71c8204f475291a9893a01928d3d1a319d2375409191a71d4a05240988e911c2a3a74032806308f20a5c744808f1ae2062c81c51a7a3463e6467451a5851601a28d1cdd50246051c096814502723a9470a8e911c82468c8d2818b1ae2022474e51a5883a150c6248c470f2604740e9801b06f63a740448d7100f60acc7b651a39d12025474e51a181fa0c7c067519f88fa11ec1be919d823e466e00f8262a333013402780df11b946568ca8062a32f0df408f51958502465474e519380c63a748c98d71050246560478e88a327127475285371d3a121c23c903920d6018c8c9855d0b76175475481971c81464e0bf80310a6e223c7b58109013246461288020a31f02346b8918d898241aa62fc0891ae219e60188c5e8ce319c423e8678a3170084806822b06a51d2e3a4874b0909462616481950101461e24a8484a30b3eb47d1844290072014401870b1251460e31c8e50a3031d147f2517f87da11ca857c03d215d45f639f8452a2f71c5c3a6847306720fd4770832c87ab0f547f9438782220e1a8bcc4a509a23f542c851778c5a19d28bac7470f5940ce29a9032a2e714f425e8484998b16ec26842bb855e18e42608c5f0576121400e818b20c640ea45cc8b9198945c63a68262a2df0a4c035516d87fe1ec28b5c5d30d6613428b4c7590af1459e31287590ce9459640588af0cad455629e9154a2c705542a1857a9faf120c2bd44f389e63f5a839c4bd20e5458623b8f7f0ab1457e0a7818f1f35435633c86730e9243528aec4bf032e01f2893d0470a6a449a318c5790c5f18c431784ed09ce1be28adc429060945663bd8578a2af21bc4405155897e16b28a9c53710ed45462fa85f10042117c22e84b71e35453e25b845ca29b15240d4514b89be14c289bc71b226d45268618592a28f1d3423948d188ce23428a0c2812281451669b9143834201f28a0c2af00ce01fc23e801d04bd44fe2a3863d090944f62a38545225144ee25f807ca273055c032513784220cb289ac1571ff144ce25f81a3207141e625c907891a312ec01b88d0a2630d54399512f8afe15ec38a87490df144b604d90f8a25712fc0cf90388a9b15342a591298c02181c37c51279efe11da858c82f21611316262804c84ab41ac29e8254a24b1474285807682bf057c7fc512389f22de2890c28100cd447e2339002a22b00c469b88dd222944762778f2101a2035438d80fd0659446e27c8ab6a23301ec0cd819d11ba445e1a9911581fa1a4a889c0eb0a0d3dde0188f76a2231b3433a510f8e26183a886c4b11015442e09385390302164c44e889f105e21bc084800d00ed34de03e8d3700fd44261af832ea20f20a444c510583c60a2410a410782fe0dc408347a5857a1e92881c1a103460d4a69bc3fb1a6d440626d89b8a11f16fc84750ff82b6028408f44fd89fa137287ec209004143ee19c81a6a1f3060429c8108a1ef00e401d8352a1eb11ec2a6854b21e73e1c222444b833a112a878c0fd136143be00e8216816f139405b50ed80820d4a05bc0f3016d13c624d878109e21602875c1eb0bf142f685e86f88543127c150806aa1d3127c1478068a1cf00c402650e5830e2312871c363049d428e3a68386918f428c46350e1832e12fc81c50df89820b1c7ff9038a1bb17942bf50db86ba0cb286cc1e70041435e31890d58c5e1be2869c0cf01a21c7419650d18e360cca867c09b025a21e2866c6cd0ef619d2865c4970c160a5412484450436085438e801d009603ec07f832ea19313e403b50c7898e1be43188484a18b)) (q (ReplayFast.packedGroup 6 0xdf4131465d8936120c32e858099ef1d643284ce18c02181c263857897d3078c12e4b8781c64002552c0a909b92a4638a84f4951f1df43384a898832091c1824a838a7a177c8ac4a7f8a7a3df24b3c0931ba100fe01f90ec924f126421f48e799760862462c1e3043110be1b2842e906f038c4dc46c7a1de012a34cc495088901de25780768d2f05cc06b465b893a05d403543a99372453c28140c3818600821d0c3a507520e64578439587420e3c4b1838b12cd0e3e1d0838f072a2a02329c09b004604347ed805e8743259453f83a115210f66187830d07b115a64998cf68997132c55f84cd1549132e26584cf154d0ee60b683da868b0d145508a8f07162a5a1a2c34515220e5c540434587220e8c53f42bb81be06aa0b5c0cd1cfd038607080dd004103a6329846d0cb502c6058853f0a8611ec7cc80fb01f202ac15d8445087e0114705802103d603a43bd87770c1d03a62b68345016215042a1857d01d205ac0e588070d321b1c47342bb8a8614fc05880fb01f202ac07f8697068a150423f856909da249c40087fd038a10848bf86c7207202c434b83b905760d14074854301f63e6429e8533118a20dc5d749278e561e8442889b1004123165d7871f170e30a238fc71f17c2023c5fa471f810e025460946978dca0c3c1dc82c505623e641c342c3857e0b0c1a9456d82da1dfc2be43d982da10843bf83d8868b0d1452f80b0870f1a745f443458e1e1c340eb42bb857e0b0c7b641d788f611120b5c86322fe2002074c4290d96201a058c0e90dba11fc2a081d702d6415c2b6853f068a02c434b8e888163075c0b6856d02d611fc23d84830a8615040b3905705760d141c382cd01d215ac29980b11c5a0a92058c2cd175e0aec13181e3124e021c04a8eed092635446a08d6d06322314058871f1b3d249e63680b108890e1e166848308f6099c1318a8303c6338c5d743458a8615040eb816d057611ec23f848302d6415c2b68387068a099c13082b11506249c5d74a838d8e45da1c3ce2d01d10d1607486e108fe120c2a1854103ae05b40b3816b20ae15b42b5853f0a7a0d141c382b10d963efc35182291b961882491cd03011236321c3cbaf054a3f4c058838712462a0c0448d69063235d2541cceb06323382491ceed06323a0a1c3c2a50e3e076c7f8832b070d1c7e213832b0e3e2a3c54487f71d2d02c638d870d01620e1e5438a830a422412058c38701622ac42958aaa870f3ec448543458dca1b748948e8881d311fc2a081d702d6415c2b6856b0a7e0e1c1dc82b1068a03a4744892322522fa66278c0b01122fa2491c53f0a821a5a34ec69d010e025460846978d2e44a434ecbf3011e2f7a34bc087012a304489443458e5e1ca43cd40e988fe120c2a081d702da059c0b59057070e214413183b905620a9434b80e903b6109c2b5853f0a7a3e1c1a2869d0a121cec3cd47e581ce008234bc38707720ac40eb816b02da120c4288263054a15b40b387e50d3a1a5c6864851862207ac26347e59bc60cbc1b086988d3b14fc2a1847f006e235480680ab01ce3aa4263469788fe120c0eb9057070e078c13180e90ad60ee42b6869d21d624a434b469d8a7e14f42638851068a14240ed87e50f350ee66d1869c870f150c2a081d702da0aee1c3917f03b5075e2a0854308fe0ee41628da323260aec0eb877b1d12418c491869c9b47120c23f892f8e5a1cac35443b98a8607541dc8da3125e418a73fc71d0661368e1dc853d0a860754241826304c20c440f582c303560d44263877709da15f2493cb7f124e33aa636cc8d011e32c25d7cbaf19ee328c0478d18975f2ebc76480891afd2ebe04a80871b452dfe13d82791cfd24ce4998eb504ea3a2a499c26f04d63a4a1dcc54303aa0ee4074877712650ee683183b903b92dee82d81aa96ef039401040e98a8614f475681ab06a203a407291910d3924ce0ee85430a7a11ec2108417085201940d5835101d2039401081e304a20a9434e89231d1124be2a1853d08421dfc1ee83db0afa0c3438e83f703560d4407480e518da131a491c7770e3215f248fc3fb07ee40ea48ec92b123a24bc48f8513124524be28d851516fd24764958b77123a14ac5bd492b92662ebc4958527125d2ebe2968529175d24ce28885170a3224ca756c34b07f61a72755c02b095e01d2754c6191ea13a960478eb09d3b12942e084d099c709cc136827119c53a5e3248a8a9d13120c23d86c70cdd314638191309897215c46c4c0d895235da5c5c72d0e561a7a5c3cc55184631446068beb0916439241bc48304ce098c0f181eb098e20dc138827b124f09dc6704837989609cc5f647e5890611fc3f287f70d3d1a7681d8c9b0622131a34bc69d0d2e1ff23cdc9270f3620dc28a850f172520de5c58521175d1e6e292879b0a362e1a15dc5410a8611ec23f82c50576075c8318f9911cd075e0eb917f106d390631384a7101537563cf90209b3f05fc0ed45838a6a129443b444f8056113a2bec57d08f6160a6c8c0e901be01326b8c04d009e08947b9415782ae39048ca8d711f1a0a046b8c157235a390262fc175052e01a20abc1571d3931262498f6700bd311e20e830096cb06640c988dc8f2705543c9447789f201de015807682c715240c785ac82af058c6748c47011235c40ab843711a23a5a0abc16319d2025474480891ae2) (ReplayFast.packedGroup 6 0x4a6e138876322c91b6e1f987ae8a7714ec36d5191813e4642948c05925214a661388763252f189c32b468f854e1a3a94ac7910ffd4a4e260872b0e5a0b1431c86a8a187016429c90c324d5456624e9158a52314dc720526fa4de1342947cffb01d14a360528020a517128c2528ebaa5130cf412740f781ee027c068528781fa0c7c34b52858496090c1a9528382b2047a93dc1e324f54a06010809f0f4949fe07b809f01dd49f60f1811580fe120425f802104ca01ec072c0e5022949ee1428f50a4f31abc76d5277836e2d727a7c6b71e9d49d625285c909a1231614288c4807b12ec01e482d84e220b2939c287049d49c629b9270a2cb189c3589164a4e304ac2ad526f9c8221f2936c5430b0149ae0c085390b2549a602c853921260492809cd750ec6404a034c28b00d1499e2a1811ca29314d42df9148a48f016492352258a924892897c37d07b541ae8978484822b0fdc08a81a69b2300c481c8d9120d543fe2a190fea4cb00c480652639f02017a8a1c0392285498629b81350ab9497e20e83dca4bb11ec241867488c300ec69b403d8e5a1cbc01e8460a4b7062c08e465d893619c432e8676a4b3129c35985d709a1495e15b819500f5495607d8692a4a70a643c38670a18b18cc8625251894e128c731524f9ce6051c6e750af96ee42bc15b82b311b612ec01891d70d26403407e9115243e4936396846096ef093485782b70566236c25d86790062403490f84610e5a3e945bb524b853246b2863c49b218d423e0a0908ea493126c33784830af1486623c9218a48f14e440552458aba490e29b85351c61451625f80312289490629c8181021548fe31982af04c148f631982af1cfd48ee189830f023d48e60bf87950b2948de25f819f00f946ce02f91b3075d48d6125804aa46700c4829508984c6422412f5231843245ec33b48c586462312917c47b245b120c33b522b897e065c04052298bce0762913c4bf010548960508120a44711e42408676a4431c6c19650959ffe425290fc72f01d60d4a90ec49b0f0e05b47324c79896231e25bbc03116ee23728ebc0f70d25474606f81008c2f09ec30b51518dd24542885c4ab2215005e02c801687433f1c8eb438f87420e3a872c53921c9194e09686529c83122c720516b894e45aa3d1c5e30f452dfe3e491d088ef12bc23b44d384e62dfa058c5e5016110e621c84d2a3ef0a348fb51f5893e47d28eec3f123b9113e257844ea3770f9c8dd4d51850a35422b6c5e50ad9317e24e8c5ea2f70efc8bd518187ce46028c4c4c123113ede2488fb69f0b063c7c2429d893a0a728e7c3c9239d378e3198de2a437126422250eb8c7643aa0b5c35f02d50f5638b83d49e371cbc78d4f158e1a3c5290cc4810ce90c9637c8325043146b624d91aca42f107418252158a8605542bf5213838e1e4a908c78723f5483e3198674a41b14d42c9520b89be4812904c2b106013f6e82980fb029e3d8456e8fdaa40f0ac473f520581f623d27e5cfcb0d3d480e0c6841303b148062f88eeaa3ff14f4443c5e10af520a64148886a07f056c81f51fd8a8244a28fdc54302c216027b0d1fb009a3d8402751fb806a00cc7b688dd00a547e60c7854902a6046a8fbc63306f209828fac2a300cd47ce2e284f90956164a1b6c36d0e6d47c611b81faa3df11fc03e51ed818200828f5c565090944b629a855c824b049489651e98c7209828f3c70f0e69479621b85350956202a8afc54922bd405e3058295202d478e319825ea143125c85051e18cda15e2831c467087d045e08b9062a3bf1354280510d8a6a44328eec1c5085d1a9e1f3874506e63ee422946a18d4e12043504d6d8b7639044478d6ca3b7028408c50c9895643228ecc4970c1d475e3d7885307e60f6a8c1c2b123051da63a1876891631c143a186490ecd11be23788b0a3ab1c7406691088dff1bfc8e9c3590e6546de1f391b6a3a31bf439951cf86b61fb638b832c8e731fb41b38738a39b032408051cb819205da8e4c16d2379471e12482148e171c2c39a51c591ca45f28e1c3fd0f5d470639f8798a37f1c3452f4b6596ca012a8dec77f0afd46ee3a28798a3730d7438d820f066146de3a2858d0f310d8638883610e7546d61b08711065946ce6f88814a3631b343be8674a35b1e1c33a51a78926017a82fc18b02a2417c032801b08f201f26c8c3fb009a013c6c884c501fa08941a951a38e1e297a3d1c7a3033216c27b4c18710f23da4755519f831623da8cbc31d0496084a14ec175053946562a19196a3271e1437c415d8a8605840ae519186a61e941bc825ca31f297c0ee415d86fa0472034c15d233e01a214ec29d00d545661438066a29f1fc40ee514186be0caa898c38304b9160e2448582a1db12242e684d0a1d313942984ee79dce1572856c27500bd37461408dd0a15700747d2845ca0b700dc22e50578be21872814c031049a09147ff807aa04310748144fdb831a074a0c4c0a50312046a7ddc35d06553ec61458f6782d2018a7a8c32304253abe1428fb29d5b059421083dc9d53090c0f082129d2f027c07b80d29d270a7c3198d508c07182430186f89d17108420e86d48c2f1d8c3138c488bdf17bc30b4e89879a1e3a73fc37d04c1378e14488b49ba3019c23c91409b47127c15180689b3f14dc09581089aeb050c2df8d6d8a6a123c2d34d5183c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e149aa4edf91a2342c66d803100fe12fc69485c900f6129c26284631dbe13443559343262e34049a68cc9033a066c46e933500953b7e69484f9196e336c07984c508c605fc43f887d104621ac43d90c9241a00346909355107e0a646804c3f82ae14c44688c3f1b9f024c72f4c3f85d614c415788d1006201ec0bf807f097e12340498e791b9e39d42e084f91dbe383c0ce819b11ba141c0258a0923a24cd41af82990d9a39542f58b7786322c0a298c5311a2d20fe2628a0913c601242f5890a8a630bac46880311cd63c1c6fc8f350272125c157807f00f612fc0bf8f2d16ee11ac26280f323e6171427c8463113e22948858889107e38cc29881bd033a066c26f840311ba111417d866506052dde01882af00fe12fc796807b02fe37e476f8e33033a066c46e803100f6067403f8481050639fc17f82fb0d9a4cda4f1c48108f24332175c2eb02ae099c468827904ee278a504c04b229a0bea4f1c627196e345c6858d01094e122c21b8f77055e120425f8e7f24d10bae1758156894320bc44e91f285d719e42508b77049a451403982450c4e00c44f1848b0d5e30fc65b8cdb1a1610dc934844b00f60bac17782f1141206cc54e4c3f891609348a2824500620abc61f807a93c71284126914516ee091431380311a2e3c1c6fc8f2d004a124c21b91ab1c66112c8d744a18062013c2338463009603c431382af00fe01ec99a84a1097e05fc35589e30916452c66d8d0b1a52176474e84f910fe21f44408fe910f6222496f920d0a6217ec8a48d20a297122c31380550126397c73a84371d3a13e42e0887f11023fa42c1888925be39cc29885fb2293137c34c49e39a2e39ac7838df91e5a01540128493027210dc27c85c500be23248a488130bf63c94444914b0d31266624a857e83eb278c4ac81f513314d56013813b063202d29a9c4f917594d460718506a69f17149a6c4f9030249ac29c8129113a227c417886f0f0a0422934cd2919b649a4664534b897e3dda85cc2af21714d263cb8bbca68f20bc44e8594a68b040402553438d6634ca9a0c4a7094a34b299fcd29196e049466d533da282014a99dcd010252336a8ebc12d1c453f363718fcc9b8b10a42f281dc9b7f36fc099814b1b89445e8eb9116a6733ef41eb51938532464a99bc42f00954c5e14c86cd262d30fe049817f1b9e39d476f8c3ea3271b3498f4c3f988230fc2258e0e8eeb00c403d8283247e0fdc8cc46f18eea464a373c6e70de14cd6018807b0606453606f836586ca04027f8cff103a513a627480a301a138d68a6811e87a30f4406942478492078c71a8f268483091c1208352a66706341bd9266a2630ab4898533184ea3bb2637c1451b151e1600690c88153150c0b6837d0772047c3ba8785003e02a46378262a2e302249985089a2e24222998c0851cd54cbe29287dea17b14942908ac093270e8c4c94f1f9e3e1ce40ee44f1893613c42c087712179498e1418674910f14f40b38886a067052c9319032a65b059420e81dca0671d7c8194bb38f2e2eca547c299151d42a6241858095bb03ec56e90a8a65709d40ab53298ebe1582993c14f019d4c961df80d4a6470ab48fb4a718f0e126c33b4a5394d629c43e28a528cbb1e1c32e50f1809e43c4029532184fa0ab417f5319856a4c62968c17325a14c7e20f8304a63b0c3418882129f0718e47c1531985720d4a8cac2af263105860b09194a5870c34961531b856240ea98cc27d05fd4c5e20f8300a62b0bec21486cea52b1b74373872b25294c4e0a581331c5d427e84f880312521b7c3d8530b8d5e4c2a988c7b326163cda80ac41d202922e645c841d055e0bea987c75b252d4c3613f884aa51f4a3c40b530b8d5a3ce2984d18302ad442638d9108a60f3dfc2af509380aa14e484990cea60b00dc22f4f3d8d563cf2981c5fb1e4f078c13e91c695bb2b747935301828a3bda7e4cfc91c014bfe13c827b1ad54bf623a8558a5f709f413152f58d5a189c97a52f982ce215297bc86b22494bd63ae814518914bce2eb86b909a13fb67f684d0a52f1ab494b52f1828a017a96bc41d25ad4bbe394872b10094bb68068f6ca5d71cc43ff52e9831e054c1be9074a5cf4b9c0ee520985624822973c0df03b14b968d18806a5c713e490652e18c4e1abc32b52df8c4e1abc32a52dd88f216b296dc17f1d553ed607d8fb4a5b33db480e52d785220c1230bc14b0c2d482613f83009937099c904417184ca326c0b8527fa4fe4afe28086e309aa03dc74b8165065946ae09692bf23554b565d681d116a94b4623c847f097e354c9688580a5a700c491a90dea5a31dfc2f5526782aa499a967c1670af9496e0aa854324b54b360a3875b18914b2e2559246a5931ac479b52c78a86048229dc67f0b21027604e809b0a753a661358e98a58b18f412f4d5183163542961c35b06a54b0621381dca57f12c492352bd8bc214f445152bb806201ea6a8cd5106fa054c241811ca573404407452b79cc2134295ac0590a6e45928c4c72f0e5616ba163c2c723121304186835b21294ace138876301d14ac610580d6a55f062c0ae52ad8ec604dc2ae4cc5894a331278bc7e11e2d4aae8ea832f0e2e15f2954ca6b05c62d72953c4d9004148d607f9234a54b134473080e8a5470fbc2164e71880e39c2950c627095a202a94fc627095a21da94ec7fb0861) (ReplayFast.packedGroup 6 0x2dba656c7d70faa1ef45b14a7b9dda023c6754a4199fa32b40988cbe947329ec51c82cf148129ee16982db14f5397624a91729c0301fc1fd807c827304e49278cda8273397469081391c01397609e8141196d390e87780509c831d141b94e378c1608526cfc21506ba4a144d8928c89b7136c07380aa98e309f46384c5b89be02ea60cc0891831307e24c8f96980349946458c1f011e022462d8ff71801322e6458d9e9b9f0c3418980fb264d367e9328bdf070d361625e90669a5b05a46d14c0b82aa302a0a8c49902a20192687c4f52435301e021802097c70a1c1a0434385163e321a0c34306820c44187825d04c618e41654bdf8c662f8a5d5cbab012e2f7a5f1c311061e2f8a57ac3a307222bd25f1c28f04c52f7e8068bab0062023c6034bab9756343c5ef8089011a3fdc5f14d0f807a2eaa5efcbab180e024c7fb8bde85270a4c6384ce986220c3c98d4c8b86220c3c1418e9098e3092498e4c3f93760e5c4ce4baba4ca2eaa618c0372019302e2a1923a9757302c0468c308023002c0088e4095d317ec82885788323050c0c84ae58efe3bb253fc5fb0ca1282624b81730f0e400c2778f21216e278e23f858092cf12242c1887f19890a5e14b8f8c91730d7c955483d892a38b434c85fb0c0a194426391688d1312343444839891245aa414c53f23f906060c081250a724d1a345c63321811a262e68fed1f6d19e60cf92248b93028494141fb891e4c3a0dfc14903231d8c2b0403d807a09240c8827d1171067686b8a70832300f401882af24f900f633c8191191606446e88bff032200f46388191033a43846438437032200f4018819d21c2320424680550cf201cc23284f90b820abc03d817f031630b429c8ae4833b37440c88bff033a06440498c40833b32040c8c031201a07ec33c819d032223446e88d0e832317240df81908b9317240ce81fb0cf223440498e628b9306740fd867911a23c2a0cec1fb0cf206745d588390d1219e40fd819d175606fc41c8f37088e01cc41485c91ba2337a2e4c6790d1613e423285c924d6227444f882f10de432400690f902463fe4698468b8cf21a2a41cc8390cf206740df81fb012639ea41cc1fb0cf23cda414cc3f03391dd6268882926a91a2e6e88ccc8d133744696419d833a07ec33c8dd11a6106760c8819c8b2b14e48589058833b07ec33c819d1d42024c721419d83f6067433c8595269639da2cbc4bf14fd1656049867926963cc20cec1fb0cf206744b38dfc833b07ec33c819d1cf512860a38fb71f0238520cec679033a123479b419d812604e40188679033a099c13c82751e763bb40fe82af247a0dc403d8e37248205fc29c84a0833b04e4012805f0cf2203c7b581251c6e204c412886b00620abc03d819d0336466446e8463141203cc864827f001a4d5477641fba4ca07ea256c4ad0f2e170c27c859683f737440fd42eb9ff20134065892683f70bac0df8689175642bc0fd8d091cba024c78241fb85d606fc34490af03f6342a0fec283247d07ee17581bf0d1242bc6e782eb037e1a240188e7f175642bc33c8e591c561dd40938181004a17147bb82af022a11fc240807b003e3e9488981fb0bd23c0c24881fd101e223c02f8833248a423c13382791dda1d6426f82611e12488c26e837f225107f629c84b110f6005c2ca86870d162ba20fdd0af175600c4157807b222604540ef801f1eee120423f84791cb21714012812709de3c8474f84dd0bf63bb413a81fb00be124c78482832252278c13041fb8302205c407881510863dac41e81fb03fa490411b838b10721a4a61fc03119d106fe5d590af0062495c92a8d8511ba09340df927e8d130bac5d58689187d278e4f1874d0bd615e261fce7d1a511a2673f84ad05d61a2466d8d171992172423284f903024d349358d01113a227c417886f219200346cf8d2109de4a1c76f4bab897e450c8a2833922291a2673f803105d60abc03d817f0d12015425684371cd6383c246853908ca170427c8ae58b26227444f88a110ee21bc441844d0cfa1342344d0af0b0a00c4157807b222619e408a8fa50d123dda419c02521591a262c284ad106617a461f8093095a10dc71985c509f22eac861868915c920ce8018e9f08c6024c4194edf806213bc0b98e9f01ee34da74fc4ef25a139fe01882eb19d3028467480209cfb3cb40498e7499d300c415781e722312eae2e28baa987f12342488f24975713e45d542eb83220baa5d9c31916151876226867d1d390646468803124ae19e4157807b205206440c5804b1eda079c010823501561bcc30e42eb9ba20baa452c88f1c2920ce776934f1c6514c6245927485d70bac29888d11a1514c617588330a6120fe36690c49067345c25682670062336c157807f097e34a42e4803100fe12fc694807b19b6282427c824d048a112c664933f24d61e1641988a48eeb234474a42eb82ae0bac3ba8e9f1b9d1dd64688f0685d714c4175803104ce09d43ba82af00fe12fc03d86791412093412280931cf239d472a923f0b8213e498b91f7213617ac73e921f17651dd67768e6b1e6a3ddc15786330eea39fc25f931708c638cc7968f3909f2172c8854531987e33a461f853105d600c4157807b02fe01fc25f88d11a5e32dc66d8d0b1a52172476f846b09123484262846301e647cc41f889d113e0a64411886f1a02)) (q (ReplayFast.packedGroup 6 0x1cac39481e304fa3fbc194842f0f221ff4179803d1ca206a4240902a8eab354c0ff902b1ca20abc0d445899e4e10aa243cff30e363c9a0c1c18306be0fb408d842b03c609f41558fef258a121c8bf418386be0fb408d842b085e4b0c37386dd22fe0cbc7f9903f1f3609f423d84830a923ecc8b782f3055e162c3aa87f324ba162449f8be517ee2fb45f08c0303061d8c4a4493f927e30ec0428c14927f24fc0428c4310c230d249fcc21181e218613d876312ed1d568b7858b0e561cbc18a85888b17162c5f28bf702862fb22c5c58b18c204fc61d458b8282052c61a4589987a2fe40428c16890f0d3c194830d1f361d542a5848723da1be4108823321d5046e07d811a890f120c8f6822f1f65115602e8a04862b0c5422a89cf0b1e278222ac58d0b16275a18ac941127e16244a5411b839607140e8835f07da078c1b891d508060c5419788b91f8a1b7437186df0e221c6c961917f1ffa402c133820b051209f41299023206211e4243847b0236006c11a8611088611544308eb313ab0254776486188c62ebc233886102961d8c8d9895d1316008c1698fd290c327541d791b310c2008c4358def089e350a4eac1451bea02246a14455a04629ec22a8c6d195511568118baf204611542d689d51a2634540a487630b72277a4ead06702921d8c4fa89df0a262752833ccf1011e327253dca7b192d40c61af832f0dba1b7c37191d5061a43ca811c03b00f5115622a89b8a0170fb41af832f0dbe1b748bf871b03c6367e1868d9ea00b25b44bb855112d53fbe1af832f0e36471a51ad0fd2441089e1138a349f13215c7144785891649ba257c4af030e16e43c24f2f9e5e3e227efc5cf0eb639f27ebc8530d413ea615891e896131d348bd878a946b088c01049b3850e26cc23e80669433271429189e48e9f1d3c3d44a0f844a0b2a0ffc47d1fad07e63198260800f07fc00381f8920712ac9a641b392062d840d98a28920706ec0da8a18917b1b7c7d448ad96120e2c5b0459f8b3e444a32cc8911fd2196236cd307116506de5178a0f0d0a28d20d7c1af036606dc48146c390060c0a22bcf1b0042115c07685068d0722fc47646158d061b0c45e88ad119e185436c873282df05bc6d14f9f82de0a2c2d94f978c5a12f48604f5f892e418a2cac1870b291e1627c90650f0a4832628c265003e0482625c2c91ebd2bde3a1876715e3312c7f24abd86ba1fb21a9c30d06ba0d4a55dc3fd213929d63e28bce941b0eac1cd8af0941711fc24087568e07282c569858f15750c1e381830718a1281e3e087c514e928165028ab7140e163c5624a05957a28142c48a0c957b162c2c68abc871b0e341d3839f15ed33ae5b68f9f210e2daa269c10919c6134c6754f89806e119c6e5804f1f5e48049824edf892a3b7a7aac467006e01425b6c79516d93d3e3e090669cc712547314f0189363e22250c49109413bf635c93109df710dc9654ef989164b7a772c6bd25913ad624592e09caf1af47a74e418d7a49e2662c48919892a261488a889c530f9c72048d1a4ca2342547c6cd151d37a60f192fa9b1b066495e4d6d8c7243325bfc35916fd039e0739100986f2eac61b4d03891235b2633c03f2009248e3a7848482133bb449184990212363404791211d6919f624485cd1ea904264918ff90246126463388d1007a00c47728eb5086e128c04b8e571f323e5c0a8915d1df237a47148c630912173470a80590a6e026c23284f9111e3dfc4058f6b10d6220c084844d09a205fc33e88f71e01248e6818923012a00f475a4ef58e3213d2771c1870a7217046564eb18062062c8f78fde9d4b150c277903f1f3a071c47a4e538c2213dc3cf9073097a3fba712c5b921d1375621b92a09b1312f46ea4cff8062402c86f4c639dda318c67f8e251d6200f40448d889c4b3bb4631809519fd3796845844308f240c2631cc6321663bea631cea51b1200f47588efd1dda318c24588d11ff23b8c0918437012e394c7cc8c1f02a23bd46f28e250b9a139429b929120453a967768ff71d493bf677e8eed093241c46c4808f21b9442e0518f86a077130481d50f98de6183a7e5c69f1f962132205c40b1dfd43be37986e109e940ee82a8639058a00742428081022e40ea86ed1211d61435e331910ea19b09fc9034e9984e63a6245ac2851169430e186835d1ffd42c607d816503a542be0a588329267006c02744d389a624ca15dc3fb05753a9e13582731d4d42b68438f9f211f421c8564b6d96da3e7c843908e96db1ef43e287b716d942b63e88bdaa10f1f5c3e09086a11f1ef43da8b68a10f1f345ec50678f6a1efc5b05051a1c6014a814d08b08ce00dc8a88e7e89e3131c2784e638142056c277911d1cc647ea7f6d15708ed3e263bd90dc9eef17ec90d4f3ba4ba15fa31dc441087e1c6431d46a3897a1aa4351879f0dad3cbe25b8f09806e1174900804e9dbf13bc4434e9f8c6618ee31d860e9d23189c24786b110591e4e0c787928c6b18d472e4e7fa11641248314e7d89224982541c49b150539de01892268bef08b42fb86208cb33e2432c4e6382e6028499290fe99fb13bc97c43219ec203ec7978249064132fe0f19280995b12cc27c908700ed267695f8506872b27cc4f787bf13b50e3e1ca838f133a263c1c68990933b0e7c1c9899c8fb732b43ed8b5f0f8a2f323edc7c30fb6) (ReplayFast.packedGroup 6 0x3b7443082d312a6082e105824e933f1f2c3dc89f692a3148c4a88049133d268e4d18a6d13bd29ee1af91d508de0c34230834b201e29ec61a4cb3928e01bc4c44ca9a0c2450253dc0c902f111be23083f1022e0d7c237848314f60472642cc851952022c0478e6a9953368404b8d6488df0d7c53d846e8b7f16fc2dd8e44990b392c6be808d1d8d31967348e49011e358a4f1c5430af125260e8929c8fe7046c6d8446f8dce045c23083f123b6407c8a0412988c20fc408b835f024604a40e8846f23b60402237c35f23aa045c08f86e70252074421887fb0fe611bc1af91d5024630d2237c12308de30b44a48261203e0a924a4d0a7226e126c33a41ff88f2278a094c12308c20fc4373811723aa0d7c632894923b604a4237857d03fe407c3f64b8f971e154c2aa8b96971f2e3c2ab8bc0986b486c89b85b28253045c23083f1024625248ed8c651f1e04a24a4cc65129122e661a82efa0ce344a035c1231172450483a89d7072a0c6c177806a98cb11841f886e7023e045c07d812311723194032847908f6020408e8895990a322465988951952023c6fa4cb39b0e023c7764ca9912a04bc0478e2e99133acc6ed812f1c3532166428c89011e3acc0a481371b79322644a8d3d02623532642ceed029204dc6e14c658246252c08c811d003e120c1324c35986a021c75981451bb530d66a181451b0d30867598ddb028a33c25f6ceb3029604dc65e4a3594b2155c53749d788f211ec2d84461823e0d7c23046e7823e0d7c1f7846188564b0c36e842581f60cba176c1c507e2069a09cc3ef045e4b0a08fc139072a0bb408f439586be030437342ed808a0bb208fc46108fa045c1af811f0dba37a4196411f85da119c08f4281a1b24b0a08fc46108f600845f68a3508f2045c140835f061a34dc0d285ad08fa430424a811f06c217dc86c8c03084a4b0c18a878f13ae0e547a641a5838a06925f6ca3508c211ec23c835f061a4d444dc86e3065a0784601842523ba16c251ac46108f611e414082ed022e47541af830d03a20114080803d23da03040d28a3517da1fa434c84670bd240bc2da842513720784371832c97db0d7c176804503a204040608a351e4217b2536c39b12d91d563da89e088c30d7c23091d5244211122c5cc350f921ed44f94487934226a428f89a288c31184176804503c647b2230c13906be0cbc37180ab0e360bb48a080450202104c3aa82ef840a0082140c139039603240bc8177228212745364139822e04e406080c923b6071401e81a482730d7c09c8100823707bc8b8811a83df35948b88cda82730d7c19786dd2282045c8ea830d038a072c87a811c823f045c1af830d02460a045f681ef023e4504197848705de04e436e871b082609042c5411f97da048c08b80c123b643fc08f81c508f611820f7c28103dd2fb6140812300c630840e880fb129529066648d01026e34824a5c12311720c6a177c35f05dd162e8ed81192176450217cc1e104290a06091828103a2162c17c80fb1171162e83d80fb22810be608b8281038a0be407d831b8636162c6df814723ad162e18d8a4085f3048c8ea811d23b611ec8a0821108890a06091811706be0be423d8281023e030408042818b160a04237458b85f2127461042f985f2162c09180651841162e09191d524da11861af81010246045c1af830d018201945f6858b08c24b0a17cc35f0fda08147e2894b05d90bde099814b1c750bb617682f905e60bdc08b8f7104b911868ed811f038a11840d24c619bce34040a38ef6985b11f485442eda3aa0bb438d844290c325ac4d0839b139510be46e90f085df22e40e8810085db0d7c19681171bc60d7c196842f065e10a408b8ff3038a476c83d8413018231943c78c6105da0bbc64492c3190a30b45ff813510c132260f0822f21fa0852630c35f065a045c6304c6586be0cb421781171fe607448ea81ff1bd1318613e8be898874c1422d84b91f493086610933b199130866108e27027e383a610c133024e395260ac7290e561ff2217cc15085e0d7c1968c21264130d64f889f50f7a27e21cac395186a1f3c3db89e0986b27d43ea89de825304a472a8e2702563bda094c1291c1e04dc7394c2186be3d6260ac35f065a09241af8ff3065a3054620803d20f630740428bfe982b0d7c186841521e20cba094c143025238ea230c47f08c106961f881a4981f11e423f85810bd9300e39583f32585121e1af832f0dba0c348ee842503c23fba118c3ef0e5a08c496141a5890e06925f6c3f10826476c2374a7b839647324ebc2f307e6105435486ce92930d7c080493f81923d5a0bec17d258e05da18dc93f063632a409b8cb2863704bc18d493f828a36fa3aac35f061a0cbc36e8f6d03c2471a373c32f0dc602aa2c4c1e723d9121e71a81188353279c4d2839b12dd060e1168182822f0fb41af8117065a1b748a092c303ce0d7c3aa4183846647b208ac1e70076045208dc08d1a2d045e1af83ed023610ac0f1827d022e1b9c15592c4822f0d7c1f6811b0856121c0c1842f0b12083c49f81170ff625248ca81a892930fb408d893f06be10ac243818322fe067c83d8948929701148f6494997fe45c460e4861990a2ffc644886118c924fe1af83ed023610ac0f1827d1fde1d5618689b123d9045e8ea90a123aa0fb408d835f0856121c0c181170eaa))) (q (q (ReplayFast.packedGroup 6 0xd641f282a103062f0c8e988cb11a622ac406884701b62ec416a832d03da08f216ac6e30e3626e45e084470bdd0a861ac835f22820cbc0f6871b17821bfc4698847047901960c28065040900ee8a081e1072a008401d889480cb047c1af8129068e10ac07d8117023e0d7c0948347085607140e581d123aa15f40328ff9129501962a98119023a006c23f847b00fa019445c423b9c36476c08e8c2108f60192102c18506be047c0948347085a1ecc21581cb038a074410e811723aa08145ca8ba5164a2884530810506b20a841cc8ab3226e2e5c37f88cb11a6239442391b717521f9c5d084cf05ca08ec0f6914123b63862150c7b31d660b945d087e7175246dc7dc9180840b0d7c08f8129068e10ac0e581d123aa15f40c2842d0f66071408b820514b22e4c50d8b1f0dfa0f94082839d0e863f94759885b10be0b6c46788e315561bfc1059137171d08160c2835f023e04a41a3842d0f6610ac0e581c5022e47542aa8205143e2c8c1f28105073a1d0c7f28e2310be476c471832f0df6082a102c1850aaa0d7c08f8129068e10b43d9842b038a045c8ea86fd040a1bf42aa87b3038a474c46588cd11ca226c1058a1505421f9c593858d07d64702150c7b30aaa1bf48e988cd1136082c1508b2084170e743b4420593fa292c1f28105073a1d0c5788768830b0d7c08f8129068e10b43d9842b039607140e8811723aa08141058759030a268449e89c31392254c37e91d31196234c47288bf236e27343f389c705ca133c75986c510c2192489b89c4830b0d7c08f8129068e10ac0e581d123aa082c3ac857d040a10b43d981c5043a045c3c881850fce0b5410e89dd13b625548e982e506530d6446042d58aa2147c4f7895b0543133c1728ec2830b1ecc8ea84870eb21e440d683090e860a844a089dd13c225541f2872106b2474c465885711ca20340c2879885431d0c3ac91d50afa0d7c2a8851f128e27dc2c691b711d223bc44d88a71eca142c2ee839b13a644dc15089d708890a867659351011e236c6d4420b840a0d7c08f8129068e10ac0e581d1085a475410583290fe2271c4f7851f13b5082e102835f023e04a41a3842b039607441a791d504160a843f68fc503c247b409c897d1302147c4c442a1a3aa0ca2105c35f068e10ac0e581d123aa082c19481831f89082e1af8347085610b43d981cb03a208740b889f512ba277c4f6835905a6133c30a420586be047c0948347085606a6388842482e303ec7e24129823e11841f8834b0dce0c34094900f25763212094c11f02523f1407d84308253134c105846f05420f540948c0323aa05c4194899f0eaa27720b8c4d323aa045c60186e708c20f7c1f8812908de0a841ea835f035244dc10582d5072a047c102817101f60cb437d824f0afa121c194861f0ace24f44e689c906ee254a30fc94113ba25541bb89e08acf154473985d91e490ca665989ca840b134c23782a107aa4754105857d025211841f886e71806047c08b835f0202105c5364171840a47b407d8037065208148ea834b061a159c1328171090613722b4c4970889159e1f893511cee3212269c35f035244dc8ea8711236a0cbc10291ed008a110a16ac97d127625ec4c6898b1306260438487430b1a1ee42a891c10a3e23a44c4889b0eca19244c387f71f81082e1af81a9226e11bc15083d5025211841f883df0dce300c08f811723aa07444a484310f661fe4269820b12fa24ec4c689891306261c3848569129e474c46588e5238245f42c2858f0cf61a044bf89851dd21bcc30f420b86be47541ef913709a6082c4d2894313d227144f2879106ee255c50c80491379082e1af91d507be44dc269870505aa27bc4d3894513e60ddc105895886ef1d0c1848721043e0d648e988cb10ae239440691c1030b06141bb42d586be47541ef913709a61c142b389f70ad2257c10f835923a60b54460456986be082a2b3c6490d0a3c7447688bf05b21b02269c9ab13f2262c4e589e713e227d43a287090d0a114c47588cf23a60806291895d009227020d4c46f05420f5409486e71806047c08b81a90bf6134c49f82010ace07444a484310ce21ecc341897713e2192c2b446838d06193c2b4cbe90ad11a0e4bc89730d0a3c7432486830d81159e8ea88610afa268c2b385511162147c53d89749163193c0fc8ece8acf147c53d89f48403045c373812908de0a841ea811f180606a4269893f059e06a48ea8117025211bc15083d5023e300c37384d310c224fc100839b0a3e25b44a482d912e5134e8ea8a7b09a625dc4b5897912ca25d43a187b51dfe3e2446c8f651162159a269c1f917d2134a100d1b506be1c44197896105a62534100804323d906a623782a107aa04a4373811f022e06a44b74a7b97d246d24b7ceb306be29ec4c182cf12dd06a623782a107aa04a4373811706be06a453dcbe924410e6e4d489f5073625d22b3c56712d924fe4bd898b073625823c8c7010e0e27d21eac1cb23950a8649f82a1093a3e3c65442a194f61b9c1af87ed0e2e0f5415087910e92409253dc12908c20fc43738c03023e045c8ea835f14f610c40e881cb1f8229b62438a6d186a32ce4fa851f13bd30d67e08c3513c226044ee87b51dfe3b741cd82d312da082c4aa4c358a3e15444a389f719661ee42c68daf24563d0a536c9c312fa272c4e687b91dfe) (ReplayFast.packedGroup 6 0x27b2140c8d910ae00ec1c483c9076e0f1c1e2836103a2088c3d987fb0fd20a8414088d911ca0c341af803b07120f241db83c7078a0d840e882230f6610443fd87e905423d8c15489eb13ee0f9c340917c85531d0c46c885711be233c37e8733066a0dca150c965134e26ac4d689a11352193439f87910ece237c4678b7f12a10a06714895e84bb0f8c1b9421f85ba0d6411788cb11a62124423821f15b608c459c8221047d087e16e8685043e0fa415441b780760f241c483e70e8a036c8c091bb08a6040c2c282ed036e28bc1188681145508be38091d28307060c08041e98e8a215c47280db230246ec51081030b0a0bb20d4c1d106be040401d83c5078e018c0d480c10076104420f81d1078a0edc11782a1258506a601d83230ff610440e8822300ca1c6c1e283c7079230b48d681a90dd2183a0d4c03b06460304032871b06be07a43074139a3b210fa093c3ef0272462a066c40f03e63db2032c03b078a01940b581a9019a1c74093825d03e64b0a12ec03b00ca03341af840f020107ce37584f483af0fc41f792ba80cb110c01d83c5076e0d7c03287290e221cdc210841102024b0c08cc0c1045d045e7258ec700d7024c67a406580ca0dd4093803b078a0f1c1e4806b02320612035c04500ca045c1ba812700d600ec1e2835f03ae07cc14081d104b90a067678c531da601141af825d1d86175c04486b91af62afc16386d284bb10cc72383f107de021403d8d7a83e7045c02281d7024e00ec20e803d22e236aa0ebc03b078a0f1c031812706be2fdc678841d081a04042c492c280cb0dd408b81d700ca049c035803b078a0f1c024806303e63b3c678827920323a120f9c03b078a0f1c0318375022e075c032812700d60d7c20e81010646055c7a282791a41075e093811983a217b2032c12700d600ec1e283c7076e0f241af8119020203041918049008a018c0eb825d081a00f403281f3050230bc5f38085181101965c7806484bb011476e843307e20fcc1f7807b04c247a424084830b622ebc80386d30eb63bf45e34119838a00ec1e283c7076e012480c825d023a0464241919a84bb03ec01d840f078a0edc1af830d06621b743718f6d015608be86c81e7045e09720c2d005030a0be456141858aae155455541178076012480c803b078a045c7b380fb0092103c0e281d1024e01ac1e383b707920d7c19886dd0dc6061416782db03af075c19685550aa2254a0ebca6114de154c4ae418581f60114024818505aa02ac0eb811c830b348404380951b3a40e423c8444822f0b341ba812700760f141e383b707920e241af8433009201141ef83f107e60fbc031807b030a045a167cea706ed061616782db149228fc4fd894f148e290c51e8a450e121ed43278184822f045c2f69005061228e208bc11719b2021c6b0437580760d7c2108101018201141ba43779a4609b46734375878a0f1c0318411083e108411d8280865b28d44aa42d5a00a0b54184c55505f3154c55942d5a31628e2150cc3b18a602445fb41838e5a060c961429d87de462a11ec5430a7e02aa11dcc59188202445ff4127824e0744111869884570fbc13041e9861a4b0c4d881e90041049e01d83c7079215f40b583c5024e06a612182f8824f00ec1e383c90afa05ac14e830d024e10740e2840f1eda1254220857f008a11fc03e81418e3e3162093c03b078e0f24111857c823f3f0c0d48cc90282383a035c30d00760f241e383c500d6300c08f8671024e1fec111865d0bd9088e1af80cd0201082e1918100840b12cc84941a983523f0a093c03b078e0c341af83c9078a01ac601811f024e0fbc8fb4127878e368c60183c9078a48bc91183b725861b748158127034e17246f18330824f1cbc08e82050416049c18a8c55187a025c63d41278e5e01745028c2b024e30f2105cbe517d6025c5fa42058e5e00f43f98315140a01745f28be1011a2fd208fd22303a210740e2840f1eda34b481c811f040a2fe462a8087182d08163978315140a017438f8bea835304ac09a8cda830b041457b4171812239aa094c093012a02246ad406b80760f1403582f902d615a208fd22313ae48b42d841178122022c64e406b80760f1411183b7044a0972032c9e7138a15444ec403b86be047c0948347085600ec07d8243228100ee1af811f02520d1c215817106be047c0948347085606a41af811f02520d1c21581cb03a247542be8117040a00ec0328b350a3e2d02032c18506be047c0948347085a10ac0e581c503a2045c2ab80651666293c10582e505a62cec56c87e7045e08ac8f6832f0a161b8c595806b1dd101960c2835f023e04a41a3842b03a2045c032851f149901962ab835f023e04a41a3842d0f6610ac0e581c503a2087408b80650a3e082c16d82e505a62a545988ad7226e1f9c118822f04562cb459b8b2f23da1bfc1f5832f11961b8c45588e500d617bc8e084470b1e1424594420b8476040c07d8c8880cb147c50b403b840a0d7c08f8129068e10ac0e581d123aa15f40c2842d0f66071403285570e0e0e743a1820b11be2364467885701f60cbc38d80db0076147c4ff86ff144900ee08f8eb3030a0d7c0948347085607142168a0105ca28b43f3803b1466040c8c040db87ca0dd2032c309040a0d7c08f8129068e10b43d9842b038a074410e8065179629bc51487210e02)) (q (ReplayFast.packedGroup 6 0x183a0c1cbab186e022c9328c10820733a408141198dca1bdc68741038dae1b2c62b40cd85163aca032cfd50b25018e23284d08077040c032803b078a0f1c1e4835f061a018c20e840f01f63d9c0668119006205044d841198afa46e421e804e819b019403180fb23721c6c01d830d0232033421e8139806a013a08cc30d06be00ec1db83c700c6071420780fb00ca3ef410483610206107421083c51ece04e41e4818302323b740c28cf11bb606dc0d485d71d8506de0968e1b20ea047442684551d95061676e81850b9e06a402e8cf48353270c4e7850d13b9060e186835f00760edc1e38063038a103c07d80651f7a08241b08103027246e452b41398e5e26c40108f1b20ea136a08cc35f00c600ec1e28f670842107408183c707920c3417282db030a04e46938bf705de344c86f85d7023104e601d83c7078a040c1e4806308420b9416d818506be10741868087012a31dc6ce90e121be401c08cc6d5157d018e01d835f0416018a060ce490b7e391a031c03b02321044032871b06be0c340b58063008a26c4374813880c701941af8fbd018200ec08c8063083e1c6c1e283b704760a740c141a5811a3252031c03b078a0f1c031411986be00ec1058118823f282c2d5411980ca1c6c01d83c5076e0d7c08f811903073a7c130411f80760edc1e3835f00ca3ef406083c9078a1c6c081816b030600f40d2811f008a00842fa91d90c1e3a7c33a411f881a3ef4186811f069e10ba08fc71b078a0f1c1db83c918064b0c3979189023e0c54643418388663a7c115412b868e093a08fc6e90b66183c92e85c9023e30b48d64103807607440818223078e0f2460785eb0bda30b429e9186824f10bc080411987de0bcc219410383a2088c1b0803b078a0edc3d9841f0ff61fa40d48201020604642ab812703061cb40958a37156a2ac45498aad16fe0f9c34091c5119504ae2ab83c5076e0f241c4864d03d230cc62e812b027a497461485c91845060e09381a9040204642ab81030fd200ec208841f0f6607441118361078a0edc1c492c3043a06dc32681e90256060c5258b2306522dfa0c1c21f0dfa2e9c0c191811736216411888e91e3a2b8210fc7430ece2bdc46f83e7119e2e9c5bf8a62825704ac09a813119a239340b78dc883d30b741688a63149628fc11886a70d02296a0dbca37156a2ac45498b7f06b21cfc37e83e71196234c46688e5108e226c229823f0d621d9a093c065237203041af803b08220c347b181a9040204642ab8103083e074411183c5078e018c0938aad044e0b8402e8beb2585049e01d83c7078a01948dc80c1009210440d482010232040c3f487b303a2088c1b083b70712049c11392c2824f018c2ab872f024e06dc0c18b1d1632145c59141b7974e2e3428b8b7483070f9c34091811f7245f2093c12b026a2f9208cc1030fd200ec20887b303a2088c1db83c907120d7c1868119164a2ea40938a611ec62e7434086a6824f00ec1c483c903a2088c3d9820102320edc59287e9175207a44228361174a0f14559810308220b741ac823f043a0884961872d1739046608187e900761ecc1b083c5076e0f2408c8a9716822d0c093821f14a1049e01d83c9076e04641b08b410092148c58d41198fd200ec20881d106c20f240938bdb02324b0c397850d177d04661af810100760f141db8118824f040c10081a90fd21fec01d8411083e1ecc0e883c5078e0e241f38745036e232c117845311d221648c0812b026a060c12e8127258509762d98be4824f07441af834f020200ec06087e90ff607441e283c706be16cc09386a119bd060e01d841103a20d7c0c1422f86c200ec1e486850d0209741178aef04622f4a12ec03b078a0f1c1e4835f04ba2bac539822525862b24170805d00c62faa12ec30d04623d8c52341b790ae23940db4103840206a43f487fb0f660744111836100760edc1e4838905020974465885711ca040c2ab8bd9036e2cf2081cba316421d148c091bb01b6040c2c282ed14390a065ea8557173d097610081a90fd21fec01d84110f66074411183b707920e241af830d04ba0a04150855714ba01241128b7325861cbc28b8b8885431fec5d08a770092148c5c142818542155c53b8aed17b22cf47b1828117a10a8652e8adf17462c847b18b9905031a34353425d80760f240e882230ff609743d991d284bb1c0437e8ba0840300ec1c483c70f661fec1e483b7078a0d840e882230fd20a8410089ef13e627c47c488cb0dfa271c8e989590092148c4df420180760e241e483b7078e0f141b081d104461ecc3fd87e9054208044ba896b12ee25e437e874307ce097446588e508a63c743408961046225c212ec97523a62534024852312d10806140803b07120f241db83c7078a0d840e882230f661fec3f482a1055227d44e589f904ba232c167820084bb1d141f3885711ca0974229898b0d0208c44f642a98e8619343b387910dfa2722140c03b07120f241db83c7078a0d840e882230f661fec3f482a111be236447088cf10ae22fc14082a9059e1d0c5bf825d131208c416342cf80761ecc0e8822306c20f1c1e489f5045e272a163c2dd16fe19344f589f70d021b02154c97516fe25da140c8d911ca0c341af803b07120f241db83c7078a0d840e882230f6610443fd87e905420a044ae89f91ec60f9c3a284530d02) (ReplayFast.packedGroup 6 0x1bf47c6828b1cf61abc7fc81230916494437f912b1ce6395494c876311663dfc73a87018a6a16ec2ae46ff886e3e34133848b1c1e0164739853722ca1d8c72a4255893a019c25f82548dfb42cc73c430d8c660c32238d10308e1169e0a585a68df71d8c245865708d24ada32cc17f033e419470744d38142008222ac71d06ba0cc2114c2291de508ce2478658841f1d8c22a40bd9e0616e478240b9817a001405c414d8cc61b42082c35d041e488206dc105029a134c06d422d845a08cc01046f7804604b402f46f58c723972375c4370a6a357a2d6c53d0b590f961f288068dd302246bb43bd811235f2132c265077a097a373c421100d1b9619e8d5c8da70cfc1a5842c82570d8c285820d02550bb613882ec8d8b0cfc1a5842a8d831b047638ee51e691b0672b86a79c823b6234ece471d72386c2c48eca8d1b02246b4468794be012a342c7290e561ffa341c08b010e335a2d8ccef010a3912075c9b901d616c233fc4491e0d046e08d81ef1b42024c65041b7836e2b722eec6330bb90fbe0b683ee8ce70a648d843258bbe0c920c1c183041519ae01b8c42822b0af408a465f877e2c221d3c3a7141919263e286488c7b008c31e42cf853e0b3a163c289058d010625c8040808b0114976430b804646aa04ec30b0139197629a8d028153302c054465b80464b32325c48f20251926355908e816f04f405b4191891e0642123c27d048d18f613d92f48c771ca494a461f891e20b21f6c437253d0ede6e78fda86b70fb41ad83b708590f4e1e983bf04c507de19d8f9083631c741994015802a07da07ac86b0a2601da06cc0d9036203d230ec037006626e22d6c47b0a8a110477a843e8b333fb474e43f9835223721e8cc3f07160e8c4d5431382ae09e413b8d0082c703ec0b185e1039a071c2cc85ad08fa11ec23c801f0626136c30e85b486270e0c83a416381f603e40b18479096e12f421f85ad01ce13640558155031e499c73285af07f23c5c0ec4163862603ec07c8163088210fc2d684ed09b214f48c380ab205617cc0aa83d082c7007c23e81630332275c30ec3f907fa09920b1c497205a0c4c00d80fb01f203fc0278c67250a039c0b180ab0dc61bcc26c860f08851666189801b01f603e407f85e1009e3d8c2cc85ad08f211ec2da905b01cd16b6220843f0e32168626c84f48b3303e418980ff0036013c7b185e301f61cac2d0859d0b323db47b09285044a18742d687ab08860ddc45e461d9f2e1a8c30dc47d0c7516b62d685b50bc2178c21a87aa8c2b051441945ef8a6e04c433e45dd86fa0a348ce45c982a6063c83a45bf8ba64ca22d9c5d71a6516262e289028b0b16142c48ac50f7a2b022c4c7c30faa2b4a2c2cacb159e1efc55f436d86da125c220457d891e249c7ad84df0bf64ae42af45738c6619ba2b5cfe91122122c2e9875b25fa40d2065c0cb1ead159e0f18285232d0d7e12580531ee20d7c10943e181b20f84406455782ae0a5479a45558aee3e9a2a9c4a70f0908be08883f7045d15461b182f50859148e0e5906c8a170d8c17a842a8a133c5433844d3906a2172243c70f052511c687b808288df266421a4461892e182c339445da27e31d21bbc497087d0dd61bb837488b30d3412744558a6e04dc13b92b90ab910be3be8323053e3ab2212c29f0ce10aee15d81d8883f3c847ce8e2d11e510360bf81d287e72f145e387cd16b90fbe2f291bc87bf1c3c8c7412d87be04b471943df825a0f7c044803d1aa90fa652f880087cf125483184e709da422c01b846708fe15041e38c3122a21be21f2c69510010f8e77891e70d310f7e09680951c3d0f56319828d23590f46263906a878f1cbc3968458878b20a4917439b979a2f3c3e68b62872b1b248bb43878cbe19ac242437786ee2a843da8a9e86ef1f043dd8ad086eb2b5455187cd15a50dce1e880d086db44f47cb43598516196a1aac2770632009c77c88b701750d3e215906d1fd50c1e1aa8306866b11d4328432d82ea4692194c1e7057a478a064c0c922810c9629e91c8862b224443b91670ab90c3e24c9028861b422433a43099af2356a17cc43524350bce7c3832485db0b447fa8cdc85a309cc16880951cd9027e93d809f25090b7631e837f11690b56053802085a30b4413580951c7d0b46133826f13aa0b3e74982c78c66125c6f181e30c1648c2020c0410c361172154c4891e1e1342150c4c105410a8e25184f90b82164a080c0e102010a862b8856b0aee344214ec57323d50a4e1b3873685030fcc426426187f6417212ec70f06d908fe113805081db03b43f2403b81c200ea118c4d5075108be1e1914684571d3c7e3867484471d8c75a422189be3dda10fc2a302ea1e1c79d421d89f211d4236847108ca170410e88a10b2219fc3438e9d22ae113210ec46509f211b4238887111061872105c185035331fc0d4803d183108063cf8cd2835306a47fb8bf2835331c4600863f17561bd437281a917f506161008c45061e26cc0c24201830a2f7c0f686f50dca313c0d48baa83d32db48568b708207040c01e8c7f03d230645fd41e982060a4c600863f17561bd437281a98c1e0462081c103035231fa0dbc30d06263dea0d4cc010c7e1b420c2d265070d04667cc8c1f0231040e081926519d20e1a0c1d2650d39040e645810303063e6416686f50dca499460f811917c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d72476c7b517911f5e1d38eec86cb1b941b2403f808200fa212cc61084a32dc0a48d208f9f136c01043f387e61f3c5e587d716c11f3e3e887cf0f922d7a472c7b70f9e2d8a1e8c9c1132626ba1c8c3d1131e266c1c8899087370e6c7a78bcb0f762d7a471c72f249923864868acb0a362ae245cc8a91dd922b62eb85cd1e9122a6759808f012a325a3b3ceed1d661c3e04a8d008e03499496946c98d9222b459a46c98d920e8c1cb8b128d932bcc1c88afa824f049c0d2c70f0252025c0d2438b95ea2c341c58b3c8d4b3ba449242f794820bdc71381351ded0e4e1c98eec8c93423407143a7874e344c0a48cb0874f052c0a28df487274c4c4548d12871b1f6c7d08bc50f822d721a2c38d068a0e9c57e8393162d07a65b681e919d619243e48b6e8c5b460c07145b199763a5c834438d88060e341a2403fa43e00fc49244d78bae3b7224fc4890e010e561ff917486db400c65843699d0e09bc631430981260302071d07101c5049e2d88e4f0611038e45c80e318620db2071c8b9097200dc1ca80810c5a125c83184670ece372c72d8925078e1b240d4836901c6049c7d793190d490db624f84b908ce0f1c1b6449f8c5a127c706829b006e418c23384d7124a010442548d3a3263eb43ff48b991720e5404088d31b1e3adc0458e5891a702041ca80c11172229c04b8d7691730a6c1ca80811172363c68280851cb122e614d80c1114e024c64c48a7811a03021cad0b3072921a60438d40863f0c7c1274867854e0dc40fc40158632051400a484b9f5e140e28192891ea91e8613a87a0872b02041ca87668f4309ac75947678d861ba62338dcb1cb601047b946c38d8641dc75b46c38d8632640478cec8d870254374439583521b2431686c31716231c1ca4753894a12a46c946c389720e52040d0710d860204223875321661d9a3b4c4f916051d9e2d888b88ea7111c0d483958d92125c31683948d87020422380c10126023404b86c321663252361c4970c7e3004223862d0d920e561588283109642141ca83010bee07ac3b387e10d41105615c87a1082a1b0a334c5e716f90b1629a8149055102063a988a70ea6130431682c520764154040801d03161da433488688ea7111c3a988d289c703ec79084ef02ce33f408280d685ab26c416a44e189c6138443348df892e0ccc38e88d98c0e1112469d0b3118b234c65088d3118a023c67a44c589ca1312469c8c5011202546be48cf8246316a466c2a725b616ba43cc13710f1232e0438da089d33b7c27448c59a2e23066d080871d8d22fe3e089f290d3229c431c2c510d241544318e08802b005405d48b98612393c45bc09701811a0e40d80748b631a0c2d848b185b23da211cc4f9047122ae01280231ba522a609b8cc2914f18b482a828d003a1da2278c49b06661c743c08580826704b40998dc289d303ec0b384e909de3c8428084f0914703b4283489b8142053c86948958332228a2eec1530bb921de2e78e7c89e743ac2798568909b182c163828903c6378c1c1884c90c33bb42048e711c890b0e30582c290bf09ec1398eb290bb130c7be472184fa1c8242dcc6f1a892166124901490af43f406a4855a14a078c14482c71c6e011c26944259f92051c98042c38f0e1092130c49b242103868ef90a0813f0c8c0f18639050a22d42b38eaf1d520de416182611362027c07080ed01dd1c9e0f182dd118a442c01047238e461c9c8bc484d9b3e0862424c53725590bfe98a82fe908f139c85048458bae349a41ad1df175919d601e8ca48c63125c3bd85e524ba30543188674905b109c39d44f18c0e1804278476785623ea43b38fd68ea71b24158828310963ea418085f7082610a47c186a1097a1d4c3d6482987fe312a406c3c50b011fe604d812f01751fde24584891a4501ee141807a8fe700f46b742afa34226c20fec299188d01ee0fe90b9055e0074180807f00f6107490c818b21451fc66dc86b31b6d1f76277856c8f87150c1f744518632051405c4337858206560ca92ba862f22a46c2423990da227422885910c221f0a003c26d0fba0cdc18b85ff0472001a352c7a70d4918d601e8d72866b40ac31a4201866a08022eac5d501811fb624c8fb120751fa601e8daa8fcf00f469c47e58c720ac46c447d581f64ac442a46379fd2413c821856a8c3f1d8c97e861e866b12f42a386370909064619a822103211e4680c91d51a190cd63b183350f211f0e3ca86a08f3318cc1468a708817162470f440988163b742048eb28a17075c285422384ee088a3c8c76320811d9e25e874b0ecd1e1618c80b8881710142054769858a097a3b3c4bd17163de4242476580b2454a39fc691247221a20f7c03d0235030639f80c1007a07ba3aac249202d1d16148931e8e7f1cfc0608095022d1cfe0608cda8e67122c9794721848e0bea382c70510fd1c7e05386028227044c0bb47119f764cf2387c12919a2023c6484709812a3aca060cff70182023c72547078a6a0aa2060c0c11ac91c167938fe914fd1bfe2328ee28dfb0b747c344c5a20e02ea060cdd120e2397c7c686fd086e03047c7815f04aa383c73d84c508c639d435780590a7217042a944c58062013480084c501c20a2e12892ba818310dc7c6828b1ff2048c13386fd091639ec37f8e471d661d8c75a88af11664a447bf8e0f225603048968e488dff) (q (ReplayFast.packedGroup 6 0x1ecc11581f705960a4c0f841f7892e1ecc115867105962f3c30387c905262f3206dc49719c2492203dc7b303ee17ac0fb80810f66036c7e382fd00f6125c10f8797090e0be439885750ade15944f986990cda0e1c12084c300620e745b581d11fd607f21cec2df074a3aca10fc7b3073a02047e3863f1802125c24382f90e6215d42b783e321421a64336821f03a21b4c8e784e90fb234c402e8095121a2a2c0578de0843f087c1d6884885f31e1c2f341f781021ecc06d8fc700f607dc7c68ff923ea19b42b485772102479c3c68431183e0be20fbc0810b8e0bf42a287970f66036c7e3807b0c7e3004278841b0e162f143c686d303ee121c2b986230ee21e042c786df09ce1be489490ea8dbf354c34c90b706ed163e0e58577126214945c845738e162f147e38fcd0a02163c5d681c50a3624c2243c497211619247af441b8f661e0c39a878d079e0f344ed8abf075b0174698439d873a19b47c6439d8ad215bc2f340db85fa01ec2e3841b0f2e02042a287b30bd602042a284870f6606b42b9854f0f8219bc36d81c9039e07445eb8bd9127227cc51883ad161e0d6c59f839d0e861c2406d457381021cc42a2441b85fa01ec2e387b30102106c2b984310bd619d22b9c5c700f60bf420d863f18021ecc04087bb0e620f8c33781cf03a215cc0fe80311fd515ce6e587b303ee1b4c24b8081006a130c2b990b720a119be24b87b3010207a43d7871f032a0d1c19c84c3006a093c72d441b8102106c8fa84f1824e23440608093012e33e220dc41b090f0f54398441b892e1ecc04085450cea1e5420d88ed0e6e121c46c42fd80f60204197407b80f6171c3d9808105fa13c43cb85eb0a8913c603d808107870a6c18242fd8f660204359829b05f907c63db87bd179501ee03d86b30f2e0a6c0f885c70f6602042a284f11f8e1c2c5eb866f120615bc5d183c303a2149449c43c38aea27cc2b783c30cda1a621e1cacf07860174680466f80f61e5c35980810f66171c2f3854489e318fc60087b3010213c436d86df0e3113c624b8bd90e621f045eb81e90846073c0e8858b12720eb458787c50ce219bc7908295090613c23e2c60b24410eb61d680af0a4a2e8c2778de68f831ecc1f145458f662f2436d8fc70a891c6624b87b3010207a4395871f007a1c623ddc7b30cea1b6c39e88ec8ceb1ecc33a47318f66179a03dc081053601ec6db871b811234c238cc8c7098519d63dd85458dbe0fca17ecd31011200f43f842cb8e6229d45b041f18b8e1ecc040829903e20b2c2a287970bd60bf22a2c2cb053202047c68305860a024c044803d1acd0c1633a8cde8597107414c83050102151424b87b304561c6c165421f8f661f0412041f18f660204359871903e2087c3e241f185323e340f847c59cf6024c69841f18d6602040f880930ceb023433a47198d6602040d6854503e3020473d84970f66020414c822b03e21f443e285e7083a0a642e38bcf071a1ecc35acfd1060907c63d985c70bce07c2284c509117e32e2284c12d1a4a04c466641f1883a125c3d98081053208ac54d838d007a00d48628f1502ae3f0452981f115f5106624d87b3053208ac3c3925d24a60bf42bc8bcf0e321f243988bcd08321cda17ec7b30d6a2f242018fc723860fcc28482fc8ee7021401e8da48e9f08ac562471f8e9e1ea43a88484881317ac204421f8bd6126c10f4409886210245ae442d8fe63a1a129c25325750ade018923503f90ace92185391c5d09061158ace832b1ebc8e1819483fb075c216403983fa0adc1598299083a0c145448241212a00e484b92191eba1dcc38f4749a16633e238dcfd111c91ad65e486db16b9196618c8b0e8a8b1ecc3c3924b02da0a6420e925f0e9e3f040f443c3959e0c141e18b6a88c3009413a903287870e7c55e8b0e877f29545038a78865f1fdc35a8ec68597125c14c920e851342842308749210100d632c80810786378c1448ee107ea283c1658bef220a0cec01a871b077e43f42a280a1065d163e5e48a270b1e2eb23ecc90113de14944e347c78292051417747c195961efe3e08a9c8f1b1f6c1c6878d0fb21f1c5eb478d871a1f6c5b587bf16cd0e661d2839916291ad635a8f368787196448183c3092e4312304c15302390f0e32c860903c6378c77082ad0e9a1e3420e8e9307862dec91449038f0e432a479cb4517021f045c245bd9e5216f479848e5a00e179c1c648bf9c0604d46e3484993de22fc4db458b8b1627ba32cc2890cb11fde35f86b31db51b7e3d787a906721b7c39b4753a3ce428232cc60b0ce1038e071862d025a37ba2d3c47f1f951666232859885eb123c2d34197832e1962095c2f50255086e778821a8e631f444724357891e212206cc35701b11c5e25187528cbf12343fb45458e2e197a053c545014d083e247820e8aa71abc2a946a381021a8a2dfc4890b7d0f861ab83e0847f00d411f4649887a3cba2c5c7310b15047e2a3811e89fb12846f640a7814e13f2316c0e3026a04b46e0459590a60fd435042d581823962125c24b04060b54942435f809e0d7c4d840e39a0e32bc0988cc08103038c7ca862d01c6192404090b50d85086e7e08f8b043512ce259859491df242c85e8aaa86df12e401b88e300823db4028431d84960c7420d80ff06dd23b65e288ed178d082618e820920b91eee5e48bc70f76) (ReplayFast.packedGroup 6 0x8f44968b891de214841d642118eb24a3c37b403b8452084401d827304e2341477681e31ea2080a01dcab9155e28ec287890d05c6078c5f7803b1539084610880fb04ce08ac16bcd0509fa3c0a115c5590405084610885fb05ae3bc439d8427050a3bb411584f9125a2e245828b550a420e8c5d687eb17750b5e1428eed047a08ae6828f03017a14d4959901105e908a60248fad041a2384139823d1a0901fe28381e301d900ce02180cb042e0b2c114803300fe0b5c1528f39084208ac24a86990bca0f6413283ef09da4bbc39d8483098e02c4428833b0c4617e2115c22b24aa090216bcab9057b13e4783407f8596012403f86991f463ce413282a511c109962f2877f0dcd01fe0248047059601fc7d1822b1e0e238468b82a5071202b479c8c81084213e48588b5517720b5c183808715ce2c146d08225218508ae165857280ff0b2c806844508f211f403f822b047f2abc486850f157108ae152837302ca007c06b835d04c901fe11582030596106411e903900fe1ca41b582bd1ffd00ce2839351067a0d34019903684530b2c02180cb042e10f40678501047e03ec1b08228847f033c28082cb042e08fc1b0cf391e0e15b427c82a5157108fe10b80cf0a0222f41bd83610e1a1cec1b383390452481406b81651dda0a947d5823e86f7033c28082fd042d08a6114820304550bf6783823d89f224b45dc8525171108a61658558819f1b8c87c40438196085c06780430452110c8ef87911c860d8411e4229842e032c067804300a64d4407d82290c1a297c79c8f070bca13e45bc8bb90a4e2eb2101c3cf09f22e22021c2fd26a203ec021820311ae08a668b8f251bf209cc2504203841a080c114839d04e634142b292a7087e12541e7837a873b2a9c563867f15710bf68c290e7073a110c8ef8da1010e0bf21ced1850406228c11e42fd873a3412067c0cf088211e41b182419b42021c68b40cf8596032c10b858f0de61b842808d17019e03fc52f80fb06623c1c6fc84f909420bf479240cf819e014a11fc473068908f61ce8f06819f163c2f885f50de622f430d80cb019e1254801823f01f2010c7b98c071ae20d1c11e80ab090a0e9426186a104821eb21d2c18b204508fe0678495087e46142c786f30a02032c10b823f04820e74786423f8ac62472067c58f0de614042f880cb042e033c07d90ef087e11e422440cfa30a163c37980cb074a43bc06780c706ba08fc12740cf8a020b2c47082a502ca413406743a5819646142c786f30a020e9421f4265849e0894132458f8596032c10b904b2092183c24a86e30e1a14041d2805301f615ce68b85599e4a12846fc43a588f2085c11483a508930d8c16580fb04560dec20c83ce874b085c23c836307490dee5c48b7308922e621b1c0311ae201fa0c6c18d06f618220b8c493091e344a065c0cb1dca41c464240cb82e2032c095c49920c6422c7c68e5b0ab21922065c171042e32140958e6b05d6118c7c68ff90ae600c42f485c506c6012c53582e316ba032c1e586e486c70124498927706c60f2c0eb842a85d700c47c68f5b05d641fc0269001041a0d347b9412b9f1a3fe490d89271cd6118c095857382be05d47768f070b1238ca095c0310bd21714095804b14d60b8c5ae83cb0a47075c291412b809224c493b83cb0255145e28b89348acb2fd45f9827105961bf47764559841a1ba20b8c1711a2d04e67798229027108ee11d8d908aaf14d424785b90ec615622a2cfaf019d13c623186ea88c3130481e445789f23a52200c3830801106e0438d9c8833021c6a084a11b3908ae1158f02879f344c2728cb0875b17945d643a5809a00cc28386c3073b13e41c2cb79125a14b45dc42fd96f22ae45dc8b05054a149c1c4816d175a0c1c4e881c702ba04b217cc16b08aa0142165c26d04e63392115cd051d3213f210bced51e963cb410b808f0d7a0a547cc8c1f02a23ec47fc81231b623cfc7028e3d11a214dc78c807104550a5604a8d288527119c01b88d518623c6c492930508b61cb423c8481088210fc2f8860d24023bbc84c84d90df23d5480f834d070a03ec0554289806e119c6e5911f170e2492120c5e507de338c1528abf154e090428e8aae848317941f782a519c62a9c55f85290a2224347d78ab8845711942e6821f89ca0aa210bcf2d042e025c63242179e5a234445b41f786ae44942af41f18176441c2af41e58efe38b424a842107de15b42f285410a7e131c4038f8703ca0d847d1821680bb42ac22b40358e62020401a832f00ba1e5c2e18544806b01ec14d803500ba1e5c0f885c30f0e3bb43c080810f663f1c166820b0c7e345c64081f7052a19b42ab8f211bf20ccc5d941f7892e07dc995874e83e301743cb829b006a01ec2e182cd04161ecc040841903e23bb414a81571902036c27684ef23ce37e419983f306321b6c585405d80f600e60408f36806b1ecc803821f006a1e5c03d8d17050602043d98fc7092e1d3c01c805d13c20f3c77682892655087e3d9900701020a0c0f8403580f6125c3d980811a363ca42de821f045607c401c87390b0a00d43b98e6e806b020464180351d42107499840398f661ad43c64035859a082c3d9803500720a2210fc49101020a6414a8eed08c23a820fbc4970c16211c86a41f18ce2181c24b87b3045607c433a829311d907c63388607092e))) (q (q (ReplayFast.packedGroup 6 0x154c1518d81113a227c45088410b0621bc44190c91d3a027c0078029000219143208d6923e2012a05ec03708ce031c1918243017a116c492845f08f2426422043d3a04e38921e7c80f234d0dce0b281dc866f001c763428988f211fc1f7406b800e3b7410b83731d8e0cdc144806b01810a2624a906305120dee324908a866f0dcc2f28ec7092a0cdc233803720c6422c6e584e70d4a192219bccf50916082c42f80891afa00c41e7923507b20dec626841f0e020cdc2e08dd71d82385c47f83d286f7217c2e084f906f50f667208c590e010f4e313830a879f085475e82a510be170488d437b957e0dec5d643ad8e5a117a0adcf211cc613bc0ad80a110ad0e7601192f086f701fc15241298252024c46880c086e73b1c1b98cf4858b139416243739d660ef446880551d9a3af40a584370cba41c476d4361877a33d219bc1550a86062c0c487a525750996191803103c60a142b380211d52464210fd28506dd00ce55f8aa70a52144428e890d15723ebc557402da0be3ec443140078066001c016821f04ca0a8210fc02d006622dc10b8033000e00b419b89b50077023c10f8c1f0076010c7a2808f1b6a14d42dd8ff902463ec425290711cae00bc0e6843d1f5a012411e421f9ff2048c60f84a51e2637cc6cb85bb0a6a41c40218e5708c6087a0e6c0310096148c0e692a8866f001c01982a1812a34ba016c12b005905a62938abe805b0794003c033000e0a8413282a1006622dc00382a1042e00cc4da8ff9183e048c0b4804308c6170404783371b561af4252848b09a221fc7f488910a6a00b415484e51a790cde4da8c1f0086118c35e84a5091617042688881111221fc7f48f8d04ce3fe40b4812300761fb419b836106e617ec90d84df086a15543d88f1109f22eb429781cf25d6179a1b9cef91e8d0d8635e84a50916134443f8fe9112214d401682a9005e17ec77c84e51bd507ce36e81f2854304ac00342659f3222da110c465055100be7ad921b09be118c154402da566088430f40078066001c45b8007006623440d240078066122c35e8217012a080c1508373000e17041bd859909f2419c1328360800f085c01982a106e6025424586bd0b7614d41ce843708ca166427c8e9d0e46324c5ee917910fe21f4420886b10f64324151800b001a00bc016801107d6259c315862908a623a447588f109c210e4003439d842e00cc10182a106e61b0a1bdc08f19310dce10180950676170435e8d0b09f234cc69085e506c308545d6433b806214d482a830789161af415e8e9d10fa21ac68590c9002234c2150c2170066080c04a81830542025410185c10d7a078c4518d0b09f22eb469985e51a410b5e23291228543023c2e082bd1942122c35e8e9d1102222443e886b10fe224429a8031246a0a8407880f901f6415416b84f9219238940088cb885af153c5f88caf0f4a385495d818b0c590af62328d0a854300c491a85350a9e122c35e90e708c63a7443f887d11223fa4435887b03c6415401082a121920a8c008817f180a4aec3d28cbf014a32e42848e148543122c35e8bf1054233ec6a88727198217bc65742a18c3e0d5c26f84e5198223d46574265994e179464e422d905a1ff2115c03709b213543358020845317940b6842104ca0f7c2b6421188f2418a019c0331e6907964688bae81ab02ac11340cb8bca4bbc0f240bd9e36151406a40b181620fba019c0cb042e00cc7728f39190202f43808da10422345c60f81511f3237e4719812b1e4a12bc78342119dca320411440bd9dca02f47fc8c1f02a21fb40918df91c6604ac6d0809b11623c1a05ecee5042200dc2338041017a2492108c1571a2e00941368c8118fe3b9478382111e4a179410a822b1196437c15080ff258108ae2f284f91a2e055c1368c8118fe15b41528aa9156e232c29090df01fe242210ad1df0a02033c34c42119dca16e41088e33233e232a108c49300aa04d48d3880f102a47947bf86431cf9083e283833d133900ce065803304070a4c063c467006e40a423c845b20363c6c11680bd817a13540678442817b3ba428140338196085c0198ff9183e05447cc81691f1a0a1c01d80bd243610d47d382bd018d02f677685fb1f56031c22b84f91e0602f41078e2a818f3bb45dd87631e49010e24c892721de412a01dd1df0a02033c90d40338196085c021803300fe00ec06386990406084427c8f0d1a0a17941398abf0a26145456591a3121908465da8ab90c9e09cc1388bbb15ca3472101cf07042e032c021803300fe00ec0638d1709f22ed41338f210d320a1477684931bf2008c0a291a713a2203c0aa85771c662eec3238efa818f085c0658043006601fc01d82110406078c10a8219008e1c7401084d9018e13d2101c445040634141398ab9155e0b5c28780fb1219080e23e84f9176a2ae4327827304e22eec1018eed03c60f4c07d88e68423085c065803304563c0c05e8535050a0844776422b842e032c019807f02e20a147768d1709f2320447d84ab086e3c9429a929b1e6e08a604387011b4108466358d0505ea225c7fd8e911e161c04361403b887a1834114803b0422099c1398271263a34745fa81e51dd9084621e82290c1a181421d85fb042213e41158b8914ce297c5dc82e30a3e4b52108cf0d18d2341463585e5098e124c20f91630af208446f6422b89f2) (ReplayFast.packedGroup 6 0x42cc0478daf1ab235246cd8dbb0a6e139425186bd0b9a0882017c2e11ff2048c7c68fb1093204ac60f81511f32046400790e1031600bc6bb8d7b1a9634ec251853709ca173423282a9051e01ac353402f85c242cc0c582e11f6204ac7cc8119001e438419180711b563e3414390e10646178c7c682671ff2048c7d88c1f02a23e640218463005e351c0f88d56805f0c8c2e6802f1a7a07c46a6402f8ec600ba035c5e300d5062e17090b305c20b947cc82eb1d9901ae25e879f00d618e415f818a85d7003c170811905ca12a42f1812b183e054418b8ebf1c42377c23285ef03e2223c17586a6862f003c170811905ca178c0958c1f02a20cdc3538ebd1c3e377423283170bdd0cde1708f8d050e0cda04fc09f0a6e387a19bc11905c23fe47c68267001e178c1728fb11d661d8c2548123183e3e6402184630b9a00be37d8bc708ea3eac01743238d7a36d218bc88f05d721ac2278e5300ed0b96047811885c30b8467a800f21c20b841de811885c3046400790e105b30254115c08f194107c62e684e50a6e04c4154418b83161a7a08cc22b023242cc7d88c1f1bb23e647618ec9091e3bb43b1814902a23e3470c853701360a1c7418027063213940f84119845642cc08c42d788b642ac3e741199e7208ac7cc800f1e4a3cd47c682871f623bb460f8f991bf2046490d8fab09ca0b5a08ccf9902a2307c7d88ff902463e341338df900863bb43b1848f0bc6137c0f98435087a3e9c08c8e330a6e157c44b888f1ff621947b58e9120ca05fc16c8403082e109c0e583b5203a093c18c8225062e3a8216cd2e503b50b5e138876317422acc16c82e705ca2b8c5a78a61044a109c93942c58842178c0e0422b84563b1a159c49515d21a6211dc4210bc608ea0fbc763086e14dc3b2880b10da223c0fb422b8456345a151c39322be1f5a115c22b001d08ee0c7815303b108b624a83248457021c10bd0e11b4108062f1818f0f26055410080e703b21f842d742018a7a063c3c9921501ce4b720e0c0fb06e5062e31086e10dda41bc1168cd281b71d9440e406b862e0704100400f800242cc007402d8b9a0b12007c0010102121c000818b001e02040168cf51a5234c468586b70c7e30042e084f91a662ffc2f2877b106a036a016c00f19ea003c6948217001e0004040818b1a62342c040821d09f2170423286b7268232dc690806b09ca00b48ef88f8842f003c69480010282003c040818b268201ae6988d0b1a421adc2e082bd00d5062e0078d16802f03ec0c5400f8002020431f800f1802085c04a8edd0bca1dec60a80db09de139c276862f214e10f430586012252131c2378f7d002e121c2614217801e000404080950456083c03982171da908ae00780951daa000404080fb031601cc0078095042f015406ccedb1d9a3af4066c5c10199003e0008081090e003c000808118fe3ce464085e50ef6036c31784e7214e44a421e860b0a823c047be84c3002f439c0e58016801f3b1c7968f2500020364107800e81c34d4428380e100960cf422c400f9e723c1c2ac8df909f209bc16f84e505c23bb4210800e841f125c23390632116181c11584f481b33cb4000808101f6062c0a0803911963ac41598f2501f61a4c5348eb1015a3c1c2dc8491086e13e406c8e33026a083c407888f208e137c8508157004a09ac02f420f896221ec29d924681b32eb44968bb70e4a184c63e8e33026a27440e181cf01b1062e24b846720c6422c7aa908d006e13ac3008eeb08be0ea41a6884a8283477c850820e81b3288c5aa83e110560362066c4f908ca0874016406b89f2087447d802d886e14d44b3858310da227422686810b21000600080071db100060038217000200b419b806b02563fe40ba8eb302be030404680cd01823fe40ba8eb302be0bac231840b1d7903366bb8d4b08ca1622035c337042e00040168007025601ac0608f8d05d6118c0a080cd1d9a3af46ee8d7509f203cc1e9414185d6118c0608f9f226a3acc34e8d751efe220c29890711c8101ae060808d1af900b60008007042e01ac0a0812b1f32054475c8e1b0b8210dc23280590a721bfc2a98d7b005a3b420a0c217000e0004095806b0a6a3ec475987631ff2048c7c68267013e16ec245855d1efe220c66281410fda39020a0c06b0a6a3ec475987631ff2048c7c68267013e16ec245855d111e21ac75e84771af9027e23184cd0af901ae7cc8ec3091e3ec47fc8c1f02a23e3475981231bb2386404d82871d06009c18c84c51c2900060038cf500020cdc003820b024e0c2425d8467047500a670f8d5102ad000619b8217000e3b74035800119e9003e5aa91df169500061148089000223446be40018842082c000800f1d9a14d40188055091600a41ec9235013e118c662887f1122062c86f81411bae0fb46f0418b984605060a3867c813f0f64873935105ae3af2014c53500aa122c252801708c641c47208cc510fa00a46ea8ebc80533a346f082790d11005e01890e706c6013c6b88f7509824aec1a381c7213d003e0448055091612943618d7b1fa610dc29a85bb028e119427284a10552193432291608003022402a842101f6059485881dd02fe16dc0008ecd0a6a48cc23184212162062c0bf848b094a41c47208cc510fa21ec1518e171d8204d431380168003122c10581410d8635ec21b853508ca)) (q (ReplayFast.packedGroup 6 0x4640b48e2d0b6e090493290e102ba1e341e4840f079a0eec2c2827303c622d45f78bf50432092c63941698d7605a20aec72b0e02065208cc0330086003c3d983e30d760464716878b0e8e1d34776840704e2345c465803124b648d40fe878d153a15d42b787d5026626da08cc00f1dda101c3d98b6902ba345a06cc7b30afe0fcc14088ec81571d643d985b70f961f4c3dc857f16ce0a045eb4043801e010c055875b1d9902ae00787b30066046435c804303061e3c055803708ce396c829818a8157010c75e800f00861ecc01981190d72060c26b84a3015643842f388fd18b23b5438080d881571ecc055878e8307003c3d984d7178e179c870836082333b1c021c033001e1ecc02181190eb21d6c0c1800f0f661aec2eb81c721c2179c3dd88ed0e561c020e3c09505dd071623380370526235461892e9096e238c22d872709b5046600780330232010c35d85d7001e1ecc0c181e3050a0b7416c803121c241542f381950f761e343c483c90c1a08620c5c467006e062c831844308f218347ae845b0f123c6c26d874d0b91062e38a84350f110466021800f0d7600cc3d9878f02320254245800f0d761ecc2eb8bc70bce438445486c305de09c4203806316d221fc44281d10ad6223499789368233119c5c188d50526058c49b8f55230a14b45ea4043801e010c3ad8f248087046400780330f66062c0f1828505ba02ac3c492650dba010a0c5c6bb0f66090487090070bce2f1a0c1c5051f823e2c77886c682d30a1456682731a2d046600786bb00661ecc3c78eed0eba101c08c8b6902bb021c15b8da081570b7405586dd0f1102ae0f1828506820b743c480438dc61b841794033801e1ecc0198f991ff2307c7d881230f1e02ac35c815d1d661d7426b8f8d04ce010c2318ecd02c3122c37d846908ea3b9c268415d801e00cc7cc87b31f621e3c055812b1f32175c35c8fb100e2122c7c682670f661e3c24c8c1f0086118c268887f0c6e023c0ae875d1ded05765e38dab21c2179a055cec7001e3ec4776875d1ff21ecc35d840716d2072c0e78937178e1cf42958bd4806700cc67a8161092a40a40ab8161001e0574019808902d2438494580310bae1ae424587b307c60854055846309a221fc43e8fe910f6060c0c58ebd09f23b520c5c7b317721f343da8b55177a415436d418384f24a5c32b84751daa1cfc76d40ab8062400c46b90e71eea35c402780cf01f2089c1d280aa82d300cc6be4161806606140b4803708ce05845f58dcb1cb603fc07c821682c30574019800f02d22344346846711a200dc35c8279011235ec37490531b0205847e94169806633d40ae8033001e1ecc26b86b9091601540b48e851d021194031843710fe02244488d691fbe4384708842d233e14d42a98e8c82d30574019800f0f66135c35c8279011205a46bb8eb921c21d6c2f38ebb04422f1c55f84a11d1207046eb416980663b34019815d001e1ae43d9827901121d6c11084a3001e1ecc26b8d7d08ca43843448ddd01f60a8a0b0c6270cb505760198ec6816714d411c4033816600cc026c495205100ce0ab80b3009a00cc00786bb04da023c65090e1042a0a5468584f915720a949579071199214e418340b3809a00cc05988d1045502ce0268d210066023c0268ca121c20cec14a40638946018a057c4a9094a327a026c0950067345c0ab800f0d7600cc233818b1e4a013402480ff015e05b407d849502ba1a640678fbd106e47fc7838df91e5a13e45828b89016627420aec00f0d7600cc0c58f25009a012407f80af02da03ec21e816b03ea37e40ae88ca815f0b2c35d87b31dda0a942038a3b05a62a749518a7c809b00cc00787b30316119c79283e30d7601340b680af0f660f8c24a8699019e47fc28082fd1e5902be23386bb09de3c1c6fc88cb0062438402591df1e5a115427c892d160a02bc4e8415da55e04b2026c2cb0d763bb4152875d121a2b2c566852b0a4a2afc2b78aae8067062c165800f0d760a3c0198aa7054a345c05686bb0f66013424a816d087e26fc09681610a864ba40ae801b05f22c04057892104ba071c0e288f3072a15fa026c6bb0f660134870841a809b401c33440339a2e0afc24a843f009a003c165828f02d2060c0438da10f66097407f816d0d764384170819505ca15bc01982eb879a1e32172c58b03d204b40e8921485c34a4c86f404d857e003c24a843f0d76139c46b87b3009a014c30e8f15070a146428b416985961aec77682a502d2101c3ae8acd0e722a7215fc18b001e1aec3d982bf01f2021c6ce88d121c23c0c79190070bce141c9a942bfa1ce106a147c18b001e1aec170828f057d0b861b68d12851f400c4349003184e309424a843f0f6623448708cff1bda477c6fb8dfd032a0a3a0b4ceed054a1d745668acb0ade05a215fcdf52466106a10bcc67068e3dd20c5c217001e1aec165848f1a2e13940c54217842e03ec6fc4217801e1aec165854f057e37e43ad854f05961aec68b80870b9e085c151c1650f66179c5e381d5157e07041f882a2857f1ecc776875d04430a9411042a38f663c7c74491750f190a3e27c934884431e3c566418b828e1d6c7db865b102a11d498341198f661e3c6898b690b9e2f1c2f38fe1054627c2035cfe1178d00be3df8ace801f003c870811905c23e647fc8151183e04ac091802f1dba) (ReplayFast.packedGroup 6 0x3b1c055809f08c642cc7668eb31bba00b4679868904ea03141b440d389ca034a055cecd2466118c7589255183e03ec87080aa81a716ec38340ab97da122475986ab10aa034c6798e87015643b2069c63317da122475986ab0b76331429a887f0552204441784df0ad219940828cbb01a6098c04c8371212232f44198e1080e3003c02886d1216600a4870800f00a21b4403880d9013e118c35580951a4202546948095084a03a6662887f1122122470a8cb681b301c401488d121c20144039800f0da2004438780951a423ac417b885511a248cc231809521c2050492a80fb1a520364134815681b318cc11b86ab0b76331429a887f110a0aa4448884f09be127c2b487590cca3eb4082832901ae32ec87191e304c603a4153909b03860ba438183a30a1a2a1204fc4970062439c0278441087e42947b986070b42089a038ceed00e200a4870809f1a2d031685081f31099027e796826f0ab101c6776802900a23ac41c98d171e4a003c368863310aa234492a8a6921c23ac491980fb0022490c24880710652093c871833f06ba027c081876b029a13ca04fc4970cee0d1421e837101a60264719810d10622054419815680e343847589243001e1b4442a88d100e619942b484df013e05fc0388f2c813f495407d80312576089412890e3004203140e94071892216e4823888f113221ec40c85931066115a028d0710053014409b8051001e00a424386d0802f125c845860101f63d5408c80168053003c008805100523acc08180810972406c34a8dff00e1014604f800f0da242cc028409f813e3e64028409f810200a4759800f0d5601447fc8151183e048c76380d9013e3b3c75f84651c4207c46ef409f9f1a3b1c76682670ec6027c0ae405180523b1c1b08029805200dc233813700a200a409b812b001e040c04084b90022406c34a8dff117201c6038818280a301440b4418588ce00dc80d9305046208420c1c4b92036186401b88e308ce2494020812b018e0a9473f85e31f0a16b427f89d702f61e8c807836f06a646141c790a307c905a6368800e826f119c24a88d720c6192424a906309ce13b41f38037001e040c25c88e320f1014624b820f211603ec00b860100a2046625b8eeb203501c6149806b88ce00dc49284b909fe16b43d1806a8073170480440338ebe21da014c00f00661b44014808f007100d627792ce80533684007803300521b42019c119006600d47cc822a806b00cc00786ab010201c4047813702a2307c0c181691b06361c6a680351a79060e6cb8dad1aae00d46a341699b2a3e341338ff9024611940ae8daa826f003c355808100e20464019808f057a327432f8c97194643b42e6827110fe05744488fe90f8e04dc30f8c6d2416323a0aec7630b9a0582019c1190066020479a8eed0232003c355808100e2060c6d0800f0d563c1c0ae80111a2e05447928271091e1d8c01580571bf238cc2728537095e07dc2be855f1e5a1894231888f0bc61e7c0b441838232307c68b4169903621ac22780770c2213dc46686a282bb048c7fc83a68233025446540e99002426c1a240d989463032055c87f102220ca043c3611d8d01fe040807b89361dec2f28103053e487474583ef0772426c2a0853f245e2004394860280d700dc25c88e3043d010e18c8145016900ee0298933242500d623281f0805f1fbc8a740118dae020436a400f80220204243803b006a0044007802f21c201ec76a403b802242cc01a802f06c100d6763802f802200bc01a90e1001e01ec04a803b1f3234a201dc02f012a0044007803521c201ec3d98081032a0cbc2eb85e70f761c2c47281d71a523fe47d88f8d0aa2073201ac035005e004401cd0b3012a328201ac08f005f0044040800f0f6600bc01c90a10ea600ec01890e1032a48d401a82c303fa19bc2b7878c8077304c4264039805e0044040800f065e00ec01c8da107aa499487087b3010206547768c811e5a055c274879711be19646fc40398072004201dcda121c200d601a8f2c80673e6468b402f802200a604390b31a2d00460088ed9002200a409581e4805300a47cc802e805300a44da802e8053003c01486bf00221ecc0178ff91f6204243c78407011e175c019875f1b5a438401d8f40806701ac5b4402f8052004415040299e6a004601989b50066010c017818500221254831908b08ce00dc6e58e5b0c92090c492872f1f5e36347b64011805e010c00787b300660f8c716807f015600c4870815d0bae48d494580d91d7a175c87086b9091607b4031846510fa21ac62c8ed50e0243240148edb0a72004206cc6b9091612543d98eb303fa1d740f4838d0f1615d42b7874d109210fc34c839908c617ec95240ab80fe00bc1b0407f9d8e00be017800f0d761ecc019807f11a200c4870815d012a0a540f19055114602ac27c8d0a81572ef43cb8d3080ff0b64017c00f0d76010c3d9803307c6125401787590eba3bb40b68e6501560364120815d03d207440e490e7207212040ff843d03c60a1445a835b043100be0198119038a046400780430066060c1208d170f6643840ae83e302d21aec139818b0ade1a642fd807f01d222cc44581c7005e0f340e8823e805f1ecc870815d02da2124017816d07821f5492d812d1bf1071e56587df079a083417183be83170bac55f4183801e00cc02187b307c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2a01ac009006a42cc093403f8186229a01ac0c30182024c061800901820234007c29b1941002600481051b6e030c060800b01123fdc69840098186041406080091b6a002c0448ff71a5d002606181050182002c7fb806501860414060800f001200d435784890b9a018c43f8fe91b161d8c13d8eb4806b002c06180090d5e189c2448c970ec600d43bc870500c500d6004806b1925002664c8d8300aa1d8c01a827b029600240118eb50cba34fc4578d9322be4a446a7400f80ca030c08280c100163654007824925ae1b3c6508055086e129c23285cd019a154c29b8d55047636c2007c0c3020a03040328d951942055c21b800f04f2015435784a708ca0334344803f1b61019606181050182002c7fb81190112030c08280c1001604ac03284651e4e17ec2e686af0c4e129c24484d11a0221fc3b18fe90ca101962e686af0912055c6808065044504ae08c80c3020a030404485cd086e015c3578627057a154c4b385371a524ba4664411981860414060800b1fee02240618d0a820b06b40828c84821b3fdc18241059fee06b408d40c38186119c01b80ab001606a47b090531cb60d241a3818521323bac87784428187119c0618dcb02063c24324821080bb00dc233902908f2406c02e845a820700dc2338de4818700dc23384b708b613fc6e58f09200242ac061844281d3234409581a4816f209405b40e38c66125c33b8a910ad1025614c80950efa1b344698a8e81c31ddc22e40d98ef61b3403d40d5a6323efa069c16d23fd032e3f380c784f60e72062c41d0d96032a05ec319120902a620e80a88163125414c878702da2032057c5c11a5102a613f80a881571cbc1d6409f9d4a09841c084ed09ce0cc419f91290339025684d83a10efa0f6a047c6cd0c61021e2e08d1e80ff18cc141883f2105003e0128135001d01ee319926280d71abc2448c9704461734032ce6100c5014624c874b0aaa3eac90d404f8ec6052413b8160807f35148af8d548073097c8988e8e806b1abc30b402d86fa02840ac91db2342112a014c0310a16148c025401784de09c468c400f84f24a441e7400b8052003c08180110842005c005849502da1dfc1f7802d00fe0352016c00b001e004401480510da1002e00b8035005a003c00880291f621aac00590e1047600e4107800f0d5600a47d8802d006a005c00590e1002208ec01c81030da201ac01f4039857a013c251803920ce32ac0f88cbc809f32bc6838c99198212a40f840398946023c01c90668017005c005820f040500e664681f1191d002e00b8035005a00a4007801108423ec4355803901021df415e8d311a42002c68480e90246013c071400b9f620af49a0800b196a07c40638cc68017122415e8cc510fa21ac10e90c90016479201cc017006a00b40148fb1001e1aac368865f057a00e46788ced195633cc945859903e232548cf8cbc8073003c3689071005a00a47d880350455005e007801100521f74007801100520b14014816501f600e47aa80bd0102005a01cc029006a3ec467a802900ca003c00880ab00710196014800f006a00b47d886ab0da2197c0328ced19e616648388c9480cb003c36890710073003c01680291f62004401a82bd08421aac36180af011e419c8588c9f007205fc27c90ed0a6a019201ac029001e00442108103018a1b4424b877d010e05b403d83ef0bca00d406a40878052021c87080b0810f036400780c50da2083c06c8095001e004401480c50da200b47d88073010e027c231877d08421aac76680c71bba04b406981f11c39036600780c50da200a400880951f62021c055c42f0efa02aa06ac28d0f320f141ee833f1f79031e0a9804e81570a3419480aa818b41c401480b19f620254043403f806e12e4471803e812b0254016403f8972406c30c869508ce00dc49284210206031c73f85e309f611ec4eb876f112a00fc1f2836b06dd00b60148fb11a2e3b1c46090e10052003c0088421005a1b4424b877d016205b4144856d07de179481c84ed0a8207748b683e88163230401680c521c202c479640c5801e1b4416780288163003c0088029005a1b443be88c1051a0ca4055815704d61562055d255063e3ab2028c4950161013e146912e805f12543e1402da0e2232a014c02d092a00a4468800f0d5600442f2802f00a21b443bd9215009e02ac7598ebd1f3233d4870848d1bba051401180c51c3a026c1638e87063220cc4098811104a21fc05d80b50a42018a062c2c71bba123421b81571db6387c13a821d061502ae0168f990ece013c016800f0022179424a80510da21dec90a8029058e3e6446880ab012a342a055d0e11f32025469488d121c200c40708f990bca00bc46f80ab02ae170427c8b768157025465b404f9d8e00b400780110bca125402886d10ef648541638eed005a003c00885e5092a0144368877b242a00a4468803121c2038401788df009e3cb47cc8d1711a23c1c01788ab0bca12543bd9215026609bc23188d121c201cc6fc84f91e6e02ac02f846b08da1aac0ab8e330632026c5818a850cca15a426f80bb104e208445d8f6b20b205fc2c6868f257502ae27c880f102621ac41290c902ae003418c80b5160601c629080ba809f00c4873804f06ee3dd407c84e701a900be2f280fb02ce00bc01a402d80524384468800f0d560144368807300e2) (ReplayFast.packedGroup 6 0xa643c3803d243a10740b683b907ba027c0478351067e0d2c36e81ab21620cc2047c2990f0e10741dc816d07ba027c01e849509d202c427680a080f746e422a8698805f00f4017802700730a6c08d402f807a009c0048495005e1aac359807b00721fc203dc29b011234cc01cc77b00f500be01c800900ca009c01e802f08ca138c253808f091a134443f88111a8a055c30a8d8a811f0a6c01e8ca0807300bc004803d004e18fc6008283011e175c6dc402f804e0a0c319802f00ca111c004829b0112138c46f803d0c7e30046808cb717fe055c18c80b5199205542a18189015e006c00f8d99007102d62238089057a125409786ff1a5214f42f08b0715fe265c83e843d0cc615e2057c5430f262172017c089004e0a6c31f8c0100120a0c04785b2804f0194013800f1f1a0a1c017409d8016038a017c065088e009c00580c1012e00240078ff902ea3acc0af808d005e35fc710846504aa162476b402f804e0024032800f088e002c06080971ff205d4759815f1f1e129c24586af005e095436880e2805f111c00580c1012e023469d8d4b1ad211942ec80f301361dd2007c447001d009e004803d004e3e3c017824919fa046a017c009004e400c23184ef1e4201947c7803d086e111c24a80cf03de03ec67e84e31dbe107481086971f5a15b426185010e3e16dc36783270c1e17cc8c3829d0a6607a401787f1047a36ca017c0570112154c69a402780121254890803d00ca00240178027018600f404e80891b6a189c01e80891b16351413d81452606232204ec03d194234bc223808d018200ac0d484a70916189c5ff85991a521784031c24704923c9c0f1827d00c6084c15382ad221204141af406384921c82013c03d018600bc01e8065094e0024013848d0112119403184d110fe204404e80af021218546a340af804a022401e92ff10b6469a04ecd6b019618d2031c03d0112055c6da80250b6e02242468055007a153c31392ff1b16351460d80c7028a0c642e08817101e204c62488c91b623fec6ea88250e821d842fe853d0566027462d4027805e00f4032800903de018c650815703de009c6974071813604bc03880b4804f06a4313802b099216dc22382bd094e340465b8bff062602bc01383190bae34cc1008cc9013604bc08385fb0caa0d5497b88ae820f026c0158057086e1a6426f84ed09ce02ec639882710423fec7b5886b10123ad4227807703be1d6430884f70bf21be43ce811f020e16ba031cca102ae019400480631a5d045e868833309da1a62031c057088e0af421b84a7092a153c245855309a221fc6808cb717fa0c4c7f48823004e0c642cc8ef91d6a34a42fd85ff0bfa1d643a08e650d320274467402f807a018c017811a80c700f403180c38d5e36d40448d2e80c70194223800900c6030c0498089018200f42e085d71b6208b46dc40c380c6019422380090bb20304057822d0b65018e03284a700c6123423284d110fe20440ab800900ca111c04980c10112123401e8d451b6a307413c80a90ded018e0f7803d194200240b6806504fe12545ff8d2f0152122c31380630186166443f85fb1a523fa467b8e6480cb019401f800b0182025c75e40e380021ecc2ed840880cb00fc03280c101c60022082c43d03b620f40bf8683115d00be124803d001205b420e885925ae1b3c2f28dc5045a00bc15d40e3807a03340448d94819b3e6468540c3883a00240b6803d092a1a6446b84ed014215bc3bf81dd0d9e012490b40a1883a05b492f8e6502d63fc41984065801200fc01e8495011a024c8908c98807f002424a803586f6418a004c0350186002401e800b0182025c7664035806a002401e80c30016030404b8eda806b030c004803f216600d201fc0c3001200f400580c1012e1a9c004803d0016019401f8f8d0186030404b8eb3094e17542448031022a0a1c7ba846309a221fc4488fe903223b62032c343007f030c0048035807a003e00580c1012e045a004c0091b560224004803f00163fdc6904009801e36dc00480c3001e00d4005829b0e3500d606088a7012e0f0c6c0400f8012030c01a806501423654007805500160a0c31990852196129c24b84891b16055c13a80e308ca173492c80cd21da36e46d886ab107e178c8ad84cb125210f402488ee801f002401a800b0142003a071c48910fe2044056cd8b215e055a050c0350016002403280c300ae02b4050808905060a6c253863f1802125c5ff8465107203348768d331a521aac214883f22b6178c89e83011006091434582ad1eda16a47f140ad80ae002c14d84a7092e122443f887d112221ac071843701123404319828308ca173423b80ad1a5232dc8af82f7199214dc2ae83150ebe1b3469940ad829212242e684e50ac216fc3ac91111a65028614d80ac80ff03ec865889b067e125c90283b70142053c21e90bf00fd02b60448d0a80cb02b40048035020a002c20e80651a8902b60048035020a002c25384970c6619cc3f8800b264602b431f8c01183a01ac7b08d5508c607c2082c0350012030c08280890016107414d8065196d0416005810501120a6c24b86330ce634cc15e8838820b022443f889100160a6c5ff80ad0c7e300403585ef1991038e04480e280cb070485884970c6619cc03240e380160a6c685406b853217742a6854b01c501962f3859b0b46)) (q (ReplayFast.packedGroup 6 0x2652038c1570a9e016c03882cd041619ec06c80ef011f069404740d981de05ac24a812d02da19ec08d8161092609e487280f9064a09fc367930b12e501c60ab82cd0416153c02d80ef032609d409980250cf6045c24a81a5037e046c071816b01960c6406c863305060f8c8428963151a41f430084c70d16130c2f08071150e208429380f480e312543fc807109be2a1c8f08444837f09d40998025023605ac0658161063210dc31384930c7a06ac10280e9102e204c07c85e31ff6209429e87f909be0aca0d5c27b234d02f607980bc8353284c1cb8a10834b121c02640179fee002a004c009002d05c6004817082670024099419d801222aa0ccc00910c106560048f368327002477641918012346a0c5c0091a3106160048e6e8307002466b41758012330a0b5c0091bf105a60048c3882c3002479a415d801239b20acc0091bf505460048ec8829b002479541418012345209bc0091e6504be0048e68825700246fb4129801232c2093c0091b99048e0048dd8823f0024762411b801238ca08cc0091c2504360048e308213002471c4107801238aa082c0091d8d03e60048f2c81df002473540e980123ce2071c0091901034e0048f04819b002474a40cb80123c1a062c0091a09030e0048eb68183002463540b580123c32059c0091d3502c60048e82815f002475140ad801238fa055c0091ba502860048ce4813f00247504097801233ba046c0091b41016e02d808980123c92037c6270d5a12b40378c7880b700240278f991cd5013e0048d16807f1b348ad403989ca06fa013c2cd0416013a006c2cd0416003a004c00d001603a4006800b0182025c0049071001a35f4046800d001603a4060400f883a42c40b280fb033200fc5b2400d807a00340048081004e36d2006c00d001e016c0d4803d00124c34049801d0072119c0558f61023500e60078309004e0024006827f1f520dc498681eb1ada0ac48c1800f091a06a401e841d009e055c6aa82fb241236c413c86ab0d963e2c29c80391b72214c3298dab06ea351486b8f208073002498685f70a9e09fc7d4837103d635b415886392306003c24681a9007a020420e804f05f60c0438b85cd0d963e2c42985e70d5211e48258463009213440ed81dd10fe05fc1178123105e0e6c7ec8d58801b00e40068089007a009c6d54089801200dc23380811ede0132006c00d007300240078089091a00f48c192ff1b16055c056814b0ec6009440a8f7f093e36c43f28db90d72174c624847505e900360078309001e123401e8009004e36546c587e90946119413d849509c635140638145102e203c4098811108621ac412887f0e6636e48c182b10fca055c7df8db1063208dc864800d2089009e044800f80720a5c0f78039052e06a4004800f04920a4442c802704360ae415a831d17fe4b62007c039035200240078467006e01046e580ab01263db2007c00f013d00fe00d82ae801f00e414b82bd083a0024040800f0cbe06a401e863904fe0ac46b6930d24123ea417d85f703d61aac3658f8b06e200fc027871710a6179c26886a910fe11e4417904b0092076c0ee817f045e048c1cd8fd9199d013e1588639097a24bc027409f80720a5c0078d20813b119c7b0809384fe0de47d4404f897a107431c827f05624c347d482fb003e00742fb81e706f223743548f6d032603bc2ce81da80733fdc0f78009010200e4733830f1a5e06a401c8e5b1cce002404084670c3600dc0558dcb00823db46cc80f9263212e480d86191cfe11ec03d800f009e104c1879053228224946908d01010f1d8c032407b9c0e0e0c628406582f60c6c26d83911376266c6038257073e25da027cfab0f1e1f9408140399fee342c7fb8009230600e201fc5cd108900e600482b101020af401c8d2f001e0024040803d007e328432f8d291a661ae42cc403f801e021c004803d0d9610a47df8301049a099c650802b00ae0024040865f094634846808d290dd61d8c37f80b30b3219041198cc9084a03ec44d403980121f94007803900120204697403980721ae469940399a42055c6808313115a013c0ae8cb722be0bda017c24910b2031415c82b507c60c7496c400f801e460c00440278d961d12007c00901020134007802718be342a013c00f18be00f408d800f001206a401e841d02da00bc01384ef1cc603ec85880f701a206ac00f891e804f003c62f803d1942003c00481a9005e317c04080271a561bfc6b68cca804f122c013402f892a12f429e80d30bc20cd2013c16d083a00240d48c5f010218e413f82b124124c3472e82fb0d5607ac03d859924be2fe488786f109ce1a62007c00f092a00f4890811a801f033427181171f32125401e8009001e133c65b8ca101023e640ab8d010632246c69486ff09f234bc7cc86b9199234cc0aa8543031217942bd8cd51605003e7cc803d19421254004891b1f3200240408d290b32122c6974009804e00e40048487004e003c00580c1012e1d22004c027007200fc013800b018200bc013800f0012025c1ac8cf8805f009c005803f0182024c01380090da2002c00780e9005e030201cc00b025100be04680971b0233e435382550139009e013800f0219009e004800f004e00f400780891b6d009e7cc8d30801f009c8598065001e009c3aa8009004e18fc600802f007a01942238039011f) (ReplayFast.packedGroup 6 0x224074816b0b9e00e200dc549097a063c81782cd041610748fc8153031a006c00f80a501ce074c7b08d9907f216d40229319046a1a54181403580c6002c0318005097a00bc01a803b08c601040219183078e0b341058dff1cb6372c01b809d1ec2116c0c9878f0e22104c0434041897a0f1c166820b1bfe396c6e580371cce02747b0845b0fca064c3c78711082605343ae80648077018c002802f006a12f40219183059a082c2338dff1cb6372c02083c7049a3db404e832b0075010e3f280048077064c17b878f02f6104c1e84035831e12f42a4902f059a082c2338f610562104c3d38400805f1bd4002c16100c6002c07c802f0b72013c247854f00c601fc01a85e70076010c0b580fb265a064c13d91830009010e0a38e15111e3dac867811a8077153c2f380630b7214d401d80fb029e48140ea804d03ba477c0bf81b7125632b4060403b82d6128413d8070806b1b2c03184290b72153c01a84a1007605ac0219209000b14d4247854f03260bdc17a888f11323dac40c91a71066001443c811880871b2c21482cd041609243a28a650c760c8201dc063006a12840b580e301f6053c7f382cd0416381c7ee40358d9610a464d402f8112013c021802f0076018c036816b200613bc271816701f64be402d80d101ae1074023834b003e00d202dc063059a082c27784e302ce4be407b809311b900ee0318ea502d500be031807f09260b34105803b01f2016c0c980e3005e01ec2e180af00ee042203dc063059a082c02d8193005e01ec27c84b3023501ee24980cd020e01de13c90e480b7124c13d90e5023500ee03f803b01f2018c0aa920301c6018c166820b1ec2118c02d403b81f201fc03b80e30a86018c166820b2306016c231803b0c363d84178807a80b7032c23b886d1022016c038407781c6018c0aa854300fe0b34105807708c6235c01d8f610272381c2ca811c80ef018c2a1815503120b3410580cb08ee21b443a8811103e016c0c9841d26660fe418182a7056a021475540438086018c2f284291f6a05aa021c02300c61794365842925de124c166820b00fe08a420a81931ec209ec02d814508c6203c409886b104a022c047810d01a6026c03b8043230602ca047d0e508ee041a045c5e50d9610a497782cd041605540ec8dc525ce381c07f80d480bb01747c082f4810b3db4206407f897200dc2338e671b96116c08180cf1dd1018e077808b00c501d607e836b009501c66b6819280c704147fb8085009d003600680ef0116018c082406f8cf61b02035c54f092205c40c5406380c6021400680ee80c73fdc02740078d563f3c0034057891e3a443b186d8801b06b40368017001900a61e580288073123c01c4053a4ca0992026c50500e1001e1668006807f120c2d340338a962a92015c3110b61007625f8470801f3f1c3d487510af10036005800d001e399c065400d801e1d54166820b009e003c01584b500ae0924006816101f2189c249801d02d6230c07d808909e2014a00ec4930c4e03e421b8057003a02240a3910d11490076249862701f210dc102811b01c60924015849502aa007486484631ec200ec901401d8926189c21b82050236150c436887310e2204445d88a1018e01bc0c983ef01d1003601584b500ae05840718627092600cc461915f001a022408d801d032500ce0b084930c4e12d433d803f0112038c124843704fa0bfc153803302fe063c75580db023500fe0b084930c4e038c01584b50cf61784124827d17de3c9c17f82ab055a00cc1048063048e3cf2019c24905560ab496c8f6d08463d4c0ed401d85ee07da00cc8051576201a00acdd5111d003e077800b009e00fc0ab8015009a37fc166820b0032032c2488165083a12d402b867b01f642c40ee80e302fe16dc00780f90bce14d49718095113a0fb40b04019859a082c065819300ba20547bf880f0056064c0a58491096a03ec071806b02c2125c141807f023614dc019801d030e03a400c80f880d700ac21b84b500ae189c0fb910d0236457c07c405d892242ba01fc04d011100d68f68b7b03a5007640d8f6b00ea219c0854019850610a42f186cd03b60c3400e8b64802b03bc005804d059a082c027819d02ae00d40448283002a18cc0b584e5028e038c2488057092e231c03586730196046c0748437005614dc04d85cf0ab6224c44c8825103200647db401582d613940a384910326017413a8319102e204c250884310ca209407c80150ff202ec11b811b0132063c2a4812106e200fc1d9875f01d101762128833032500d60ab80890cf600d4065849100ae05ac0b084e504f212847db80f9102e203c4098ffb1baa20940fd853701d2046c21485e325d2063c0ed80f1084a1e140c940359cb600d42338dcb08f242ac02e8163180d01c67e091e701ad013602688c5059a082c077867b00e2023c27140718cf613bc24a888702ce400c2318f21223e33f407d84e309863eb499686971b8a107438f85b70d9e0c9c858860f02fe17cc14e848503d214cc05a8cad026d010e18c80430a1e02ea021c0250085016e24980c6809b2314038804d01de038c054404d80e2055c2a7805b009a03bc08b8155032609d40b5814506320a0c4b1404d81de013408b854300ae05540c4819302c2032c0b584930c7a031c0a2831901d2203c2f282011baa265c07c85070b0e))) (q (q (ReplayFast.packedGroup 6 0xf4018800d06960064000800f0f6600b4003802f8ef63382016c2c92319003e24a90630d3200341a38ef3002a00c401e8011001e0b2441486a0801f12541f18015007a00440008031001a006400781d700571e340744001802a00c40068019007a002c00085ea803312fc0d182c10105000600a80190d32003419c9265007a00c43d9877f0822177c01583ff07ee0004016800709823802016c339069642845048665267100ae2ef8019001a1ecc00a8339068e0d2c932803d001600c462580072142282412793448033003419c849520c61a6400a803d0062064c00c802b0bbe141c0178c4b000e00cc201802d0ef61a6430383390e761ffc1fe92ba8067125434c802b0bbe006400a803d006200bc62580070c0e4994300834721421dec8318ef30066075c2ef8043019500ce00c802b0bbe00bc19c8699002a00f40188c4b000e064c016c02d07ea4aea017c02b0bbe00640c986990672005401e83f107f60ffc1fb8001005a4634003402d8fde1f14022400180021dec303873b0ffd00ae00a803d001644cc2f54019892a1a6400a803d001600c43d9801107c617ac00c913a801b125434c8015007a002c0188037001a1ecc218819900220f8c01c8b4b005a00ac89d85ea8057005401e800b0f6610c40cc802b16cd00b600a803d00161ecc218819916ce2d2c00c802b8a3e2d7200cc015007a002c3d984310bd6169425f853d03d21d2c38983870f15003601b8193092a418c34c801524ca00f4005803101d200640068507034e057c2a1815b006600ac01d808121421dec300860720ae045c2c08111008a011c33080290d0a1be43ab87e3009200b41738104805b064c00a803d00160104021802f005a030a024c38b00822d2c2868b66808f48641a286c5218d011633287fb068900ee00a8543007a002c006849508c2001a015c0150062150c24a869924ca00f44f1857b0eda1ddc3bd810f000e369c94986f8801b1254831869924ca12fc0cf853d0bbe2a0c00691870af215ec81585f30eee183c37c802b014609540bb402b8062008487e81e1040e00ac0338176803303a424a90630d3200540188019097e14f473b85df1506461c2bc80090be61ddc0738e0b0c1d006600c803b092a418c00a803d00160b5406190b3005b02440624019892a418c28380e9006e005401e800b003203bc0c98015007a10140824019802a00f400580ef092a10fc8318699002a499401e800b0062006401d808121421dec300860720ae00b41a7804383261a14263858101f213e45aa8b5300821f8c5ad8681032901065ac87ff21362c44020839701922be2016c6990c0e1dec85080150cca1fec3fa8f93005a4aea020cb57122a14945a3402d8326005401e800b006200b403e81ff01920d1412c80bf02260082016c193002a00c401e804b21b600b40d78a9907562be201dc015007a00c434880068033005401e800b0062010401d80191f5a1c343434019802a00f42e2811f00621e6c02492bb00fa295c23f84c1036a0b6c2bc80070032199c5014041a0da10ac1b3879a80772d245a8850d0a1e2d7c8df891680730cbc04081610d76041201bc495065a013c01a8015007a002c0774035802a00f40488104801312fc29e848522aa16d42ef869b00121eaa017c2d509f204ba016c02f0a1e1434487802d123100be017851b156200b45a6402f9226241c016c2df0209008e8e8828b0201005e3cb84b10b96060200ac0050119000e0028002802700c482a8002801b1bbc2a3800901d616aa004c5471245001e36880008007023401e8089020a002c003801500d2002c0038009001a008c016800b001200340038023002a005c03580310c4e02444689237025203140a0807309ca04f421b8e15224e224c0018013016d00560038343000e00240068023005a002400680070046005c03585d1012223440948175018a139402c8537002a49c2011c15d024e0d0c0c1802305a21284895812e8047049c70781310a6e016424781850062060c168802300be1284407812f1baa12fc16a846705ad00b60488190801b001c0068f9f0035009e04880a08037024402740178122062a006c00924ca001c0c2815d02d200c40068e0f005a079c269400d9f3e060c0b48053015a00941688055091e14dc09a805f101e375446882d480130414003800923ea013a004c091000e00248fa81828013002409382d1004d0026003801702de013a003c105006a006c0c98009001a1744202802f1ff23e340bc86d1005244ac00385e916b900be0c5819102523a448088038801b06140ae802f024e22cc27281491efe015c2ab8537025e44ac7074009806a006c0c980370ba2002408a89b5032a49940188193080a3fe47c686d100de00a45ae85ed0bd218ec25f913b220601442d280750ffd00260a1818b0322002474886270d6222cc3258df11efe0504006835706e219e40ba40378326060c0c2815d05da123c3b1849911a244e403082d51c1e10dc95a4035a166006c027402f830a3a440ae402780623edc250880f025e3dac0cb913a8037041400bc09101dd0036202876307610016002800d032900160408005002e018a002c16100c6002c01a802f009e00143f2801b004e064c04480e90236173c29b805d2611009e01380628037018c00287e522be006c0c98425230606740d588151efe) (ReplayFast.packedGroup 4 0x6409f8025003e004c0d58813104a024400084df002a00f400e8122803f04fc1c481ed0362165c0488123023e0c642e289630ae22a1a00ec0f308a1004e1c481ad02b2004c0a8401980220e240d68129012e004e18c80bd080a0d94540401187121e841348096801f02440944005800a003a000c0050002003e0098014801b41c400a4009804e02c2000c4950d32418c000800d067a005401e800b069210cc1f18011069a3bcc1a8849524ca003c00c84bf0a7a00748c3825b034203b40044019802a00f4008800b0f5e17ac015400f802a125493288f706a20d3419e9103007e1182006c015006241543d9800106a2125434c801524ca00f400685df000e1dec3008607098e1604007833d0d3205cc3e28e96801f00543d98495007a00342ef80072166002c34c800121420cf41a6824f0ef60d4493286010c0e131c2c0800f003205dc0cd92ba803300543d98495007a00342ef800700161a6400090a1067a0d34127877b06a249943008607098e16040079063051a07e48f1837f003e44a426e859f2575003e1a892650c02181c263877b069a0d2419e8f7d216601e488b901d02023ef406e802304b248640be87fb07ad00363d9800106a2125434c801524ca00f40068007097e14f405380e10af1003624a802e8003125434c801524ca)) (q (ReplayFast.packedGroup 3 0x13a000c001000a001c8ac801b002a00f40824007802a00f40048015007a3e3c0af907104aa42cc0558119013e02cc00b8006800300140d68015000200f40078f8f02be46a424e85710aee019c0148255071207b400081b1002a06b400886c9037606e40098019063224448e880df21f500662e2812a80271b240da81bb035206ca008c03104a6039412b8020801f00042778015007a04140f68015007a0e2400982a50b2e00040d8801109be1014007813b063203cc05c8827104220944328f6b10760ebc1b880910282171409281bd02ea05fc2a188db023a477c06285710ed1004e1c481ed000206c400a803d0022) (ReplayFast.packedGroup 0 0x3000203ba001c00b007a0052000c0350002064c006800306b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27841 : (runProg 6 (evenMask 217) (s27841,get4 s27841 0) p27841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h44 h52 h66 h68 h85 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z911,Z5205,Z911,Z911⟩,⟨Z1603,Z6090,Z1603,Z1603⟩,⟨(R u98 Z2573 98),(R (R Z7279 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3691,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5432,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2811,Z7503,Z2811,Z2811⟩⟩,⟨⟨(R Z614 u108 108),Z4917,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z5613,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2217 u108 108),(R (R Z6988 u52 52) u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2949 57),Z7730,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,Z5108,Z728,Z728⟩,⟨Z1483,Z5783,Z1483,Z1483⟩,⟨Z2380,Z7116,Z2380,Z2380⟩,Z3201⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3412,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u27 Z945 27),Z5283,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6160,Z1648,Z1648⟩,⟨(R Z2644 u116 116),Z7340,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3754,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1140,Z5462,Z1140,Z1140⟩,⟨Z1958,(R (R Z6897 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2854,(R Z7544 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z670 u69 69),Z5017,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,Z5676,Z1347,Z1347⟩,⟨(R u44 Z2236 44),(R (R Z7023 u52 52) u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7795,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z5129,Z768,Z768⟩,⟨Z1512,Z5812,Z1512,Z1512⟩,⟨Z2416,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2416,Z2416⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5333,Z1016,Z1016⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6336 u52 52) u116 116),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2754,(R (R Z7407 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R u85 Z1188 85),Z5491,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2000 101),Z6923,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2881 u52 52),Z7658,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z686,Z5066,Z686,Z686⟩,⟨(R u91 Z1383 91),Z5705,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R Z7045 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),Z7834,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z806,Z5155,Z806,Z806⟩,⟨Z1535,Z5841,Z1535,Z1535⟩,⟨(R u44 Z2440 44),Z7179,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3271⟩⟩,⟨⟨⟨Z293,Z3598,Z293,Z293⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5388,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1817 u97 97),Z6512,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2786,Z7458,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z546 91),Z3877,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1217 8),Z5556,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2118 44),Z6947,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2932 121),Z7699,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z5088,Z707,Z707⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2355,Z7076,Z2355,Z2355⟩,Z3176⟩,⟨⟨(R u65 Z859 65),Z5177,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z6032,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,Z7236,Z2465,Z2465⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z918,Z5218,Z918,Z918⟩,⟨Z1622,Z6116,Z1622,Z1622⟩,⟨Z2585,Z7298,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z357 8),Z3697,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u85 Z1128 85),Z5437,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1907 37),(R (R Z6692 u52 52) u116 116),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2819,(R (R Z7508 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z640,Z4958,Z640,Z640⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5636,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z7004,Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R Z7773 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z751,Z5112,Z751,Z751⟩,⟨Z1500,Z5792,Z1500,Z1500⟩,⟨Z2388,Z7123,Z2388,Z2388⟩,Z3205⟩⟩,⟨⟨⟨Z88,Z3420,Z88,Z88⟩,⟨(R u91 Z971 91),Z5296,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,Z6248,Z1652,Z1652⟩,⟨(R u37 Z2706 37),Z7350,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),Z5473,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1962 37),Z6901,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2858,(R (R Z7557 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z674,Z5026,Z674,Z674⟩,⟨Z1353,Z5680,Z1353,Z1353⟩,⟨(R u44 Z2241 44),(R (R Z7027 u52 52) u116 116),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z775,Z5135,Z775,Z775⟩,⟨Z1517,Z5816,Z1517,Z1517⟩,⟨Z2428,Z7158,Z2428,Z2428⟩,Z3258⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3536,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1027 68),Z5339,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1773,(R (R Z6388 u52 52) u116 116),Z1773,Z1773⟩,⟨Z2764,Z7429,Z2764,Z2764⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨Z1194,Z5501,Z1194,Z1194⟩,⟨(R u8 Z2026 8),(R (R Z6928 u52 52) u116 116),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2889,(R Z7664 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z690,Z5071,Z690,Z690⟩,⟨(R u91 Z1388 91),Z5718,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z7052,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),(R (R Z7839 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z813,Z5162,Z813,Z813⟩,⟨Z1539,Z5849,Z1539,Z1539⟩,⟨Z2444,Z7190,Z2444,Z2444⟩,Z3275⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3620,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1106,Z5394,Z1106,Z1106⟩,⟨(R u37 Z1873 37),(R Z6570 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2795,(R Z7463 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z555 91),Z3882,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1223,Z5567,Z1223,Z1223⟩,⟨Z2150,(R (R Z6955 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u121 Z2936 121),Z7704,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z711,Z5092,Z711,Z711⟩,⟨(R u91 Z1428 91),Z5748,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z7083,Z2361,Z2361⟩,Z3181⟩,⟨⟨(R u65 Z872 65),Z5182,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z6054,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7245,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z5236,Z927,Z927⟩,⟨Z1636,(R Z6138 u104 104),Z1636,Z1636⟩,⟨Z2594,Z7308,Z2594,Z2594⟩⟩,⟨⟨(R u8 Z367 8),Z3743,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1132,Z5443,Z1132,Z1132⟩,⟨(R u37 Z1914 37),Z6886,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2833,(R (R Z7518 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z647,Z4980,Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5655,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2228 44),Z7008,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2976 121),(R (R Z7783 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,Z5116,Z755,Z755⟩,⟨Z1504,Z5798,Z1504,Z1504⟩,⟨Z2403,Z7139,Z2403,Z2403⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z980 91),Z5309,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1656,Z6302,Z1656,Z1656⟩,⟨(R u101 Z2734 101),(R Z7372 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3811,Z475,Z475⟩,⟨(R u85 Z1178 85),Z5478,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1972 37),(R Z6909 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2863,Z7638,Z2863,Z2863⟩⟩,⟨⟨Z678,Z5038,Z678,Z678⟩,⟨Z1357,Z5689,Z1357,Z1357⟩,⟨(R u44 Z2245 44),(R (R Z7032 u52 52) u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3052,(R Z7810 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z783,Z5139,Z783,Z783⟩,⟨Z1524,Z5821,Z1524,Z1524⟩,⟨Z2432,(R (R Z7163 u52 52) u116 116),Z2432,Z2432⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3564,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1069 85),Z5361,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1788,(R Z6464 u104 104),Z1788,Z1788⟩,⟨Z2774,Z7438,Z2774,Z2774⟩⟩,⟨⟨(R Z507 u66 66),Z3861,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1205,Z5506,Z1205,Z1205⟩,⟨Z2032,Z6934,Z2032,Z2032⟩,⟨(R (R Z2908 u104 104) u116 116),Z7676,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z699,Z5076,Z699,Z699⟩,⟨(R u91 Z1392 91),Z5725,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R Z7060 u104 104),Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨Z822,Z5168,Z822,Z822⟩,⟨Z1543,Z5864,Z1543,Z1543⟩,⟨(R u44 Z2448 44),Z7200,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3279⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3647,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1110,Z5402,Z1110,Z1110⟩,⟨(R u37 Z1880 37),(R (R Z6588 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2801,(R Z7467 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨Z1234,Z5587,Z1234,Z1234⟩,⟨Z2162,Z6976,Z2162,Z2162⟩,⟨(R u121 Z2941 121),(R Z7710 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z715,Z5097,Z715,Z715⟩,⟨Z1447,Z5752,Z1447,Z1447⟩,⟨Z2368,(R (R Z7091 u52 52) u116 116),Z2368,Z2368⟩,Z3192⟩,⟨⟨Z894,Z5188,Z894,Z894⟩,⟨(R u91 Z1585 91),Z6068,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z7260,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u66 66),Z5266,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1643,(R (R Z6154 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2632,(R Z7335 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z406,Z3749,Z406,Z406⟩,⟨Z1136,Z5456,Z1136,Z1136⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6892,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2841,Z7536,Z2841,Z2841⟩⟩,⟨⟨(R Z665 u69 69),Z5009,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1324,Z5663,Z1324,Z1324⟩,⟨(R u44 Z2232 44),(R Z7013 u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2980 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z5123,Z760,Z760⟩,⟨Z1508,Z5807,Z1508,Z1508⟩,⟨Z2411,Z7143,Z2411,Z2411⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1000,Z5320,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6320 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7376 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z482,Z3823,Z482,Z482⟩,⟨Z1183,Z5484,Z1183,Z1183⟩,⟨(R u101 Z1996 101),Z6915,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2873,Z7654,Z2873,Z2873⟩⟩,⟨⟨Z682,Z5053,Z682,Z682⟩,⟨(R u91 Z1379 91),Z5700,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z7039,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z5145,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1528,Z5832,Z1528,Z1528⟩,⟨(R u44 Z2436 44),(R (R Z7169 u52 52) u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3267⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1079 85),Z5383,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1812 u97 97),(R (R Z6480 u52 52) u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2778,(R Z7453 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1211 8),Z5529,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2100 121),Z6940,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R (R Z7682 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z703,Z5084,Z703,Z703⟩,⟨(R u27 Z1403 27),Z5730,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2350,Z7067,Z2350,Z2350⟩,Z3158⟩,⟨⟨(R Z827 u72 72),Z5172,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1549,Z5871,Z1549,Z1549⟩,⟨(R u44 Z2453 44),(R Z7230 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3283⟩⟩,⟨⟨⟨Z346,Z3663,Z346,Z346⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨(R u101 Z1889 101),(R Z6610 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,(R (R Z7483 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z596 68),Z4605,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1245,Z5600,Z1245,Z1245⟩,⟨(R u44 Z2175 44),Z6980,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),Z7720,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z720,Z5101,Z720,Z720⟩,⟨(R u85 Z1475 85),Z5764,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2376,(R Z7110 u104 104),Z2376,Z2376⟩,Z3197⟩,⟨⟨Z905,Z5192,Z905,Z905⟩,⟨(R u91 Z1592 91),Z6084,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2537 u97 97),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3314,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z913,Z5211,Z913,Z913⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨Z2574,Z7281,Z2574,Z2574⟩⟩,⟨⟨(R Z352 u69 69),Z3692,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1125 85),Z5434,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),(R Z6624 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,(R Z7504 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R Z1252 u72 72),Z5625,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2219 u108 108),Z6989,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7770 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z5109,Z733,Z733⟩,⟨(R u85 Z1487 85),Z5784,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2381,Z7119,Z2381,Z2381⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),Z5288,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,Z6188,Z1649,Z1649⟩,⟨(R Z2645 u116 116),Z7347,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1141,Z5463,Z1141,Z1141⟩,⟨(R u37 Z1959 37),Z6898,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2855,(R Z7545 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z671,Z5018,Z671,Z671⟩,⟨Z1350,Z5677,Z1350,Z1350⟩,⟨(R u44 Z2237 44),Z7024,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z5131,Z770,Z770⟩,⟨Z1513,Z5813,Z1513,Z1513⟩,⟨Z2417,(R Z7149 u104 104),Z2417,Z2417⟩,Z3247⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3495,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1018 68),Z5334,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6340,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2755,Z7409,Z2755,Z2755⟩⟩,⟨⟨Z489,Z3835,Z489,Z489⟩,⟨(R u85 Z1189 85),Z5492,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2009 u104 104),(R Z6924 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2884 u52 52),(R Z7661 u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z687,Z5067,Z687,Z687⟩,⟨(R u91 Z1384 91),Z5707,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z7047,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z7836,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z807,Z5158,Z807,Z807⟩,⟨Z1536,Z5845,Z1536,Z1536⟩,⟨(R u44 Z2441 44),(R Z7180 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3272⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3602,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5389,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1818,Z6514,Z1818,Z1818⟩,⟨Z2790,Z7459,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1218 8),Z5557,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2129 44),Z6948,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),Z7700,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z708,Z5089,Z708,Z708⟩,⟨(R u91 Z1425 91),Z5737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,Z7077,Z2356,Z2356⟩,Z3178⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5179,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),Z6042,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2471,Z7242,Z2471,Z2471⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z920,Z5219,Z920,Z920⟩,⟨Z1626,Z6122,Z1626,Z1626⟩,⟨(R u98 Z2586 98),(R Z7299 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u8 Z361 8),Z3727,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 Z1129 85),Z5439,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1908 37),(R (R Z6696 u52 52) u116 116),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2821,Z7509,Z2821,Z2821⟩⟩,⟨⟨Z642,Z4959,Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5637,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),(R (R Z7005 u52 52) u116 116),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),(R Z7774 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,Z5113,Z752,Z752⟩,⟨Z1501,Z5793,Z1501,Z1501⟩,⟨Z2389,(R (R Z7124 u52 52) u116 116),Z2389,Z2389⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z5305,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6276,Z1653,Z1653⟩,⟨(R u37 Z2708 37),(R Z7362 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,⟨(R u85 Z1175 85),Z5474,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1969 37),Z6905,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2859,(R (R Z7561 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z675,Z5029,Z675,Z675⟩,⟨Z1354,Z5684,Z1354,Z1354⟩,⟨(R u44 Z2242 44),Z7028,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z776,Z5136,Z776,Z776⟩,⟨Z1518,Z5818,Z1518,Z1518⟩,⟨Z2429,(R (R Z7159 u52 52) u116 116),Z2429,Z2429⟩,Z3259⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3545,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1029 68),Z5354,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1782,Z6452,Z1782,Z1782⟩,⟨Z2766,(R (R Z7430 u52 52) u116 116),Z2766,Z2766⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨Z1199,Z5503,Z1199,Z1199⟩,⟨(R u8 Z2029 8),Z6929,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2894,Z7673,Z2894,Z2894⟩⟩,⟨⟨Z691,Z5072,Z691,Z691⟩,⟨(R u91 Z1389 91),Z5721,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z7056,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R (R Z7843 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z815,Z5163,Z815,Z815⟩,⟨Z1540,Z5850,Z1540,Z1540⟩,⟨Z2445,Z7193,Z2445,Z2445⟩,Z3276⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3642,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1107,Z5399,Z1107,Z1107⟩,⟨(R u37 Z1875 37),(R Z6572 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2796,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5579,Z1228,Z1228⟩,⟨(R u98 Z2152 98),Z6971,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2937 121),(R Z7707 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z712,Z5093,Z712,Z712⟩,⟨(R u91 Z1429 91),Z5749,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z7084,Z2362,Z2362⟩,Z3186⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5184,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1572 27),Z6056,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7246,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z930 u66 66),Z5247,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1640,(R Z6140 u104 104),Z1640,Z1640⟩,⟨Z2613,(R Z7312 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u8 Z368 8),Z3745,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1133,Z5445,Z1133,Z1133⟩,⟨(R u37 Z1915 37),Z6887,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2836,Z7519,Z2836,Z2836⟩⟩,⟨⟨Z650,Z5003,Z650,Z650⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5656,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2229 44),(R Z7010 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),Z7784,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z5117,Z757,Z757⟩,⟨Z1505,Z5799,Z1505,Z1505⟩,⟨Z2404,Z7140,Z2404,Z2404⟩,Z3210⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3449,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z982 91),Z5311,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,Z6304,Z1657,Z1657⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z478,Z3814,Z478,Z478⟩,⟨Z1180,Z5479,Z1180,Z1180⟩,⟨(R u37 Z1973 37),Z6911,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2867,(R (R Z7639 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨Z679,Z5039,Z679,Z679⟩,⟨Z1358,Z5690,Z1358,Z1358⟩,⟨Z2276,(R (R Z7033 u52 52) u116 116),Z2276,Z2276⟩,⟨(R Z3074 u52 52),(R Z7811 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u8 Z785 8),Z5140,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1525,Z5822,Z1525,Z1525⟩,⟨Z2433,Z7166,Z2433,Z2433⟩,Z3264⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3572,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1070 85),Z5366,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,Z6472,Z1791,Z1791⟩,⟨Z2775,Z7439,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u66 66),Z3862,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u8 Z1207 8),Z5507,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2086,Z6935,Z2086,Z2086⟩,⟨(R Z2909 u104 104),Z7677,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z700,Z5079,Z700,Z700⟩,⟨(R u91 Z1393 91),Z5727,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z7062,Z2342,Z2342⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z824 u72 72),Z5169,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1544,Z5866,Z1544,Z1544⟩,⟨Z2449,(R Z7207 u104 104),Z2449,Z2449⟩,Z3280⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3649,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1111,Z5410,Z1111,Z1111⟩,⟨(R u37 Z1881 37),Z6590,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2802,(R (R Z7475 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u44 Z578 44),Z3888,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1236,Z5591,Z1236,Z1236⟩,⟨(R u98 Z2163 98),Z6977,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2942 121),(R Z7711 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z716,Z5098,Z716,Z716⟩,⟨(R Z1469 u21 21),Z5757,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2369,Z7092,Z2369,Z2369⟩,Z3193⟩,⟨⟨Z896,Z5189,Z896,Z896⟩,⟨(R u91 Z1586 91),(R Z6070 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),Z7262,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z935 u66 66),Z5278,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1644,(R (R Z6155 u52 52) u116 116),Z1644,Z1644⟩,⟨Z2639,Z7337,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3750,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1137,Z5457,Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R Z6893 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2847,(R Z7541 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z666 u69 69),Z5010,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1330,Z5670,Z1330,Z1330⟩,⟨(R u44 Z2233 44),(R Z7014 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),Z7788,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z5125,Z761,Z761⟩,⟨Z1509,Z5808,Z1509,Z1509⟩,⟨Z2412,Z7144,Z2412,Z2412⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u52 52),Z5323,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u98 Z1750 98),Z6328,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7384 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,⟨Z1184,Z5485,Z1184,Z1184⟩,⟨(R u101 Z1997 101),Z6917,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2874,Z7655,Z2874,Z2874⟩⟩,⟨⟨Z683,Z5059,Z683,Z683⟩,⟨(R u91 Z1380 91),Z5702,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,Z7041,Z2299,Z2299⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7815 u104 104),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u8 Z797 8),Z5146,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1530,Z5833,Z1530,Z1530⟩,⟨Z2437,Z7171,Z2437,Z2437⟩,Z3268⟩⟩,⟨⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u85 Z1081 85),Z5385,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1813 u97 97),Z6482,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2779,Z7455,Z2779,Z2779⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1213 8),Z5530,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2106 121),(R (R Z6942 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z704,Z5085,Z704,Z704⟩,⟨(R u91 Z1421 91),Z5731,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2351,Z7070,Z2351,Z2351⟩,Z3172⟩,⟨⟨(R Z828 u72 72),Z5174,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1550,Z5872,Z1550,Z1550⟩,⟨Z2455,Z7232,Z2455,Z2455⟩,Z3284⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3666,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1115,Z5424,Z1115,Z1115⟩,⟨(R u101 Z1891 101),(R Z6612 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,(R (R Z7484 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z602 68),Z4633,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1248 u72 72),Z5601,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2207,Z6983,Z2207,Z2207⟩,⟨Z2946,Z7724,Z2946,Z2946⟩⟩,⟨⟨Z722,Z5103,Z722,Z722⟩,⟨Z1476,Z5765,Z1476,Z1476⟩,⟨Z2377,Z7112,Z2377,Z2377⟩,Z3198⟩,⟨⟨Z906,Z5194,Z906,Z906⟩,⟨(R u91 Z1596 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,(R Z7269 u104 104),Z2541,Z2541⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,Z5214,Z914,Z914⟩,⟨Z1620,Z6096,Z1620,Z1620⟩,⟨(R u98 Z2577 98),(R (R Z7283 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u8 Z355 8),Z3694,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1126 85),Z5435,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6660 u52 52) u116 116),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2815,Z7506,Z2815,Z2815⟩⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨(R Z1253 u72 72),Z5628,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2220 u108 108),(R Z7001 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7771 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z737,Z5110,Z737,Z737⟩,⟨(R u85 Z1493 85),Z5785,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,(R Z7120 u104 104),Z2382,Z2382⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z5292,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R Z6202 u104 104),Z1650,Z1650⟩,⟨Z2700,Z7348,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3757,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1147,Z5466,Z1147,Z1147⟩,⟨(R u37 Z1960 37),Z6899,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2856,(R (R Z7553 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z672,Z5021,Z672,Z672⟩,⟨Z1351,Z5678,Z1351,Z1351⟩,⟨(R u44 Z2239 44),Z7025,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z5132,Z771,Z771⟩,⟨Z1514,Z5814,Z1514,Z1514⟩,⟨Z2418,(R Z7150 u104 104),Z2418,Z2418⟩,Z3251⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3508,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u68 Z1021 68),Z5337,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6354,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2757,(R Z7426 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z492,Z3837,Z492,Z492⟩,⟨(R u85 Z1190 85),Z5493,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u8 Z2020 8),Z6926,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2885 u52 52),(R Z7662 u104 104),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z688,Z5069,Z688,Z688⟩,⟨(R u91 Z1385 91),Z5713,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R (R Z7049 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R (R Z7837 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z809,Z5159,Z809,Z809⟩,⟨Z1537,Z5847,Z1537,Z1537⟩,⟨(R u44 Z2442 44),Z7182,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3273⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3603,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5390,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z1823 44),(R (R Z6520 u52 52) u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2792,Z7460,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1220 8),Z5559,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2130 44),(R Z6951 u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2934 121),Z7702,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z709,Z5090,Z709,Z709⟩,⟨(R u91 Z1426 91),Z5745,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,(R (R Z7078 u52 52) u116 116),Z2358,Z2358⟩,Z3179⟩,⟨⟨(R u65 Z866 65),Z5180,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z6044,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z7243,Z2477,Z2477⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z5221,Z922,Z922⟩,⟨Z1634,Z6124,Z1634,Z1634⟩,⟨(R u98 Z2587 98),Z7301,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u8 Z362 8),Z3739,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1130 85),Z5440,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1909 37),Z6884,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2824,Z7510,Z2824,Z2824⟩⟩,⟨⟨Z643,Z4962,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5648,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z7006,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R Z7775 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z753,Z5114,Z753,Z753⟩,⟨Z1502,Z5795,Z1502,Z1502⟩,⟨Z2392,Z7125,Z2392,Z2392⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z977 91),Z5307,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,(R (R Z6280 u52 52) u116 116),Z1654,Z1654⟩,⟨(R u101 Z2729 101),Z7365,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,⟨(R u85 Z1176 85),Z5476,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1970 37),Z6906,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2861,(R (R Z7562 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z676,Z5032,Z676,Z676⟩,⟨Z1355,Z5687,Z1355,Z1355⟩,⟨(R u44 Z2243 44),Z7029,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z5137,Z777,Z777⟩,⟨Z1519,Z5819,Z1519,Z1519⟩,⟨Z2430,Z7160,Z2430,Z2430⟩,Z3260⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3546,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z5356,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1786,Z6460,Z1786,Z1786⟩,⟨Z2768,Z7431,Z2768,Z2768⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨Z1201,Z5504,Z1201,Z1201⟩,⟨(R u8 Z2030 8),Z6930,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2900,(R (R Z7674 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z695,Z5073,Z695,Z695⟩,⟨(R u91 Z1390 91),Z5722,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z7057,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R (R Z7845 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z816,Z5164,Z816,Z816⟩,⟨Z1541,Z5851,Z1541,Z1541⟩,⟨(R u44 Z2446 44),(R Z7194 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3277⟩⟩,⟨⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨(R u37 Z1876 37),Z6578,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2797,(R Z7465 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z558 91),Z3884,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5582,Z1229,Z1229⟩,⟨(R u98 Z2160 98),Z6973,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2939 121),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,Z5095,Z713,Z713⟩,⟨(R u91 Z1430 91),Z5750,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R Z7087 u104 104),Z2365,Z2365⟩,Z3187⟩,⟨⟨Z883,Z5185,Z883,Z883⟩,⟨(R u91 Z1580 91),Z6060,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7257 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z932 u66 66),Z5249,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1641,Z6148,Z1641,Z1641⟩,⟨(R Z2616 u52 52),(R (R Z7316 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u8 Z369 8),Z3746,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1134,Z5447,Z1134,Z1134⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6889,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2837,(R Z7531 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z656,Z5004,Z656,Z656⟩,⟨Z1307,Z5659,Z1307,Z1307⟩,⟨(R u44 Z2230 44),(R Z7011 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),Z7785,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z5119,Z758,Z758⟩,⟨Z1506,Z5800,Z1506,Z1506⟩,⟨Z2406,(R (R Z7141 u52 52) u116 116),Z2406,Z2406⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3456,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z985,Z5312,Z985,Z985⟩,⟨Z1658,Z6308,Z1658,Z1658⟩,⟨(R u101 Z2738 101),(R Z7374 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,⟨Z1181,Z5480,Z1181,Z1181⟩,⟨(R u37 Z1974 37),Z6912,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2868,Z7640,Z2868,Z2868⟩⟩,⟨⟨Z680,Z5051,Z680,Z680⟩,⟨(R u27 Z1363 27),Z5691,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),Z7035,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R (R Z7812 u52 52) u104 104) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u8 Z786 8),Z5143,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1526,Z5824,Z1526,Z1526⟩,⟨Z2434,(R (R Z7167 u52 52) u116 116),Z2434,Z2434⟩,Z3265⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3579,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1072 85),Z5369,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1799,Z6476,Z1799,Z1799⟩,⟨Z2776,(R (R Z7440 u52 52) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R Z510 u66 66),Z3866,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1208,Z5508,Z1208,Z1208⟩,⟨(R u121 Z2093 121),Z6937,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7678 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z701,Z5081,Z701,Z701⟩,⟨(R u27 Z1398 27),Z5728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,(R (R Z7064 u52 52) u116 116),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z825 u72 72),Z5170,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1545,Z5869,Z1545,Z1545⟩,⟨Z2450,(R (R Z7211 u52 52) u116 116),Z2450,Z2450⟩,Z3281⟩⟩,⟨⟨⟨Z326,Z3651,Z326,Z326⟩,⟨Z1112,Z5412,Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z6592,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,(R (R Z7479 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R Z586 u4 4),Z3890,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1238,Z5594,Z1238,Z1238⟩,⟨(R Z2166 u108 108),(R (R Z6978 u52 52) u116 116),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2943 121),Z7718,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z717,Z5099,Z717,Z717⟩,⟨Z1470,Z5760,Z1470,Z1470⟩,⟨Z2371,Z7107,Z2371,Z2371⟩,Z3194⟩,⟨⟨Z898,Z5190,Z898,Z898⟩,⟨(R u91 Z1590 91),(R Z6072 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R Z7266 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5281,Z936,Z936⟩,⟨Z1646,(R (R Z6156 u52 52) u116 116),Z1646,Z1646⟩,⟨(R Z2641 u116 116),Z7338,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3752,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1138,Z5460,Z1138,Z1138⟩,⟨(R u101 Z1940 101),Z6895,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z668 u69 69),Z5013,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5672,Z1344,Z1344⟩,⟨(R u44 Z2234 44),(R Z7015 u104 104),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2982 121),Z7789,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,Z5127,Z764,Z764⟩,⟨Z1510,Z5809,Z1510,Z1510⟩,⟨Z2414,(R Z7146 u104 104),Z2414,Z2414⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5328,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u98 Z1752 98),Z6332,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7388 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z485,Z3828,Z485,Z485⟩,⟨(R u85 Z1186 85),Z5487,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1998 101),Z6920,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2875,(R (R Z7656 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z684,Z5064,Z684,Z684⟩,⟨(R u91 Z1381 91),Z5703,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z7042,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7817 u104 104),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z800,Z5151,Z800,Z800⟩,⟨Z1531,Z5834,Z1531,Z1531⟩,⟨Z2438,Z7176,Z2438,Z2438⟩,Z3269⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3595,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5386,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1814 u97 97),Z6484,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2781,Z7456,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1214,Z5540,Z1214,Z1214⟩,⟨(R Z2112 u97 97),Z6943,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2930 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z5086,Z705,Z705⟩,⟨(R u91 Z1422 91),Z5734,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2353,Z7073,Z2353,Z2353⟩,Z3173⟩,⟨⟨(R Z829 u72 72),Z5175,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1552,Z6029,Z1552,Z1552⟩,⟨Z2459,(R (R Z7234 u52 52) u116 116),Z2459,Z2459⟩,Z3288⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3689,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z5427,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1892 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2807,(R (R Z7485 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u68 Z605 68),Z4657,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1249,Z5606,Z1249,Z1249⟩,⟨Z2209,Z6986,Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z723,Z5106,Z723,Z723⟩,⟨(R u85 Z1481 85),Z5770,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,(R (R Z7114 u52 52) u116 116),Z2378,Z2378⟩,Z3199⟩,⟨⟨Z908,Z5199,Z908,Z908⟩,⟨(R u91 Z1597 91),(R (R Z6087 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,(R Z7270 u104 104),Z2548,Z2548⟩,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3316,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z5215,Z916,Z916⟩,⟨Z1621,Z6110,Z1621,Z1621⟩,⟨(R u98 Z2584 98),Z7296,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u8 Z356 8),Z3696,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1127 85),Z5436,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1905,(R (R Z6676 u52 52) u116 116),Z1905,Z1905⟩,⟨Z2817,Z7507,Z2817,Z2817⟩⟩,⟨⟨Z639,Z4957,Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5634,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z7003,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z5111,Z739,Z739⟩,⟨Z1496,Z5789,Z1496,Z1496⟩,⟨Z2383,Z7122,Z2383,Z2383⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z5294,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,(R Z6204 u104 104),Z1651,Z1651⟩,⟨(R u37 Z2703 37),(R (R Z7349 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1148,Z5469,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z6900,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2857,Z7554,Z2857,Z2857⟩⟩,⟨⟨Z673,Z5022,Z673,Z673⟩,⟨Z1352,Z5679,Z1352,Z1352⟩,⟨(R u44 Z2240 44),Z7026,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7805 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z5134,Z773,Z773⟩,⟨Z1515,Z5815,Z1515,Z1515⟩,⟨Z2420,(R Z7151 u104 104),Z2420,Z2420⟩,Z3257⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3512,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1026,Z5338,Z1026,Z1026⟩,⟨Z1765,(R (R Z6386 u52 52) u116 116),Z1765,Z1765⟩,⟨Z2758,Z7428,Z2758,Z2758⟩⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,⟨Z1193,Z5499,Z1193,Z1193⟩,⟨(R u8 Z2021 8),Z6927,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2887,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z689,Z5070,Z689,Z689⟩,⟨(R u91 Z1387 91),Z5717,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z7050,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R (R Z7838 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z810,Z5161,Z810,Z810⟩,⟨Z1538,Z5848,Z1538,Z1538⟩,⟨Z2443,Z7186,Z2443,Z2443⟩,Z3274⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3613,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1095,Z5393,Z1095,Z1095⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6522,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨Z2794,(R Z7462 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1221 8),Z5562,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u98 Z2148 98),Z6953,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2935 121),Z7703,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z710,Z5091,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5747,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,Z7080,Z2359,Z2359⟩,Z3180⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5181,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z6048,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7244 u52 52) u116 116),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z5233,Z924,Z924⟩,⟨Z1635,Z6128,Z1635,Z1635⟩,⟨(R Z2589 u116 116),(R (R Z7303 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u8 Z363 8),Z3742,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u85 Z1131 85),Z5441,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1913 37),Z6885,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2830,Z7513,Z2830,Z2830⟩⟩,⟨⟨Z645,Z4963,Z645,Z645⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5649,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),Z7007,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z7782,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z754,Z5115,Z754,Z754⟩,⟨Z1503,Z5796,Z1503,Z1503⟩,⟨Z2401,(R Z7137 u104 104),Z2401,Z2401⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3443,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z979 91),Z5308,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1655,Z6296,Z1655,Z1655⟩,⟨(R u101 Z2732 101),(R Z7371 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨(R u85 Z1177 85),Z5477,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1971 37),Z6908,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2862,(R (R Z7563 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z677,Z5033,Z677,Z677⟩,⟨Z1356,Z5688,Z1356,Z1356⟩,⟨(R u44 Z2244 44),(R (R Z7031 u52 52) u116 116),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7809 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z782 8),Z5138,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1521,Z5820,Z1521,Z1521⟩,⟨Z2431,Z7162,Z2431,Z2431⟩,Z3262⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3550,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1037 u116 116),Z5360,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1787,(R Z6462 u104 104),Z1787,Z1787⟩,⟨Z2771,Z7435,Z2771,Z2771⟩⟩,⟨⟨(R Z506 u66 66),Z3860,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1204 8),Z5505,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2031 8),Z6931,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7675,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z698,Z5074,Z698,Z698⟩,⟨(R u91 Z1391 91),Z5723,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z7059,Z2329,Z2329⟩,⟨(R u121 Z3142 121),(R (R Z7849 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z819,Z5165,Z819,Z819⟩,⟨Z1542,Z5852,Z1542,Z1542⟩,⟨(R u44 Z2447 44),(R (R Z7198 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3278⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3645,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1109,Z5401,Z1109,Z1109⟩,⟨(R u37 Z1879 37),Z6580,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2800,(R Z7466 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z560,Z3885,Z560,Z560⟩,⟨Z1232,Z5584,Z1232,Z1232⟩,⟨(R u98 Z2161 98),(R Z6974 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2940 121),(R Z7709 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z714,Z5096,Z714,Z714⟩,⟨Z1446,Z5751,Z1446,Z1446⟩,⟨Z2367,Z7090,Z2367,Z2367⟩,Z3188⟩,⟨⟨Z888,Z5187,Z888,Z888⟩,⟨(R u91 Z1584 91),Z6066,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7259,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z933 u66 66),Z5251,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1642,Z6152,Z1642,Z1642⟩,⟨(R Z2618 u52 52),Z7334,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u8 Z373 8),Z3747,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1135,Z5452,Z1135,Z1135⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6890,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2839,(R (R Z7535 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z660,Z5005,Z660,Z660⟩,⟨Z1322,Z5661,Z1322,Z1322⟩,⟨(R u44 Z2231 44),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2979 121),Z7786,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z5120,Z759,Z759⟩,⟨Z1507,Z5805,Z1507,Z1507⟩,⟨Z2407,Z7142,Z2407,Z2407⟩,Z3219⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z989,Z5318,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6318 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7375 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨(R u101 Z1995 101),(R (R Z6913 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2869,(R Z7652 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z681,Z5052,Z681,Z681⟩,⟨(R u27 Z1377 27),Z5692,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z7037,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u8 Z794 8),Z5144,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1527,Z5828,Z1527,Z1527⟩,⟨Z2435,(R (R Z7168 u52 52) u116 116),Z2435,Z2435⟩,Z3266⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1073 85),Z5382,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1811,(R (R Z6478 u52 52) u116 116),Z1811,Z1811⟩,⟨Z2777,Z7441,Z2777,Z2777⟩⟩,⟨⟨(R Z511 u66 66),Z3868,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u8 Z1209 8),Z5525,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2096 121),(R Z6938 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7679,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z702,Z5082,Z702,Z702⟩,⟨(R u27 Z1400 27),Z5729,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z7065,Z2348,Z2348⟩,Z3155⟩,⟨⟨Z826,Z5171,Z826,Z826⟩,⟨Z1548,Z5870,Z1548,Z1548⟩,⟨(R u44 Z2452 44),Z7229,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3282⟩⟩,⟨⟨⟨Z343,Z3661,Z343,Z343⟩,⟨Z1113,Z5413,Z1113,Z1113⟩,⟨(R u37 Z1888 37),(R Z6608 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2804,Z7481,Z2804,Z2804⟩⟩,⟨⟨(R u68 Z593 68),Z3891,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1242,Z5596,Z1242,Z1242⟩,⟨Z2170,Z6979,Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z718,Z5100,Z718,Z718⟩,⟨(R Z1473 u21 21),Z5761,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2374,Z7109,Z2374,Z2374⟩,Z3196⟩,⟨⟨Z904,Z5191,Z904,Z904⟩,⟨(R u91 Z1591 91),Z6080,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),(R Z7267 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z5282,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6158,Z1647,Z1647⟩,⟨(R Z2642 u116 116),(R (R Z7339 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3753,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1139,Z5461,Z1139,Z1139⟩,⟨(R u101 Z1941 101),Z6896,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,(R Z7543 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z669 u69 69),Z5014,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1345,Z5673,Z1345,Z1345⟩,⟨(R u44 Z2235 44),Z7022,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2998,Z7794,Z2998,Z2998⟩⟩,⟨⟨Z765,Z5128,Z765,Z765⟩,⟨Z1511,Z5811,Z1511,Z1511⟩,⟨Z2415,(R Z7147 u104 104),Z2415,Z2415⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3475,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5331,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6334 u52 52) u116 116),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2753,(R Z7403 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3829,Z486,Z486⟩,⟨(R u85 Z1187 85),Z5490,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1999 101),Z6921,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2879,Z7657,Z2879,Z2879⟩⟩,⟨⟨Z685,Z5065,Z685,Z685⟩,⟨(R u91 Z1382 91),Z5704,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z7044,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),(R (R Z7833 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z804,Z5153,Z804,Z804⟩,⟨Z1533,Z5837,Z1533,Z1533⟩,⟨Z2439,Z7177,Z2439,Z2439⟩,Z3270⟩⟩,⟨⟨⟨Z272,Z3596,Z272,Z272⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5387,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1815 u97 97),Z6500,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2784,(R (R Z7457 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1215 8),Z5555,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,Z6944,Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R Z7697 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z5087,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5735,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2354,(R Z7074 u104 104),Z2354,Z2354⟩,Z3174⟩,⟨⟨Z830,Z5176,Z830,Z830⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨Z2464,Z7235,Z2464,Z2464⟩,Z3290⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3690,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1123 85),Z5431,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,Z7501,Z2808,Z2808⟩⟩,⟨⟨(R u68 Z608 68),Z4659,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1250 u72 72),Z5610,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2214,Z6987,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,Z5107,Z724,Z724⟩,⟨(R u85 Z1482 85),Z5771,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2379,Z7115,Z2379,Z2379⟩,Z3200⟩,⟨⟨Z909,Z5201,Z909,Z909⟩,⟨(R u91 Z1598 91),(R (R Z6088 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,(R Z7271 u104 104),Z2559,Z2559⟩,Z3312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27841 ok27841)
