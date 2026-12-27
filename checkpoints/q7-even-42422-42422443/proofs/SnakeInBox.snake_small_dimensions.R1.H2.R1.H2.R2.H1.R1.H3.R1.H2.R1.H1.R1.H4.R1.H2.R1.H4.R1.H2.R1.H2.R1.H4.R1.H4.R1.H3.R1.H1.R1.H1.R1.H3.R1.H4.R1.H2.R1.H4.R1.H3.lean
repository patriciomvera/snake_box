import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s14583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17181335680) (lf 57349) (lf 57349)) (lf 12953526453) (lf 9076870067985174806694) (lf 3506485)) (node (node (lf 14429642899) (lf 130852890460196) (lf 14429642899) (lf 14429642899)) (lf 1581121) (lf 16175194349) (lf 3383707)) (node (node (lf 53328528793625) (lf 8117414153830718210074) (lf 53328528793625) (lf 53328528793625)) (lf 134155184283796) (lf 8523849851) (lf 1026927929504596020)) (node (lf 15906218149) (lf 8265136760400524181660) (lf 70927023808577) (lf 8265096191712208519192))) (node (node (node (lf 2483134469) (lf 9932275726) (lf 2483134469) (lf 2483134469)) (lf 12819325083) (lf 16040960235) (lf 3260741)) (node (node (lf 981886983818403986) (lf 129757136912476) (lf 981886983818403986) (lf 981886983818403986)) (lf 963883583311200390) (lf 111830139851395718072385586) (lf 1008913529384468508)) (node (lf 88255274414894044026257412) (lf 6510272537) (lf 70926889492541) (lf 1026927930309902400)) (node (lf 1417385) (lf 140202833862863) (lf 141304359002337) (lf 8265006121918684200988))) (node (node (node (lf 9961593097067773902854) (lf 13288767508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 106115557187765) (lf 13429788193594314407980) (lf 3211615)) (node (node (lf 33537319477261) (lf 127553281097740) (lf 33537319477261) (lf 33537319477261)) (lf 1810637) (lf 8121131061) (lf 878304193193394216)) (node (lf 11745419427) (lf 8255152219) (lf 141304224653533) (lf 1035945575126450262)) (node (lf 103916265447589) (lf 70925010313249) (lf 3178765) (lf 8855446078252865290324))) (node (node (node (lf 117108525703317) (lf 140747824168986) (lf 117108525703317) (lf 117108525703317)) (lf 4362592303) (lf 132507192058031) (lf 3359091)) (node (node (lf 18144022454287) (lf 1071977664975962124) (lf 18144022454287) (lf 18144022454287)) (lf 14698586323) (lf 991351) (lf 1080971124496269356)) (node (lf 15637881001) (lf 1810525) (lf 141304358985951) (lf 1080990367493259366)) (node (lf 1564851) (lf 134706081112293) (lf 3277083) (lf 10335739930)))) (node (node (node (node (lf 1106053) (lf 9932275724) (lf 1106053) (lf 1106053)) (lf 12953526425) (lf 132506789404841) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 122058407919676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11806492703664705568800) (lf 1974511) (lf 878307490654584856)) (node (node (lf 10625756967207516225564) (lf 1044957169676173338) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 122609976533143) (lf 17114833147) (lf 1135014320561684532)) (node (lf 15906349229) (lf 9298167940976408625308) (lf 70926889590897) (lf 6346391615862070296604))) (node (node (node (lf 11074183301) (lf 12616957966) (lf 11074183301) (lf 11074183301)) (lf 35738222026797) (lf 16040943843) (lf 3195211)) (node (node (lf 18143888236557) (lf 130856782774366) (lf 18143888236557) (lf 18143888236557)) (lf 876635) (lf 2007219) (lf 1135014318951071772)) (node (lf 125906229502117) (lf 8120967253) (lf 114852675792889672658288700) (lf 1135014321366990912)) (node (lf 1974465) (lf 9371954918371161194654) (lf 141304224751857) (lf 9371954881531346681884))) (node (node (node (lf 10403094675) (lf 129752305074196) (lf 10403094675) (lf 10403094675)) (lf 106115557138589) (lf 139104396091565) (lf 3457381)) (node (node (lf 51129237020685) (lf 108861986127884) (lf 51129237020685) (lf 51129237020685)) (lf 6375989263) (lf 7852564533) (lf 1008913530189774888)) (node (lf 8486285992611741450374) (lf 6376087579) (lf 139104664527037) (lf 1144031966183538774)) (node (lf 134702859460757) (lf 140752589668572) (lf 3293453) (lf 8855446079352376918102))) (node (node (node (lf 7822122132367603810436) (lf 14764703776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228341791) (lf 9372026984762366017710) (lf 3375481)) (node (node (lf 52229017165839) (lf 891797398547021844) (lf 52229017165839) (lf 52229017165839)) (lf 696403) (lf 2040055) (lf 878304193596047406)) (node (lf 128655344124076) (lf 12839492374438441861204) (lf 9445881521099734106334) (lf 1135039060579942512)) (node (lf 1564823) (lf 1062977070778040484) (lf 3277089) (lf 16577232932)))) (node (node (node (node (lf 1204359) (lf 12616957964) (lf 1204359) (lf 1204359)) (lf 16711622809) (lf 136905372803241) (lf 3350935)) (node (node (lf 12349284500) (lf 14765572188) (lf 12349284500) (lf 12349284500)) (lf 1153027620231151800) (lf 17248952557) (lf 1026927927625547800)) (node (node (lf 1368227) (lf 129757942956140) (lf 1368227) (lf 1368227)) (lf 1108007568553853078) (lf 17114816747) (lf 1026927929907249210)) (node (lf 1564847) (lf 69825364418591) (lf 70926889525313) (lf 7895918118056491204636))) (node (node (node (lf 13356032135) (lf 1900558) (lf 13356032135) (lf 13356032135)) (lf 33539064438813) (lf 2056427) (lf 3408215)) (node (node (lf 33537051025429) (lf 17181769856) (lf 33537051025429) (lf 33537051025429)) (lf 1925325) (lf 1859795) (lf 1008913529518686238)) (node (lf 8412490009117514285188) (lf 8120868889) (lf 141304224768237) (lf 1026937276360065108)) (node (lf 1482931) (lf 1843297) (lf 141303956119745) (lf 8855392024062220468288))) (node (node (node (lf 1220629) (lf 90170288537626) (lf 1220629) (lf 1220629)) (lf 103915996946589) (lf 8855504637150434525356) (lf 3309933)) (node (node (lf 103914386186389) (lf 1071941381091704844) (lf 103914386186389) (lf 103914386186389)) (lf 1958095) (lf 16712114389) (lf 1135014319756378152)) (node (lf 1333096278779019300) (lf 16846135515) (lf 9445872513900345131196) (lf 1117015865977405536)) (node (lf 9002839869819446395028) (lf 15504007331) (lf 3260687) (lf 9372063014101892137072))) (node (node (node (lf 7822230220957885309060) (lf 15972810784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953575583) (lf 9372022478413690945710) (lf 3473785)) (node (node (lf 122056462254230) (lf 846758097832902676) (lf 122056462254230) (lf 122056462254230)) (lf 696341) (lf 13872528070710259515448) (lf 1026927929101942830)) (node (lf 33538124849165) (lf 139103322218715) (lf 9408965512754617893054) (lf 1144052856904466556)) (node (lf 4362543157) (lf 1892455) (lf 3424553) (lf 14764925020)))) (node (node (node (node (lf 1597587) (lf 1900556) (lf 1597587) (lf 1597587)) (lf 12819341499) (lf 1117024664621449384) (lf 3522881)) (node (node (lf 102815008792731) (lf 15973531758) (lf 102815008792731) (lf 102815008792731)) (lf 827477) (lf 17248952553) (lf 1144021517937393688)) (node (lf 55528357437477) (lf 8120885333) (lf 9372081034554964132026) (lf 1144021520219095098)) (node (lf 1433773) (lf 123710025195735) (lf 70926620958785) (lf 9150296715071022415900))) (node (node (node (lf 1206980094170578948) (lf 84672327663636) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 68723839311917) (lf 68727060930605) (lf 3277149)) (node (node (lf 51131384569883) (lf 693635708220506124) (lf 51131384569883) (lf 51131384569883)) (lf 1794243) (lf 2007157) (lf 1144021518340046878)) (node (lf 3154452519) (lf 991257) (lf 139105067049149) (lf 1135023667417153620)) (node (lf 1482805) (lf 8657838175) (lf 9482770504547611443392) (lf 9150666030031676768320))) (node (node (node (lf 46732801187861) (lf 122056126218266) (lf 46732801187861) (lf 46732801187861)) (lf 9298023808194401697948) (lf 69826572574823) (lf 3441009)) (node (node (lf 120956816408724) (lf 990895278289027084) (lf 120956816408724) (lf 120956816408724)) (lf 1843407) (lf 16980549813) (lf 878307491996762156)) (node (lf 15637749927) (lf 14967070875) (lf 2089087) (lf 1080989267981631588)) (node (lf 1515699) (lf 7852564517) (lf 3277077) (lf 2023436))) (node (node (node (lf 5838725143) (lf 120957285662756) (lf 5838725143) (lf 5838725143)) (lf 17114325179) (lf 202318730371180) (lf 3375485)) (node (node (lf 18144022470681) (lf 990900779605524500) (lf 18144022470681) (lf 18144022470681)) (lf 134155184283858) (lf 9445854497302812360888) (lf 878304193998700596)) (node (lf 1417381) (lf 139103322218653) (lf 70927023841377) (lf 7822122132363240767512)) (node (lf 4362543145) (lf 128108608413863) (lf 3375413) (lf 15838576691))))) (node (node (node (node (node (lf 155653) (lf 990890334245060628) (lf 155653) (lf 155653)) (lf 12416622761) (lf 132506789404901) (lf 3359031)) (node (node (lf 14429708439) (lf 140748495257636) (lf 14429708439) (lf 14429708439)) (lf 70922862567457) (lf 16175194345) (lf 3473791)) (node (node (lf 53330676293663) (lf 990900780008177690) (lf 53330676293663) (lf 53330676293663)) (lf 1761367) (lf 8389615707) (lf 1035935128759353396)) (node (lf 15906349229) (lf 9298167940976811344028) (lf 70927023743073) (lf 8855392002071987912728))) (node (node (node (lf 106501) (lf 10334978062) (lf 106501) (lf 106501)) (lf 9224227824150620029082) (lf 15906726115) (lf 3293509)) (node (node (lf 981886983952621714) (lf 130856648556636) (lf 981886983952621714) (lf 981886983952621714)) (lf 1035941177349128326) (lf 2056437) (lf 1026927927893983260)) (node (lf 125906229436579) (lf 991319) (lf 70926889361469) (lf 1035935129564659776)) (node (lf 1581229) (lf 140202833862815) (lf 141304359002305) (lf 7896161312436369653788))) (node (node (node (lf 9961593105863866925062) (lf 120956211920916) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 139101174472891) (lf 13429788191944845590572) (lf 3318163)) (node (node (lf 51129505521677) (lf 1071938082556772364) (lf 51129505521677) (lf 51129505521677)) (lf 1941709) (lf 8389566565) (lf 878307491728326696)) (node (lf 15503515811) (lf 6241869851) (lf 141304224653501) (lf 1080981571400237142)) (node (lf 101716973625493) (lf 15101321437) (lf 3195149) (lf 9298239993616737894484))) (node (node (node (lf 117110136316053) (lf 11006148640) (lf 117110136316053) (lf 117110136316053)) (lf 4362592287) (lf 140203907735727) (lf 3391859)) (node (node (lf 52229017165851) (lf 127558247759884) (lf 52229017165851) (lf 52229017165851)) (lf 14430134419) (lf 1040503) (lf 1116999921515298860)) (node (lf 12550791341) (lf 68725718605853) (lf 141304358887647) (lf 1117019164512288870)) (node (lf 1466535) (lf 130307766132901) (lf 3326235) (lf 16577151002)))) (node (node (node (node (lf 1204357) (lf 10334978060) (lf 1204357) (lf 1204357)) (lf 16711688377) (lf 136904835915945) (lf 3440955)) (node (node (lf 10268885140) (lf 15570796604) (lf 10268885140) (lf 10268885140)) (lf 12953575613) (lf 141303419347177) (lf 954870333587488792)) (node (node (lf 10625756967207516209176) (lf 990895278289027104) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1108007568553951430) (lf 16980599019) (lf 878307492936286266)) (node (lf 1433647) (lf 69825498701911) (lf 70926889590881) (lf 6862900449926877265948))) (node (node (node (lf 1105927) (lf 1622030) (lf 1105927) (lf 1105927)) (lf 68723839311931) (lf 16846282987) (lf 3244363)) (node (node (lf 33537319477275) (lf 140752387571806) (lf 33537319477275) (lf 33537319477275)) (lf 1486246157188972554) (lf 2056419) (lf 1144021518205829148)) (node (lf 125906229436549) (lf 6510256153) (lf 114852675792889672121417788) (lf 1144021520621748288)) (node (lf 1080969475363537064) (lf 9371954918371161129118) (lf 141304224751841) (lf 9372026939125384740892))) (node (node (node (lf 14161191059) (lf 130851816718356) (lf 14161191059) (lf 14161191059)) (lf 139101174472885) (lf 139104127590573) (lf 3359079)) (node (node (lf 51131384569877) (lf 990876586591076364) (lf 51131384569877) (lf 51131384569877)) (lf 7449731087) (lf 7852433461) (lf 1026927928699289640)) (node (lf 1384489) (lf 104576584825608357357961242) (lf 139104664395965) (lf 1026943873429831776)) (node (lf 134702322458773) (lf 6913040483) (lf 3326221) (lf 8855464093750886432854))) (node (node (node (lf 7822230220957885309074) (lf 14898937888) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8523341883) (lf 8855513644349823500462) (lf 3408249)) (node (node (lf 52228882915343) (lf 8117261028144852451348) (lf 52228882915343) (lf 52228882915343)) (lf 761941) (lf 2089207) (lf 878307492130979886)) (node (lf 128655344107682) (lf 12839366271999406669852) (lf 9445881521099734106302) (lf 1144046259834699888)) (node (lf 1368215) (lf 1099005867797004452) (lf 3227941) (lf 1622195)))) (node (node (node (node (lf 1335431) (lf 1622028) (lf 1335431) (lf 1335431)) (lf 1531963) (lf 1117024664621465828) (lf 3375425)) (node (node (lf 32437673631771) (lf 14899789918) (lf 32437673631771) (lf 32437673631771)) (lf 1630403) (lf 17248952557) (lf 1080971123154092056)) (node (node (lf 1859747) (lf 130857454583918) (lf 1859747) (lf 1859747)) (lf 9076798001593970114710) (lf 17114816731) (lf 1080971125435793466)) (node (lf 1958063) (lf 105784551419033653416149022) (lf 70926889394241) (lf 8264852999531353325596))) (node (node (node (lf 106507) (lf 15838576654) (lf 106507) (lf 106507)) (lf 68723570860077) (lf 1941613) (lf 3490139)) (node (node (lf 51129237069845) (lf 130857722298476) (lf 51129237069845) (lf 51129237069845)) (lf 1695939) (lf 1859763) (lf 1026927928028200990)) (node (lf 8412526037914533249156) (lf 991329) (lf 141304224768221) (lf 1035944475614822484)) (node (lf 1532083) (lf 6510338141) (lf 9482770506747171700928) (lf 9298113881832055013440))) (node (node (node (lf 29139004497941) (lf 103364428267546) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971869) (lf 9298240007368015970476) (lf 3342701)) (node (node (lf 121506572230805) (lf 103358119804940) (lf 121506572230805) (lf 121506572230805)) (lf 14966972615) (lf 16712114357) (lf 1144021519011135528)) (node (lf 162731479343142) (lf 14832853147) (lf 9445872513900345000124) (lf 1135030264486920288)) (node (lf 466983) (lf 1876069) (lf 3326223) (lf 9372081028500401651824))) (node (node (node (lf 1237015) (lf 17180917792) (lf 1237015) (lf 1237015)) (lf 17114341567) (lf 70926084202605) (lf 3539321)) (node (node (lf 999903581552459926) (lf 990873288056242196) (lf 999903581552459926) (lf 999903581552459926)) (lf 6241820693) (lf 141303956283625) (lf 1080971124630487086)) (node (lf 59927477723173) (lf 139103322218709) (lf 2105473) (lf 5829873772398985314328)) (node (lf 3825639465) (lf 13208400242012121219110) (lf 3457321) (lf 16577691740)))) (node (node (node (node (lf 1597603) (lf 15838576652) (lf 1597603) (lf 1597603)) (lf 12685107355) (lf 1925227) (lf 3547567)) (node (node (lf 837756402579759250) (lf 17181491328) (lf 837756402579759250) (lf 837756402579759250)) (lf 178127595274244) (lf 1974505) (lf 878288799225069596)) (node (lf 55528894308389) (lf 5839167513) (lf 2072701) (lf 954870336271843392)) (node (lf 12953444521) (lf 140202833862875) (lf 70926084087873) (lf 9371657643955939688476))) (node (node (node (lf 1206988890263601156) (lf 9932374036) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 68723839311901) (lf 68726792429613) (lf 3293533)) (node (node (lf 18143888187405) (lf 81366008102924) (lf 18143888187405) (lf 18143888187405)) (lf 1925315) (lf 8389599349) (lf 878296496611885096)) (node (lf 6912548903) (lf 1794139) (lf 141304224719085) (lf 1144030866671910996)) (node (lf 33538661720085) (lf 6510338081) (lf 3514795) (lf 9298239982621621616704))) (node (node (node (lf 83418980732527781374738436) (lf 15570518042) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9298023808194401632412) (lf 62129856897071) (lf 3457393)) (node (node (lf 120958896808090) (lf 120959567364108) (lf 120958896808090) (lf 120958896808090)) (lf 1974497) (lf 16443547861) (lf 954870334929666092)) (node (lf 12416524453) (lf 14698569883) (lf 70927023726687) (lf 1117018065000661092)) (node (lf 1564857) (lf 13134604257418382426148) (lf 3326229) (lf 2023438))) (node (node (node (lf 10671562903) (lf 122056797306916) (lf 10671562903) (lf 10671562903)) (lf 12819226783) (lf 132507192107241) (lf 3391869)) (node (node (lf 35736342749213) (lf 8781641052375011262484) (lf 35736342749213) (lf 35736342749213)) (lf 120960574963860) (lf 1153058410315284664) (lf 878307492533633076)) (node (lf 1548461) (lf 121510330736797) (lf 70927023841345) (lf 8264843990133075312664)) (node (lf 4362543129) (lf 9076870068535266394310) (lf 3391797) (lf 15839158380))))) (node (node (node (node (node (lf 155655) (lf 16577790150) (lf 155655) (lf 155655)) (lf 12416622745) (lf 136904835916005) (lf 3424567)) (node (node (lf 14429642887) (lf 13289095228) (lf 14429642887) (lf 14429642887)) (lf 11806208975238779568160) (lf 16175194345) (lf 878287699444989976)) (node (node (lf 35736342732825) (lf 8191345245313766752282) (lf 35736342732825) (lf 35736342732825)) (lf 12618104422856248672278) (lf 8389615675) (lf 1080971125033140276)) (node (lf 12684992677) (lf 9298167940976811278492) (lf 70927023743041) (lf 8855464059666025971736))) (node (node (node (lf 172037) (lf 262158) (lf 172037) (lf 172037)) (lf 1548349) (lf 16846266603) (lf 3342661)) (node (node (lf 1286173) (lf 15571075166) (lf 1286173) (lf 1286173)) (lf 8486466157489704943750) (lf 2007267) (lf 1080971123422527516)) (node (lf 125905692598437) (lf 712729) (lf 68726792364093) (lf 1080971125838446656)) (node (lf 1974445) (lf 9371954918371161194702) (lf 141304358969569) (lf 8265105201110486532124))) (node (node (node (lf 9961593105864873598986) (lf 122055723565076) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 103916399599773) (lf 139104396091621) (lf 3514795)) (node (node (lf 51131384602653) (lf 84664543035404) (lf 51131384602653) (lf 51131384602653)) (lf 15906611405) (lf 8389566549) (lf 954870334661230632)) (node (lf 11745419399) (lf 6376087635) (lf 141304224522429) (lf 1117010368419266646)) (node (lf 103915996881045) (lf 17248821471) (lf 3244301) (lf 9372026969911710318676))) (node (node (node (lf 117110136348821) (lf 12616957984) (lf 117110136348821) (lf 117110136348821)) (lf 8523358271) (lf 140203773452463) (lf 3506547)) (node (node (lf 18144022421519) (lf 140753058660364) (lf 18144022421519) (lf 18144022421519)) (lf 8043744303020015894674) (lf 974951) (lf 1135014320024813612)) (node (lf 102266259734690) (lf 68725987057693) (lf 141304358887615) (lf 1135033563021803622)) (node (lf 1466519) (lf 134706081079461) (lf 3490077) (lf 2023456)))) (node (node (node (node (lf 1335429) (lf 262156) (lf 1335429) (lf 1335429)) (lf 12416524441) (lf 136905372803301) (lf 3506491)) (node (node (lf 101165338640532) (lf 129754989428796) (lf 101165338640532) (lf 101165338640532)) (lf 17248559295) (lf 16175177961) (lf 963877532842246168)) (node (node (lf 6644080675) (lf 891816091318714404) (lf 6644080675) (lf 6644080675)) (lf 1108007568553951382) (lf 16980599003) (lf 954870335869190202)) (node (lf 1360147564766552102) (lf 53332690001951) (lf 70926889590849) (lf 7084261378811794538524))) (node (node (node (lf 1543626759) (lf 14764703758) (lf 1543626759) (lf 1543626759)) (lf 33539064504365) (lf 1958123) (lf 3260747)) (node (node (lf 51129505521691) (lf 15839592556) (lf 51129505521691) (lf 51129505521691)) (lf 1679555) (lf 2056403) (lf 954870333990141982)) (node (lf 6641602578041397330052) (lf 991317) (lf 114852565098911132447113276) (lf 963886881576763476)) (node (lf 434227) (lf 9371954918370892693662) (lf 141304224751809) (lf 8855446056262632734764))) (node (node (node (lf 10403111059) (lf 140747421515796) (lf 10403111059) (lf 10403111059)) (lf 139101174472877) (lf 9298240007368016167116) (lf 3539303)) (node (node (lf 51131384569869) (lf 999883785980035084) (lf 51131384569869) (lf 51131384569869)) (lf 1695943) (lf 16980582645) (lf 1080971124227833896)) (node (lf 1333096278779019300) (lf 14967087323) (lf 139104127525053) (lf 1035951072684589152)) (node (lf 9002857885867424759972) (lf 13060772241828668530722) (lf 3162383) (lf 9150666049822886068324))) (node (node (node (lf 7822230218758660702340) (lf 1900576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8523341871) (lf 9372026984762365821102) (lf 3424633)) (node (node (lf 122608365592731) (lf 8191048004439824875540) (lf 122608365592731) (lf 122608365592731)) (lf 6241820693) (lf 2023655) (lf 954870335063883822)) (node (lf 128655344124066) (lf 12839492374438441861148) (lf 9445881521099733975230) (lf 1135043458626453624)) (node (lf 2023575) (lf 1099008066820260004) (lf 3309861) (lf 14764703795)))) (node (node (node (node (lf 1597575) (lf 14764703756) (lf 1597575) (lf 1597575)) (lf 11585104751533025091634) (lf 1080992019110461608) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 1900742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1728707) (lf 1974509) (lf 1116999920173121560)) (node (node (lf 1351717) (lf 1071986466974711916) (lf 1351717) (lf 1351717)) (lf 6510272597) (lf 17114816699) (lf 1116999922454822970)) (node (lf 16040452263) (lf 105785658228184424664121374) (lf 70926621089889) (lf 8412426952121298173980))) (node (node (node (lf 122891) (lf 15972810766) (lf 122891) (lf 122891)) (lf 35738221977645) (lf 68727060930661) (lf 3178845)) (node (node (lf 33537051025421) (lf 140753327095916) (lf 33537051025421) (lf 33537051025421)) (lf 1794255) (lf 1728691) (lf 1080971123556745246)) (node (lf 8412526040113757855876) (lf 794649) (lf 141304224768189) (lf 1080980471888609364)) (node (lf 1466531) (lf 70925010329693) (lf 9482770506747171569856) (lf 9371900858127027437632))) (node (node (node (lf 46731190542357) (lf 13288816666) (lf 46731190542357) (lf 46731190542357)) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 3285391)) (node (node (lf 121508719730843) (lf 120952453333004) (lf 121508719730843) (lf 121508719730843)) (lf 16040714439) (lf 16980549861) (lf 878300894926897196)) (node (lf 162731479343140) (lf 14967070931) (lf 9445872513899808129212) (lf 1144037463741677664)) (node (lf 516135) (lf 6778806309) (lf 3195157) (lf 9372081032898448162936))) (node (node (node (lf 2080579607) (lf 103365099356196) (lf 2080579607) (lf 2080579607)) (lf 12819325103) (lf 1657395039200723052) (lf 3187075)) (node (node (lf 122058542669978) (lf 999880487445200916) (lf 122058542669978) (lf 122058542669978)) (lf 121510330785941) (lf 136905641238713) (lf 1116999921649516590)) (node (lf 59926403915789) (lf 123709890928797) (lf 70927023841401) (lf 6346382606463792283672)) (node (lf 3825639449) (lf 1612353544697692198) (lf 3522857) (lf 1900723)))) (node (node (node (node (lf 873787397950718084) (lf 15972810764) (lf 873787397950718084) (lf 873787397950718084)) (lf 16845873339) (lf 7449976939) (lf 3178821)) (node (node (lf 981871590655615122) (lf 122060555403356) (lf 981871590655615122) (lf 981871590655615122)) (lf 127008023044231) (lf 2105585) (lf 878300893853155356)) (node (lf 55528894341157) (lf 794711) (lf 70926889558109) (lf 963877535526600768)) (node (lf 1433769) (lf 140202833862871) (lf 141304359002361) (lf 7822194192156302082076))) (node (node (node (lf 1206988891270258698) (lf 90169885884436) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 68723570810925) (lf 13429788193594314408036) (lf 3342685)) (node (node (lf 33537319477269) (lf 846758097832804364) (lf 33537319477269) (lf 33537319477269)) (lf 1925339) (lf 8121131109) (lf 878297596123529256)) (node (lf 6912598055) (lf 6376104027) (lf 141304224719069) (lf 1008923977362178134)) (node (lf 93091568025198314593337380) (lf 70925010329633) (lf 3547567) (lf 9298276011418640646208))) (node (node (node (lf 83418980840616371656237074) (lf 129752707727386) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 9298010295745849426076) (lf 69826572574767) (lf 3482023)) (node (node (lf 120958896808084) (lf 122059079008268) (lf 120958896808084) (lf 120958896808084)) (lf 131956429406412) (lf 16443547829) (lf 1008913530458210348)) (node (lf 15637749925) (lf 16846119067) (lf 115457138711704186634747966) (lf 1135032463510175844)) (node (lf 1515687) (lf 130307766132963) (lf 3490073) (lf 10335182874))) (node (node (node (lf 14429659287) (lf 15570599972) (lf 14429659287) (lf 14429659287)) (lf 17114325167) (lf 141303419363565) (lf 3416479)) (node (node (lf 53328528793629) (lf 846761396367786010) (lf 53328528793629) (lf 53328528793629)) (lf 134154714497172) (lf 1153058410315186360) (lf 954870335466537012)) (node (lf 1941677) (lf 139103053717661) (lf 70927023808625) (lf 7822194189957278826520)) (node (lf 8120705081) (lf 9076870068535266394278) (lf 3424565) (lf 15838666860))))) (node (node (node (node (node (lf 286727) (lf 114700) (lf 286727) (lf 286727)) (lf 16711622837) (lf 136905372803303) (lf 3522871)) (node (node (lf 2214797333) (lf 120958896275516) (lf 2214797333) (lf 2214797333)) (lf 11806492703664705601592) (lf 17248952559) (lf 878300893584719896)) (node (node (lf 10625756950164884652056) (lf 8781641055673546145818) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 122609976631495) (lf 8523833403) (lf 1116999922052169780)) (node (lf 15906218149) (lf 9298154428528259072156) (lf 70927023611969) (lf 9372026936926361485336))) (node (node (node (lf 303109) (lf 11006148622) (lf 303109) (lf 303109)) (lf 35738222026805) (lf 1941739) (lf 3162443)) (node (node (lf 18143888236565) (lf 129757271130206) (lf 18143888236565) (lf 18143888236565)) (lf 876623) (lf 2007251) (lf 1116999920441557020)) (node (lf 125906229469349) (lf 794709) (lf 114852675792889672658419772) (lf 1116999922857476160)) (node (lf 1581225) (lf 8265145767599913156766) (lf 141304358772929) (lf 9371909845535072895004))) (node (node (node (lf 1812111379) (lf 15570468884) (lf 1812111379) (lf 1812111379)) (lf 106115557138605) (lf 132507057823917) (lf 3228003)) (node (node (lf 33537050976269) (lf 846761396367736844) (lf 33537050976269) (lf 33537050976269)) (lf 7449862223) (lf 8389566517) (lf 963877533915988008)) (node (lf 15503581351) (lf 8255168603) (lf 139104664527069) (lf 1135024766928781398)) (node (lf 134702859460773) (lf 17248821469) (lf 3260685) (lf 9372081013107238862932))) (node (node (node (lf 6641530511650192507012) (lf 1622048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341807) (lf 9372026984762366017742) (lf 3252619)) (node (node (lf 34636831121423) (lf 693635708623208468) (lf 34636831121423) (lf 34636831121423)) (lf 1744981) (lf 974935) (lf 878300895061114926)) (node (lf 128654538801314) (lf 68725718556701) (lf 140203773386943) (lf 1117024662070427760)) (node (lf 1564839) (lf 1099008067021611234) (lf 3211553) (lf 12013830180)))) (node (node (node (node (lf 1597573) (lf 11006148620) (lf 1597573) (lf 1597573)) (lf 16711622825) (lf 136904835899561) (lf 3326269)) (node (node (lf 12349284502) (lf 130854501072956) (lf 12349284502) (lf 12349284502)) (lf 17248559293) (lf 16175177961) (lf 1008913529116033048)) (node (node (lf 1351843) (lf 1062971571138560094) (lf 1351843) (lf 1351843)) (lf 1108003719927611542) (lf 16980598971) (lf 1008913531397734458)) (node (lf 1433767) (lf 69825498701855) (lf 70926889525345) (lf 7822131141761518780444))) (node (node (node (lf 13355901063) (lf 14898937870) (lf 13355901063) (lf 13355901063)) (lf 68723570860085) (lf 1925347) (lf 3342667)) (node (node (lf 15944730714125) (lf 15973810286) (lf 15944730714125) (lf 15944730714125)) (lf 1794253) (lf 2056371) (lf 963877533244899358)) (node (lf 8412526040113757855906) (lf 696345) (lf 114852675792886373586534460) (lf 1008922877850550356)) (node (lf 483379) (lf 9371950412022486253726) (lf 141304224555201) (lf 9371954890327439704108))) (node (node (node (lf 14161240211) (lf 10335027226) (lf 14161240211) (lf 14161240211)) (lf 139101174472861) (lf 9298240007368016167084) (lf 3260781)) (node (node (lf 85837127663781805736280084) (lf 127553683800076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1827023) (lf 16712114405) (lf 1116999921246863400)) (node (lf 162730472685604) (lf 14832853203) (lf 9445872513900345131228) (lf 1080987068958376032)) (node (lf 9002857885867424759956) (lf 15504023779) (lf 3211535) (lf 9298276037806919712880))) (node (node (node (lf 7822230220957683957892) (lf 15838576672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575611) (lf 9372026984762097385646) (lf 3449251)) (node (node (lf 104464276209814) (lf 8781343814799604269076) (lf 104464276209814) (lf 104464276209814)) (lf 958549) (lf 2023639) (lf 1008913530592428078)) (node (lf 1417261) (lf 12839492374438441811996) (lf 9445881518900173848766) (lf 1144050657881211000)) (node (lf 9076653869361316282518) (lf 1099008067021611172) (lf 3375401) (lf 14765416540)))) (node (node (node (node (lf 1335443) (lf 14898937868) (lf 1335443) (lf 1335443)) (lf 94905178124558541550665754) (lf 1117024664621465768) (lf 3440961)) (node (node (lf 85232590957988797898440714) (lf 15839314028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1859779) (lf 17248952553) (lf 1135014318682636312)) (node (lf 29140078370853) (lf 712789) (lf 16846119099) (lf 1135014320964337722)) (node (lf 16040583343) (lf 105785658228184424395685918) (lf 70926621089857) (lf 8855148809891132719132))) (node (node (node (lf 221195) (lf 17180917774) (lf 221195) (lf 221195)) (lf 68723839311925) (lf 62129722662957) (lf 3244381)) (node (node (lf 51129237069837) (lf 140753461313646) (lf 51129237069837) (lf 51129237069837)) (lf 1925327) (lf 9224480056518695862450) (lf 1116999920575774750)) (node (lf 1368103) (lf 8120967193) (lf 139105067180221) (lf 1117009268907638868)) (node (lf 1466515) (lf 53332690051105) (lf 9482770506746634698944) (lf 9371909865326282195008))) (node (node (node (lf 46732801155093) (lf 120956614574106) (lf 46732801155093) (lf 46732801155093)) (lf 9298023808194401697964) (lf 1957999) (lf 3375473)) (node (node (lf 103364630364308) (lf 15569518604) (lf 103364630364308) (lf 103364630364308)) (lf 16040845519) (lf 16980549845) (lf 878304193461829676)) (node (lf 11342766245) (lf 16846151899) (lf 9445872510601273245884) (lf 1035953271707844708)) (node (lf 93696104730989123072213014) (lf 7315693605) (lf 3227925) (lf 1466380))) (node (node (node (lf 5838675991) (lf 13288898596) (lf 5838675991) (lf 5838675991)) (lf 12819325087) (lf 202318730371182) (lf 3219847)) (node (node (lf 122058542669974) (lf 8117414150532183326740) (lf 122058542669974) (lf 122058542669974)) (lf 134705007206549) (lf 141303956185273) (lf 1135014320159031342)) (node (lf 59927477723149) (lf 139103322218701) (lf 70927023841393) (lf 7084252369413516525592)) (node (lf 8120639541) (lf 131407277777095) (lf 3359023) (lf 2023656)))) (node (node (node (node (lf 1409392645) (lf 17180917772) (lf 1409392645) (lf 1409392645)) (lf 138001394393243) (lf 8255299691) (lf 3227973)) (node (node (lf 981886983952629915) (lf 15571058780) (lf 981886983952629915) (lf 981886983952629915)) (lf 1035945575865442498) (lf 1007733) (lf 954870333855924252)) (node (lf 88255274378863047984037892) (lf 8120967255) (lf 70926889492573) (lf 1008913531800387648)) (node (lf 1581231) (lf 123710025162911) (lf 141304359002353) (lf 9371720694350722990108))) (node (node (node (lf 9887652997285959254020) (lf 103364025614356) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 95509714830349899516968988) (lf 13429734148749317144620) (lf 3162463)) (node (node (lf 51129505521685) (lf 990873288056143884) (lf 51129505521685) (lf 51129505521685)) (lf 1053962173398220994) (lf 8121131093) (lf 878300894658461736)) (node (lf 15503532199) (lf 6241869907) (lf 141304224719037) (lf 1026938375871692886)) (node (lf 93091568025198314593337364) (lf 6510321697) (lf 3383707) (lf 9372062987713613070400))) (node (node (node (lf 83418980840616371656237060) (lf 130852219371546) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 4362592315) (lf 140203907735783) (lf 3539313)) (node (node (lf 1302559) (lf 15570878476) (lf 1302559) (lf 1302559)) (lf 14430150867) (lf 16443416757) (lf 1026927928967725100)) (node (lf 128105521160357) (lf 9224371956933029675162) (lf 141304358985967) (lf 1144039662764933220)) (node (lf 1515671) (lf 130307497681061) (lf 3162395) (lf 12013748250))) (node (node (node (lf 10671546515) (lf 129753378816036) (lf 10671546515) (lf 10671546515)) (lf 17114325151) (lf 16175194349) (lf 3359103)) (node (node (lf 35736342749209) (lf 990876586591125530) (lf 35736342749209) (lf 35736342749209)) (lf 1098999269653364884) (lf 2056315) (lf 1008913530995081268)) (node (lf 12684992677) (lf 9298167940976811344076) (lf 70927023808609) (lf 8265006119719660945432)) (node (lf 8120639529) (lf 9076843046387410583718) (lf 3473717) (lf 16577822828))))))
set_option maxRecDepth 524288 in
private def p14583 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17142eb898893470bd44d149b38636041a3e7c3b70f9d17be06980490141048e091801c8a7f0d0c070853f012911c630185ef02a5100e236840308e126c6193832f020d01c61498070935f03a41dd85d19356041c2f485d093130bc44c449ad806207ba4d5c2c901d201024cdc10f133526a6162854705ee0e1a332c4210cc9256e4ad8646934f15542e3499989a626624d2c06709be01a22e7c5cf0b8600ea4d1c4250847108c25b49a182260faa320c901096e109415f46278c4e190230dc17d08a111ee21082d508f6186a4ccc20709f5012e02582e480e310844cc406b80e2002c035499186a20d4c4c8499f86b612da2b8c5710b6d25ae13c85150ae125561f0895492c316742a9495785be0c32490c3d308a11f3e19e836a8cc70cf433146818c4a19f62e580388cf7123c1f184508cef09d44c845df8bbe19ba33ac02707ae1922337c0470166025229fc53f0ba201022efc5df0c8d199e1fb829e8ccb0b5c490466387660daa32ec3f708291926175829a85530aa41b6464785e60a6a04bc343008e025a322c3430c09186e1fb846a8abb03ac2ae85dd800a01022aec03712c113c605785dc87e713941f9430589ce0c12270c4e109e1138e271855c812f00dc04b4095806e0252022c035008906f60d681bc808300d40204039806600e201ec033007900fe019803e8c230b544b545f58c3617d20ebc66f03ad183e308860e8bc718442f145db8c22176a2e9c6110ba5189e33b8626869719141a545e58c8a179231fc65d0c9118ce33e86628c5b19f433d45f78d0217da1e6c6670799181633a86048c5719d431f44a18cca12821e6c64707990d2e319834a855718b415546298c560aaa313c6290555181631382aa83af18140eb440989da255a171c4ed081102061718080881f13ac3e7420f841e103a4a2c4051289250e2768942925f13a449742a585260a9214fc293053d15a627585688ae313ac2b8456b89d615aa172c29505c913e627484f88adf13ac2b744fb89d213ea0e7c1b1039d0ffe27683fe922f13b448b440189da10021fdc4ed07f50586264816087fb13b41fe42a185260a82185c4ef06150c4e2778312861b13bc186431189de0c424a8c5a912a117660c085d8933b05e42ab499b82f204c24ccc2d5057d24061a88900932f256c14d499582f204ba48cc50f02d504d6292836c825f04d4006812e92030d3c25b44298852119a303c1d70c36181a47ec419082e0f3c20048c791fa234c46380ad11b123f647e80a90186240247ec90b016e23f22e1c6770b8519560d989188aff1c7c395857f0e4d18e631c86550c41264e1a68380918b144c2b64223836609dc11140b98172030405580c5119502e64c980cd017223124c9c8d5016a23fa4c8c1b304450c3e277830e931f043c0b546638cc612824c6c0130261262e1df836a8bab19dc2ea4989810e016a4c3c4ef01060c3a2ebc6670bad177e2ef86750c39261614b842f057d260e218842f096d257624b82dc885713bc4ae4429885610a425b4981852e12da4bfc10f02c925f6087812c92f70f1416e4979876a0db22e5c6110b9517a632a85e892ef10b42364975885a0afa4b9c34d075525c602483ee82db10b40b6496f89de13ac1d245e18436027a29fc6550bc114d629a853f096d25b60db81b5003917ae2f5844092d70fdc1514927858a249a328c033003e02ec01c46438bd610fa1d6c6430ca10ea61d682b507510206040830c927f13ac13c893e8adb13ac2b6462f8c5e0aaa48fc4e9123d25a62088962842f06bc049821692cf06bc10b49658c2619fe340867e92832504143496389d2083c27c4961869203ac04a495f92b600ea4aec2df061d256e2e586110c4917f633785fc80af015c0df46098d021822204c40912ad256605b884e92af04fc1ff495587ba12da4a9c0f5037d103e274840f09f12546274820f099a104427c494f84fa11aa0dfc1ad037d19c633881528be719742f9494d8c2e19b6337866c929713542a946718be619743384949836208040e740f58bf619aa078c0f103d203d24a3c0b31189186608385c30cee179a2dec5bd0c31251627484cf1286077427c466189d2134c10384f88b7f16fc33084a092870f3c1ff49418c2a17ee33e85fa927f14542b646038b7e180c0eb493d8c2e17c633785f08c971a04325465b8cba196a473c0c311cd24ee3098284927304b41f645dd816e02a447945bb8b76177249bc1b309d6145425b43f589ca0f2c1fa41cd836207320e8c1b103a124d61338505042b06bc10a47cf8a1215aa2ecc4270aaf043c0b345558caa1762252c2df05f90fbe1a9809c87d3155c251855481230fa425283ee811702440ef808a8f731ee43e7857b0fa1187e024809c89fb199c30f42a385260a8a180c4e9041e13f217dc2fb094e0c02499c4a3095a0be2498c07d011d24be10884fc925b064c235492b8b8e24a632a8638924f109c15f45ed8c8617b2492c355096d248e23f842108a124861ac82be823f008408f803b806600ea48fc4cd09f5010e01a8042923709fc284891a8b9b19d42e6491d8cea177a2f5c6510c86172208fc11f0b8a199c2f5491b89d60e8c2d0856c923309e428a822284130824047446589d6119448bc1470801116e22d813d03190ff609f83fc82c307c40d6811d046a06f20acc16102b207ba1f9c3cb07e5) (q (ReplayFast.packedGroup 6 0x133c099427784ee03da0cac19514d5107e0db841e94e313b4274841694df06c40da812c94db168424c4a6b832e07ba534c0bb018220fa49ec0d51279299e06180bb1085299606080c3110d287e4ae84fb083125de0bd8a1e8cdf247c27d84d1070d064e0d8866e82db064c0b6446f859e11ba2b1c5630933064c4bb428389320a0a50fc96d057a287a531c5ab13310a0e14781aa847f1484141823e888314842204a6187ee199c4fc8467129e0c34256856c94bf147c2204a5982ba28e24d6c7f70fea07ba152c9ad06120a9212ac1b103660952312c17902d5031e239841d0a42031c2f541c3838626b2220c4730881188e1e9899a838b06140e2461d933226521b1c0330c46187431283ad0c0a172c2218363007d159624c82d507ee29644fc856502b1296624c8a5894bb0c240f74a5b94ae135420c4a5985aa0fdc308841713f200c427b81ef0acb065c2b282b694af106420b83cf07d910b616a83f7085926ce1eb844291e70bac479495d85820f1c4ae4315862a26ca52ac0a9020d107e0d8806c868f107c1a3860494a70d4c051466f840207ba012c3430049178e31f85e30cdd18fe1a182f301660daa1edc63f07b5294626d82f89263038c1a48394840b02040378069040a24c2220c41d088109461288132949703440504a39821e05fc5104017802e04b247fc34311fd183e307865291ff02b41b548eb80f601341f74165821e0592473c04d0145059610d817f02c900de01b8a4a8bdf0d6451c409f81aa027a278c3530bdd04261418108825713c409580bb019223fa095c4f111ce23aa091c12b0245293e06e8a3901b5242e495803e86db0d0c05b836c91e3242c06680c911e1242e48580c711e50b7e16f82f890070bac17888028c37109c30d4a4d831228aa320c2c50c811f3e06187ce94970d243024a17891e285a524c1b703660282523c10f0ced291626d82fc933f0d744cf467782d619dc0b34a4385d60dba51dc00f003604b251cc0490145287625184ab07d52686213816b1436268250cc3d30a36113a0e2c1c5025d177e1668a1c8a7f02b429f4025804a177a322c0370c8903d60fb80f48987130c51d4a138b1228e213dc27b01ed19ee0c3867a8c8f009432349eb859e284a4a4c17f143101f603e89ea812f02cc04b42498492252250dc427143510ae03e842a810313bc040420f899e083a515c2c514550e4e19e839293a327444fa4a4189ba0f9a4a7c94f08cd28860148a2092b7008c4ad803892e3034c4b845e7878e0b7210cc17b043206440b245d5800a179c2ea805a947f0bc44e94a3d842213ea51ac2d3057d26f6175866286e30dc415f4981884e26f2496c2c3030e109c33d4485852a2602216c42d090a24b22e8c3a30ad911be1e182dc88d303a42e842b788de0adc23440f5946a03d44e6499d8092026a463c193133914a62828528817302e44634a3b847a04740de4a398976138251bc4c7037d0c062088300946b13040de4a338b5a082c48f4a3180f603ba4b3c50512cd15be13e856e8c27184c33f84e2942b008c50a49ff890227fa286c1f90a1a0532517c207039d252626f8065129128b6249854308a528ae2a684528c5313f43144a2985260a545044a278b3a247a49ec353127928961fe82a28a97152c25b45e186a603542f0496d81a225b20afc1c102be04b2072c087020d01061108164805b00b40728040931b00244c64a2382ca005c0504a21838a04b24f0c2af13c1287e10d8168943b0b741ce8666943706044c74095868602b404a4135818a0edc19e81349433043c10d816a8c930f5c01f85c509fa192250bc3e3089d19f61b6867d0c7928560ba895f13a50b961ac8307009e0b92509c2c3078a284624882dc935b00bc4d64a0f893610622e1c5e70b8626e2506c19f02cd282e05489b88ccf0b543334a0980fa0c3a16cc2d90541281e1788778940b05c401f454f86e6135c2a74a038746280613f856e93ff061c4f3455d923a1734164855c88fb11f44f3490187ba24024fec1b50226240229ec53d09b60e0a4e6c4c1139927ee27684eb08cd27e601782a293a327442e349f7866a016a1c4c92b06d50e0e1c182af071127d601189de93e7156c1ca45eb8bd600fa337c3430cdd27c6213816a8bc7178c31e49ef8142005c0b54039803e032401c49ed816e26e24b6c049127b086c0504455825a04c42068660889f113c1588454828300744b6814103dd143649e82888a17142c28682be93d70844047499d885a2672262c4c506ce14a202bc4c503f608dc02b41e98946129c1ce830d03d215b24f4c45f0add279e210845293cb12344f1c2c305b925e619e8978938f00840ba803a86a305e408782bd06a60d442ab867702d517ce2f985fe8c3f271c30f49e1857a11424efc0c300710aae155892906d1108e22a84510a16108a4e1c663067a270a4eec2bd0899276e4d284b693b30d6407b49d7884211b20e6c4dd039927561e784b693830d5c4e049d3804e0f5c14d49d19252262a0e6c1290399273e28f83c106dd27360fb84e0939717c40a94381870a0e0426b850b096d272613c856a938f09dc05045278c5a149a4e2c0e9076e17424e1c9290555174e3e789ab0ba618f24e0c431057d26fe1a1898b85d6262a4dec2c508a126ee04183109373008c01c49b7808e262600f89890ca126d614c87209313) (ReplayFast.packedGroup 6 0x1f74019885d012205d44e387930b9217042e285cb05ce17b44c9885905920f7c003802b10aa047c0908611059a0a8c0f984cb10be0fc40df841d0c5e0d1c1e685f9068a16fa1a7c2c10fc61f7c2a6838705720d3c42d40af817602bc42744ef884e293214fc4ef09da0a7a298c48d059a278a240c48113cd13e60ef81db01ed134e02c81be869f0d3c15a864088fb150c0c1847c896b12a422944b383ee1efa257c5310a761212254c5370a921212218c557033a28e20a6c13902990aae19e82c705550dae179836b0c6a18dc30284fd08362484323441f94c61772069c0d306a625c430f80f6882b07e414342178a0a085a10ec431043a05fa1aac2cf06aa0afa1bdc55d0c690dde15e89a913450dc61618922861b149433e42af86ee0dc212bc20b09f106f626382370379078e2688a3c836f134c51741b589a212920b6c51b0cf900ee01d89f10ff5035e1ba82f880d71e0c21b877c80771fac3eb87a900d6035c2378803007602944ec80a68077008c3d2803b036226e42e284fd05360f4c097867481af12a425a806b05fa07940ec808f059a1e9401d84330f5207840d981b7061a0a8407b800901ae200c0b680a501b226e405185c7055e0cec49482dd07620dac3f7416d861a27640538779064a1e8a06bc1e503c203dc3d484a903b206d40d882c112ba0b7427d80d702da069c0968a5682db12a40ec84fb061a12bc12a85510f6d035e3d484a9036606c40db80d706f21f0c12b81a714ad01ae0f281d9011e0b343d484a9096a06c40db806b061a0a84004841f00ce0be41ba837b05b901ae3d484a9096a01ac23782f880d707940ec808f036206dc036806b005202944dc85c509fa05b41e1867482db1ea416682dd058219d201dc4b3095210cc01d817907d900ee0f1879b02f205bc0d0803b0f52078c259841502da100201dc7a9095207641668a1f0fae008c01d85c509fa19d63f386750fdd18be20e82cb0c5d04be0ae812e8f8706cc0d88185150a095a3dbc4af03c215b43d487b7100111be160846e8f53126c3d24393876e0e4a3d3c13b02a11e960f1879b83c207640f289ac8f27008c4af829a8f230ab422983ec8ce317bc0ff867084cf099c10a412b84e615b2053c12b0f22232c45f80a711a91e463c8894711751e4605f80ad117109a600f80c90072269c02f421784d2085a31ec2b114e917761f1841887530ea431e888882471d9c09140ef813603ba06bc0dd14a6035a04dc5dd013519de0d1816686cb0d9c1b2872e8c7b18f433b87a507221ea233bc38f071a1e9a31ec7930f220e2c3cd45d5946a18f22e7c0870ef10f9607489af0baa03921efc0230b9e26aa0c0c4270302286c087845108a60f941ef89190a1e121425b835b057d196e25e84e08a2314442b444c189822734293c5270cd505a621381688963145c33b439f873e26ea255c4b109560d7a205c4a309560fb203dc07b01e70e8c079431185260c42204c0e901c22422188c2cd057d0a762058408810b116432d40818102007414e808506211a0e22e865b89c611dc32d868287df046c43e427792e213c406983ef04ed14be054855d0b82282a295c2cf05b912b625584ad062607ac200449f8a56127c29747bf8982254c4e647bd87ae21f23d9c0c3017623da32ec4830cb9187e024861e8c4b043c31242df89a20b7a322c187142d17be0ff8a1284f701ec13d408381061eca1c0c2bd070114fe28882be84430b2c32285c113be0004001853e81db03b411085ee8c830f7432047bb88ce253c462464982ea008432447b98b8a13f433a47b5814e26da1f7c02f009a0a8404183ee8f670e7c4ab47b18f621ecc3da85910f8d1ece2bb85850f651ec63e187b10af61f120bfc17f131d1ede3dd87b90f7e0c8c3db456b9332019a128c0cd140904c6128813084fb118c13e856a8f731f4c3dc87d30fa91eee3de87b90fa61eea3dec57d0b0a15dc3de47d58b221f523e9c5970b021f4a3ddc57d0aea1eea3e9c58d0fa50c360f284b50619265e0118997007d1a060118681053503961dd80e4938b02fc4e245d38f9e030c2e9863d000228d62e589de843f0d7410f45f388fe278a2b1c359052628d21e8c2d70ac5050e0a183d107fd0aa601e85c90b8e0eb449482a9088516c610584cf0b6213ea0a8c1bd0be605423d0c4b509520be21d0c3a107360afa3bfc4d109f51dde0c3815d07c604ba07ec0fd020203e43d040fd8efe03f43bb416d836a06cc0b649d983c207940d981b7013627645244a85834e29ba4f8c1b5036605f44f84253831205741f18a1704a604ba320c3e10c81292e0ee81e70521087e024821f149529ee0628a7a950705dc2204a8189ba12da511c17b144524061f0890094e705745394a7f8436095a0a6c1ff029929f60658a7b8a4a0dba511c35301aa288a53cc4730ab61e1a502c021140923ce32286348c1f1b5408d86de847f183c11f454b85e223ca29cc5390a9525664ac80c30152215a2eec9d9014105160ad815703dd01060c88040812b03842ee8094828305040a281ee9447086c5114919923219da53bc17d08a5108e0c4844f0a92108a30dc4950c35242e01180cd1216148c4bc461b8586186a53ac2bd070d276e291836e93270f0c4c94113822601ec4ed4a7387c607124f0c9e106b625524acc95910d127ce165834901d627ca535c99909f6))) (q (ReplayFast.packedGroup 6 0x17942c0809d050214ec028823b0b1a0a5c14a836105ee24dc38a81af04be01ec031869503f6041406780930d6e183404184630e8a0fc403b813d03ae182c49a407b80a208ec052800f00321c1c03381f1146e17e430482170d6e01e613f807a80e7139427685810bca0a0429d858d052a0be449984df03d209f4383874507e206b40f88a3704c204f42fc860300f21adc02ac27f0ba1014e05284ed0b1a0ae4156829300a6023402a83870a5a1cda02ac4ed0b1a0bec03980550e0d01ce05284ed0bca160404e82810a7608ec2c68297052a0a4c0d681f1146e17e404485dd08561d1417e84e70946136c13e875b07e20984079855505c608342a88073027a180a044c23b03e228dc30085bb09da16342f28581052a041417e81e90e8a01dc044408d80a602340f98999014a187c17d823b09da164430384070822103445f851f0a3a0d9c37e87330d8a1cc40f88a370796046c1ed85fe8c0f0a4c39a852d86ce23e225cc4ed0b361cbc20683f385321d2a1b2c20f08220b9e3ac82990e6907ce04680531181023602980a50c3e0bec149808d06ca0d9c05b873b013a23a2046c0a50c3e0a4c47c405380a62664276858d00aa02341788736811b0a5426f82fe80ab029415c82ad052a07ca029c23b014a13b42c6828105720ab414b8295052601541b08385070e187c29d85810e0e02740d681f1098e014c2ee842b0e8a0bf427384a309b609f43ad83f104c203cc2aa82e3041a154409e80730c06181c2fc86790c9a06f41eb852d07e6141422b89c90e2901ce039808c81e7098427381f1035a046c09c81bd0bf2180c03980790d6e09fc0794055847613b42c887cb05f601543e340598dfe0164397405580aa28f449784b9099e0c0420382f10e621bf4362873303e20b9a3e5c58d0e0e016417d873680ab015437e80530d151f1e39a80590e091f0e323872b0e5215e438f47a78ed61cac2c187248c3f0ae41568295070e134417e459b8c3e1da42cd87528c3f16442c9874e8aff1e9c2bf41c9852e0a5432a81c9126d027615c80190142183c04e45818c3e16342c0877083e707cc1c347bf89ae0a5417c47b7852e29023d9c297099e10341f3476b8ed6166c2c287548a6f1ecc29b874e8f67166c2cc87668f4f1e9c3aa85810ea11e9e2cc85870edd1dae3b585870e9d1e960ec891e8f471d0c18b87348f371d2c2cc875a8f0b0c5c39f477d865a1ce23b1c32d0e351b7e19687268263006c007840d082204c22c4c2950526162236cc4dd07d91aae26882f88d370a5c26783ec8d3313b415c82ad001e0a5400c86a9070e163435381e313321344343c06705f91a1618d87428cfb1d9c3b585750ed119d621a86de81f3006415c80a10e321aac34c86b9012603e4427460f874624fa2cec29705261672230c6d10eba0fbc38441d38eb210ec3b441c7852e006c007809107ce071c09641558576006c0c1816a829f0a5c1498461122d04660aa81d3029d045e307811702321c02323c6470ee2161c3a946478b2615ec3aa464193321c222f2c5e50eda16643a9463d86321cf230fc76f0af61db2207c27f081d183627685e50b1a15ec501876e8bcb16342c987508bbb1a542c686888b5b1c6c18c871c8b3b117c1fd4589873a0c2a2b1c4eb0a1212120dec1f103790fc61f886ea8aab1554368455d852e006c0078455099e0faa2abc6f30dea162437b45518aa21d922aac6c30b1a1b3a2a8c7630b1a1c8a2a4c5490ed61d9c2c087248a7714ec3b487670b1a1c922a4c5490b0a165c3b7454d8a9a16142c887708a9b1dac2bd87688a931cac2be87268a7714ec39485890e4d14ee2cb85910ed914de2cb875089db0a4c44d431d86660c743a2413f827e100225ac6fb045e1c2a1b4c9b50e350cde34d80ff0d0908ce119822904561b92119c6d904661ca2116c3370db208b437d43378452089c36a431f85760ab40c484b483e7137c17e41018e5e1cdc02dc29505260cdc18f868b14121cb2012c1f307a60da4467887d004e191c31089290c7e0094059855505e6011c02d810111ad0da61b488e30586109c2b188de86d30f4c323862112520bcc1b489bd014a086c0c1825d09ba26821dac21b030627ba1b4c33d0a36150c1b483b511c90dfe1bf8065070907ce1f188188197032c0f980c1018a02f445f44c9840a250c23342578b5a095a234c509099a16742a843ff929a0d1a065c8f103e622ec06588d487e31bdc2c686f483e70fc43d981f311b10fc647888d2879b01d4131860286ef1644143434f8c4e0e521a3c261050d0d161a68384819f259c06785e50c190b9e08d87a680ab016402a868682a3132408d8150828f13b40a381ee840b119c0a3846c83e702fc06288bc8287050c1ff82970039047e130813903f211c2057c3c113b501f61dd80bb010e26240028468800f02bc41c80a5109e25640608853000e296442d40079072214c160884f0fc61f7c428800700fa0f5c42d885d091a153422683770c7901f608f885d02ea01f4173879280fb05d4160899303e6216c42a82cd12ba21843c9832d062e0cbc03e847310be18443338009040901f63e5878500fa1f320f9c49b10b5047e160854d03e618f408f41f385821f8c3ef8377023f1134246885a800f214c3f187df10720f4c003834f05ce0ddc3c9816f092a28aa003c85107a6208c01182c10fc2) (q (ReplayFast.packedGroup 6 0xc743a8814f04da016a19ac4d50ac509b63a881fd052e0a5417b84db0bca1d4c49b84bb0e1e13844a6820c829f1d440fe87a90e960a6425e872f05ee179413684e103aa098433486ef0c96053c1fa874c863b0ccc19a831d14521a5212bc25706390e062d5891e81af0a5426d80d686eb1cdc14c875a86cf0a6434843658ac6076451343558362136425b432b89c212fc4998734846b08d436b43298a1213344b0430184ca097c38c42ff82c61bba0fac5370e3e1c9c2ca8724820307d43b5871e80b7016c0808a29065218f217bc4d70ac5016602c86a082870a5c149814307f50b8e12f828685ab1ce421a8734854b04a4144429d85f21cb2046c0630ae60aec1568295086611341f0808d093d081639187030ec208dc1bb41438576003c00a82b300320a4c102814308cd0a2614b86d8850b0a5c14a81b11501085e10b84b4827b04f438e427f89d213ac2d9413f852e0a4c09f405b8202016c198832b0ea1016e347805b0d2909f626384bb0e0d09be24b8052842b141412f822b042909b60fe82890c2e19b427084bb097a1d7212bc2950526261a029c05300c61ca203bc06300ee1dc20e9c1d30dca19d437041d383a610e421b875c848307f432d423b871a1d22117c6730b7a083a10bc23704561be2107c1f904be08ac1bb420d84be08ac143408584ca02120fdc26d0d0506be0f281ae83eb0ec43d3405b8652016a0f9c427076907a626584d283c70a541aa40c7831228b200fc01f018d075e16885f283a30b044c941cf899a095a031c51b00c5072616a8a60835f077c15241ad85620e020a9ca7111f9054605d8988818f05dc063413b8906177a099c29705260a72031c063022f0aec00d819f0ced024e08b86cb0d7e047435d406587e61cba031c07700a613b414b82950e5604cc37d806302a61c7c2c787250106019404987210e461a240fa82990e36134449b89690e161b0c117813b02a1054e031805300ee1cac2c4871d00d20c5c38d406380a6018a09ec3230e4d03ae075884e8267014c4cc80638e4e13b42c580630e3d024e041872103c60a6438d408d86c20bfa03bc05309da156404680930cfa01dc2ba81a90e4d046e100826f04820a4203bc11b0e72023403b876c82370234079c32d0ed9024e2be85770ed9023627680f30126046c0348133027a16c4046413d89da024c08d80690aee03cc2d882e682671ce42bb87348237046c2bb85790e9d046e3b485830ea5024e04180930eba03cc10582990efe1ce2049c08309da15e408d874b00d21cc4049813194521e12049c08300d2024a08dc4ed0af203cc105829902361dfc397411b81e62664034820b0dfa006c0078293060229ac362811b10ed03ce2ac805309da1ca43e1857700d21c9438d80831369014e276828100a615642bd87c30b0215340348083013b1ce4046c2990eb901de149833900ee1a5a02ac39d00e9014e02a80530eda0ce4191869714521d1a044c9370e2d01de215807586461d1a02ac0530ee213b414b82950526015410784cf128a020c36889370eca166c0fc813b0e2e13942c48a3d035e097c3a3869700ee11c202ac05309da1d7402a859b00d20a6439c4069801e0a5400c81e309a21dfc03d82070d0d0156029877100ca1d943ae8297052a01a420886d105321ce4268893700aa1c5a034c0530cc21d7400d800f05321ce4268896902661182032c4070b3901560f1869703f6190409d822702a1014e27682970526164c029806900aa01d435086470b36119413e80830e9a128c28a874b12d21c3c364808d045607e409d84b902a21bfc1038065039e04c40e8407580aa014c034809d00ea0224067858904fa128c51e80f30d16047e192872c81e70a64348831b0e7d022603a84ed0b220b9a03ac4ed0b22133c51e80830a9a1cd434985890d090156029806909da164403a8089013a047c02a854d0106033a02ac4ed0b220aec15982930b12183c5018055094628f40798945010611aa079c2e708be04f414c86f10d961d5c348873f01e61c4209ec6ed0d8a1ccc345872d0e1a03ce272807701e5047e10780cf00aa128c1b28962819f1d7c14c873a811313b42c9859b0dde0c04276859b0d9202340fc8139080e10343a6874b07ea19342fa815280eb01a427685930112166c37786b106021b2403a808d819e1d2c041c083011901d6276859b0c8e0a5c14a84070e9a139425c81e309a21a3c49b80750e1e03ce0d7811e819f0f4c364801b001e198409983ef0dfd022602982db0111027614a84d100f61a6417c40938e620cbc348408d841e10342ae408980d213b42c88297052a1a942a686f30d6a01ec2c482610e6a1d0c27382990eb2083c26786cd147a24dc0fc81390d261c4c07f81af04560f3449d4083888e1eca03dc29506ea1aaa03cc6f105321bb2039c6b305321ab2034c4ed0bca0a04031c2db0a75014e276858d0502003c00c80a50476014c028807b0a7617942c0809d00c6019c34a89a500d20724082871504be01e435b827f074627a40394079852a024c067836105f1018e05284ed00f617942c0809d00a208ec2c680790d6e03ec041826300c61c1c0f88a370bf61854142408381f6014411d80a5001e0064037873703920d9c38a825f0126033a03dc0a5001e006403d81e3133201ba03dc0a5001e00642b540738aa201cc27280a509da) (ReplayFast.packedGroup 6 0x13542a183ed07ce02340ae8185050600ec20b8a7102be065448b408d852e0a540f281ed0a6901de15682b30b5e0b7203ac02509da01d42a481a7004a13b403a85490076015c03b84d5052e02341f583e7089628ec08d8a1a811b13b42a4807705760acc1498a71011a067c2018a4b02a5023626a82970036003c126824b095224e203ac057004a01dc26a8297088a126c1f3405780ae009415682b300ea023416e80d786e60f1c03b408d804a0b6c04684ed035215fa04cc293112902361498497112901d602b802505760acc14988950132106403a846d011a1efc0cd85b28133125c046c7bf00ed01be0fa85b909d9016e02d875504761ae202dc05b0d620e2c357405b871e0e4439e405780ae0dd416d805a80af0094067837505760acc173857d00de035c1b481fd04ca03cc22b89fb08da015c14c865b0cd219ac33f85fb09c613fc283808d01321bf40b181610db503ce01280cf06ea0b9c03a8143065a0a4c39984591225035e1ba806f004a033c173857d09da16bc02d4075883204fc209406f86ea0b9c15d82ad0526113404e8075082601ba03ac375004a033c173857d09da16cc0a181a7083101be488843500af0cb4398405586ce1a2a012c0250576015c1568055089a0a4c44a84190342074c44b4059878e0be202ac12900aa04a42d084ed00b2009402b82e70b2e0dd202cc4eb0a120234012805700de016438086fb05321bf402a85a300ea13b202ac05505ed023614b829506a901d638285950dfd01be012837500760bda02cc1b90a12009402b82b9001e006401d82f705ce0da42d1812b09da1654032891b08de01d4121824f014601bc053805880eb0aec15681a308a20fa2012c02500760cd202ac3730f41009602b8297052a01d40dc812900aa053407980250e6e136c49b80d704b10096079814d044a015c03a812900aa14ec14a84b3004a01445228738804b015c03a812900aa14ec0a6822501e604f40fb89cd01ea12cc3358673022a18b42de8025068e0232012c22507a60244219849f12b60092046c9cd0cd618b4259805101ea045414b8293011a0fb426d86ed08ca067420b408d852e0a5421983e1011a053c49b85050e1904f614b87290e36136c4e680f5096619ac08a80510c5a0fb404683ea81e7015c03a812900aa1b7c03a8057025201540a680f30a760cb40f884cb044a0cbc34a81550c2e18542fe862d037e07a417986a70a52127c38a8245027905561a382870dea098c35b83a304f5053602b80750252015414b829502aa1db4394814d044e1c5c49b84db0ef9055602a8053052a0a4c0aa83c7078a0c2c3a28167062e1cda0b3c29514a105560dc8297052a053411b8217126e136c3b1414d8526221209ec76708721b8a031c19d02cd01562d380630eda169c03181b905760ab40d18453027a0154095413d852e128c20583e702ba28ea094c057024f0acc15682dc80eb0acc02b82ad00ea018c0d8807500c6015c2758155029a1bec14285150abe1c2c0948127046604f2094c4dd052e0a4c094414d82aa01d40c6870700ea05540a6818d80c6015c275829705260a1426e855f038e04a609481cd031a0faa0e3c4eb050a145402b8127027a08e411586d6831b07741018152829b01d40aa80570e0a071c0c6814d042e058c37381a10d7e04e4338414d834205320e3c70505760ab422986d5087208e4446418d80c615cc0fe84bb09c206340d086be831b1c1433985bd0cd217dc14b8293041e1be40b186e7027209840c6845b08ae0fec102415580ae01d40318573044a0554382827d0df61c1c0fe84e10ce616f40e386bf06ee075433841c780c615cc38281fd09c219ac31686690c120a5c14a81c70a0a1be449b84db065a1bf20e3c22500c615cc14b814f086610e436a812507da136c37e84c50d3a091410a86f8829b1c1c0318573052e0a4c20b8465029a1b9a0aac22500ae13ac1428515027a05520a7c4bb03fa149c270413d80c615cc14b829308ca04f43928767029a1bca09ec06309d60a142af813f05260a5c2328515027a1bac37a86e90d7a08bc2f7413d85260a5c03184eb050a157c2008137027e15842568515027a018c2b9814d0e2a1b3c0fc820f1396185a0a6c4bb03fa0ffc270407580ae13ac149876d0e120a1428a814d00a615842af814f02aa12b403a4155824e0554152414f89ba0a5c0a78127025207341f58203082d049e26e82bb055a0a5c229879107ce049c20b414f89d60a14029855f052e0a4c2328401027e07740e681aa829b13ac14285150e2e1db4100814d044a073437282310d5209243be414d840209cc27582850a2a1c5c27f84dd0eda015c15d82970526071c276814f08ca155c1488247034e1e443688267022a182c2f8814c838f0ab415981b18b4e0b720a7c20103620a44123831f034e105c0e3405783520b6c02b40998e1a0a6438840598d3e0a64351405780ae1c7c199872680af1ea414b8295063a13b42cf814f0ea21d4c0fe84bb00ae1d2c27082990cd619cc39785fb0b7a0834387893709be1bfc11b84c3068e0bfc36e40578ea213b42cf8753097607f43d484eb04da1384397866b0ce617ec2de820d0e1e145413c82850dfe08dc51b8057050e016434782630d620264518414f829e040c19982570d6d0c762f2856305ee13543cd82990e5e166439b414f8f52)))) (q (q (ReplayFast.packedGroup 6 0x2be07480c1011902ae0dd82ed010e09a204cc5c7125217a42e0862b018603a416480990f9d028601583de813b0efc07085e2811f0bcc047895a81330c541c94093819a2814495866281230d744f0408f94320dba046c3bd0211022607480ea810b2874255835f094e0faa00ec0490039020e424896d111902060be848080ef01dc4c0407b82ea05c44464079918e20d203bc90100b101d61a9805880e70d4c02f406d85ae016c036406f818a02ba036c2d713f6249402b40698a86122c229400f801e0aba033c00f02810196007808080c7003c3324061801e0e8202fc00f12e90176007850a80b7003c4e04059801e249a02bc00f057d0076007801c80ab121c1e84053896205aa012c0fd020603fc07d877a8007017c001805c8037003c462853f0ad9005600782c1059e0f0c15f898512de06b2007c01b00c2003c08b8053052a005426880588037018400d8057004a003c08b805305760acc149801505ce04cc2d2805b08ce033c22c88988037015c0938099001e045c029801509e60a5402c800f022e014c00a85a50036015c012857300aa033c03982e7013a0f1428081fb04f601e202ac02500aa006c14980630d5a0e7c08f40638636018a00dc057024e019400d8099001e045c029801509e613dc02b8025052a0acc1498a1f078a019a00dc00f022e014c00a85a501be006c04c84f3055a0aec0128057089a0ae414a82b305260c0c1d783c705f2033c1c8890e80cf0c2c14e4065862e0184031c00f022e014c14a829300c60f141854063804a0a6439f406180ae049a00dc00f00ae006c030806305320b52031c02500360184098873080c30264007811700a6005427982b9055a0a5417c82fd00c20f1c1c2401b80ae003c04c811700a60054279827f052a0a4c00d830b061e07942428561078a16da00dc057004a018c00d8067086a0192033c057064a1d0a032c3250e7d018e0128057001e074c08b80530132005427985730e521b4434b875d0e8e018c03283d706420c6c28687530e72041403d86a880cb0a5c14a826504be02243b84063801e1b4409c81990ded016e012873305321d5a02bc099001e045c1374025813200942068014804b009404c800f022e014c159895d02cd009604c8015080a003c08b8053024e16941e284f304fe15cc01281b3090a13fc02b805b0e361ccc042873a80b70a54149830b00b60c5c3a0405b852a0a4c185800f022e014c2b983170e3a02143a44057852a0a4c18587a2804b0aec04c8015001e045c02981270b4a13cc13f82b90a3200ec242401b8d2610d4348400f802a28cc266836500d213b400784cd09d20a5c14a84fb03b214e43df801b05b6020c012401b80d20a5c00784e9052a133427d81d90a721efc276806d00360aec02b817f0d35006601185ea801f003c034891e801f006c234806d001e00640ef81db040e084403484ed07d2018c06b837d0202019c02d80ef034a06d403283a880d30ab415985ab0b520b72031c01b08d213b403481010106018a034c01b07d213b4108846900da0aec159829305b60f0c1bc8057112613e44a2846701f2156c44c401b8576006c03782db002a13342d5806d09da01a403a856300ee082c02b844b02d501de0378381002901d603780150b561e92037c2ad0566284403a801b001e0acc14984e900da278c4f287a9089211144a881cf0cc212a422a809300ca2432036c1b30a1e01b202dc2b9052a0acc00c8293014203bc1d5831300b62224037884f016223d2037c0bd015623b2036c4e9099a1212032c22d0e1608d437c402580ca00941b4406389da033c03285830b0e0b9c0d4836880af0da41738585019d00962c380ce802b0a5c02b8075002a009426a8445092e0f9a012c01500ea00940d482db0b69005603a803b055a01b415d801508a612bc00d8063052629c44024015807601b403a857300ae009414b82950526023403b806f09ba1edc1448a71082e045425b84ff002a16cc0d585330a1e245c22b808f03fe02442fa8118812319cc32f84770655023e3b787270dc61c54180822909c6259420a401580ae01dc03784dd00760a5c14a802500ea02343db8a71096e13fc14484170ae60aec00a82b300320a4c0cf846d080207ac104808f02461dbc0fd86f4811f0a54149833906460c3c3464077804a015c03a808d007601b42b982bb052e0a5415980770d761b3c36986cd09ba1edc5388417096e023c2d986d1033e10e423686bd08ba03d2047c4ff0d9a15cc28786c1011e067c0fd86bc811f09ac35d8297052606ac361891703fa08a422b8613050d023614b81a70b6613541f6815d07cd01de00d800f0d7604b436786bf0122296c368823d01e501be036807500ae009415d801b001e052c096809114b628342d9406d80ea015c14b82950236135422583ed07ce0494538803b096e14cc499807500ae046c26a829708960f9c012807700de0a4c1f68125082e0acc15d819908da10040f381dd026e07ac5388295007612dc2878533022a0a940468573078a0a4c14a83130572003c00c808f01ee01b4527812b0252032c18083370a1904a609486c4825716b439341298d9e0c643634077823601dc03a411b804a01d40d185b2811b01d4012808d051e16ca07ac293122903ce36886d30d761afc366850108721302046c07500ae0a5c00d800f0526) (q (ReplayFast.packedGroup 6 0x21e43f887ed0042271c0ba85c90b8217142e383ad0bda13f42f483d7147e274c302832f0886210c17482ef064e0cec281812700d2215c1a5896d09422994443810d021608dc090404d812200fc165887d0202227a002c00502a100fe0488031058200fc029849b00f60b34237895d053e0b7403b83b1009a14bc03488b510ba02bc1a98277010602d43284069806203a404882cb083a271c0ba83d70b9217040348792809b229c455841d138e05d41eb804c816b00c40748091059617042e385cd0c5617a44d580450056062c1508a23060629a41cb80e5022101ee048803100f603dc02c81311136224c057888480f7126c04880310596225c237841d138e05d41eb88930b9217043c983bb01d201a61d685cd0c560c5c022843f08ba0e5a029c2c100d2109c0be84950262040c2a3889506221fdc1a9805280d300fc0488895059a04e445688b1083a271c3de8175009b11cc321403f8062024401f80f700b204c4441887b015e21d201fc45710fa126c1608031012200fc43f8877059a11bc09c80f304ee21ec441808b023e29e201fc87d093611bc428852f10f500de03d8108806301a4026809100d200c4014803b05961f94437886d004610740ae849b14b2219c08e899b10ca213c1e98177016a00fc4cb85c105d600dc434846f10d502ce16684950586109c0658180806300c4034804d892a219c166886d13ca05743bb841f0c8900c6048806900760b2c01a8179021e0134011854b10ce0b3443787e510d220ec436841d019202cc0ae80311386213c435804112b60f4c4ca898d141e0a841038a5c809b024403484570582219c166886f0fca20ec436895d05e2126c439846f05ba007c239886b01e6219408c855b043a213c3e2854f0099024601a809101da0d84175880d077e046c0a082c310321ddc3228a730cf6072c28d841b084a154c15589eb102d050608d80910fb203b440683bf05d600ec165881b083a0534405881902ba204c08ec02902f2043c4be801d0082070a08dc09101da2034175836105f6022c4048087017e1de406e811b1036094c40c411b81da0bac40683bf01160d8417d8809010e1e0405f82cb006a10744e18817078a207c239878309362062048c81900d203b41df82eb023a203c01381411036054c40887d9093600ec048811b029d054e40c811d00d203b41df82eb101e050440d8027018a053e3ec82eb00b6186c40b83d30cc618e414d4141859610744e98141029a188419d880b125229ec0a7411d81da0bac1b08069077e206424d803b059600d417d880f0fb220240458087017e1e043bc80dd01b2047440d82c30312204c1b582cd06760cf402b8817084a0b944aa8422823b02fc04382cb006a107408e89c3103e0f1440b409181a202420a7c96d102104561678114829b23cc47f411d817e1074239851f139e18ec31b83ad0bae297c21e811d000504462ad884c8123060c048405b93e2016a03bc9f100ed00c6018811081af0af406b414b858611f20a4c2d113ad04fe161848081fb0b0c4ff40bd8586279a038c2c300e1018e16180628167107417582cb006a0d0c0598047017a18142ed863501f901a60a582c3101a04fc0a4886d10c621a443588670a620f241758069012621920a5c13f029620320a0c2cb006a10740a04149827e21b4406814b10d2123416182cf13c60ec417580b70291052e431886910de0b2c080405b85860b3c30d842700b6078c4aa4149822a213a080c2eb004210740ba83d70201050e3dc89c6828318a44e9413f827e21b401d849b0fca219c23782cd10d604e413b8873109e046403b886e827f21b441d803b101a218c3f282f110ce0b3403b8a1510dd04e616081388213042443f413782ee00fa08fc087107904561ac811481db04dc40a40e38262047a067c029069a25bc0bc810f00b6038c4c2815b02ae0ff40678219032203b44bf82230caa25ca067c0cf03dd04f6074813c81c705e40714137826e203209ec0e1119904de09b8813059a1f5c3ec8077103104de40382c110262064166849b12ba04dc22b881b102e207c239855b027a09dc08c880a827b022c404808701e61e1a09cc49d0bcd04de40c8133893611ba098c49509dd01360bd821b01aa1784511893d04ba096c138818f009a064a095c1d1068a135c252812b074d038e4c280e282330b2c1dc81188257103c1d24059869a0b3c02c4111822204aa096c28d032206aa095c3f9031e052208cc349023104a61768a7c824f038452a412586b2015a091c0a9000d047e50d85d900b209d44c8411b815a202a08cc035083a189c4f940b5816a001a08bc2d7060e0fdc2144115884e015a07bc2c501ed014e4fe8052821305dc43a4105918e21e203bc48f00ed03de2a084930205038e4cd8a4112f901fe2f0893d032201fc07b40c986c2299c064883a811302240714103884e29da034c183084e01a205bc343016e0e244f6410186c6274a07fc3d30d0103f64fb863e81f7156449840e3904a038c41140f985d6174a07ac849010e21ba047c0c313ea24ac04740f38a2215a42898056815f02bc06085c280ef05f403b40ef92d615bc0b44091812207ca075c1711215035e15a87ba802b0d3400a4017857a005a029c2bd00a5033e16981ae819705ec21840bd806a18ba00bc517148d002e005801681631dcc3c783310f31) (ReplayFast.packedGroup 6 0x9423f80bd03ae00f6161847f084206640308148804b010c00580250792075a012c00b008e0dc4045803d005a0004078804305f6029c06c847f034606640a485a1065200940584047811600f400080f100860bec05380d9001611fc22581d7076216ac05880e101d204f4476808f12090116168847f084214c41fb85a108cd00b60a5800a80570004015802c8087002c01e82d10842003c0eb403d80160b0c0404037870a0e0c29e82e105f90006000800b058600dc08a803c8083228c1df82eb005627d406183d3115e171c246892913d60dbc45b851b00de113c0c4888e807b00d400188a901f2228a01bc001001601d41668003113100a601a800300510006000800b08420b0c16880570676018c01e80c5006e274440b4037818a03a41df898b006e18d201ec0010016108416182d100ae0d4c19d8063113a0eec07480370b82205406089b8806f0b2423f85cd0c5601141ca818b0ab20522000c0010016108416182d100ae0d6c1ae8063007a00dc444403d807a000402080f910210106005842105860b4402b835b06ba018c01bc0d113b21084168847f13f60b0c06381890846035c05e84d513a900060058063007a00dc4448001107d00f6005842105860b4402b8353110e00de005842105860b4402b835300c6002c16882c308fe108406383c913c500c60438030806b000c40e403185f6281a017c3c3025500b646480ad137e0dec46e401585d602da008c52f1205002e00588190006207421688128013184400480110cce0c241fb84890276045c15b8197033a019c27a84168017002c01680031166225c244846f114e14bc03e885d002a2122016c03b0016000c45088b30ffe22b444b83bf018627d4175802b05a212241fb85650cce171c04c83d313f222d449488a70cba104c037836f02b20b7c446851b0516159c3d8402b818600da005c02b1416171c2f480a90a5e038400189b10d0228541e9800b005a122423788a5112621ec0ae865c805b22a409988ae801700ac0708a0b0b8e17a405489b1142a24a44df8105001500ae015802d118e1224237801d10b6215442888590c2205d4050401d85a20072016c02b118e00b4216889f028621f2016c891028621da015c00b0006226442f88af093611bc00a8029915201f4425400b8006228c45783bf018627d417585c70d02285449483d31102002c53d815d10960714447401f8c3200f200ec2c100e50056166846f04ed002e06183bf010e194417682690b8e17a4494810b020e04a44e7836f03e206f40738940800f0a64221400185da02fc04389c50002021c1f24005859e0492001c0910062000c01d8005000e00b422b800b112a211c16681510272038c02388b1115a216c00f80151115002e0bc815d093611bc00583d3141e265400e81b7078e04b41478545043a15c2003c0a914d20054003400b93721a042e385e9001500760ae861d141d002e17889b101d22112002c003058200ec01680910062115c00287f7112a02cc166801d10b614bc45283c3019d00160878179005200ec0ae849b14b224b44be899b06a213741e98005110a225c06081b9058210740bb8035007a17241d684430a360dfc1e3889a800b11bc53882c1059a0c444ae898313320bd420b80650095000e0028091006200b402980c3077e01dc0ae849b14e224b44fa82eb0b8a02dc2eb885d00160bac34083d3132a186c0dc884901ea000a005c15d005201244cd83e3112d001620e8091006200b40bc800512b2002c014808b05f603640158221009e20e2005c09112b200b4018800b113e215c0ae89b901c2266c2e383d30bd226c4340400b805a0244018822110b60bac0ae86230d0100160168179083a024401882cb005e022c015804d13ea002c0b285c1031617340218005108100ae53382fb113e210c24d808705e201ac340400b812200c401682cd021e05e4020803b0596115c02689f502ca252410d85c103160af421785cd0086002c015815d1449002e0c58043008a00ac06f82a311ce028c0a381c10015013653382fb011603740268177107e013e17585ce809b1dd4197879c805f00a40068a65003a22540ae899b07a622140bb803d0b920eb42218525112100760878029003a05e402082cd053e00bc024815d0fea0512024c02902f229bc08e400d82f6086c4b680d1057a27640b5800d0091005606a893d009a013c00a404d80fe288a024c17b009225b44bb821f01a2086c15e835b0322026c4ce816b03da044a01fc49d12f500de1758680806b05dc11f8a82805b00fc0488031059600d402980c3077e01dc24d805b0042277c2e085c70b9a2474494802d012a013401089df0b8e24a4061807709360efc3fc87fd10ba0bac4de898b00d21a04453833b06820cfc02883d307b20f544b680830b7e18cc01b806f0cae18c445a8479060a0f143e487c10f5a0b7c0d08a0e80b71fa443f805b05d6174c43d4077915a186c17580fe80d300844ef85c7125217a41df80c3109203d417680ab04d2042c1b7888d03720a0428d817b14fd014e44f87f30fde228421382c30c36016c1f083dd113a14bc4488857133e0c42026c2c30206146c5214035812200c4165804d093600d408083bf01860bac4fa85d30d02171c43d8929139e29ec1b7888310ea10ec21a83c502f61eb201ac03f0122107401882cb006a))) (q (ReplayFast.packedGroup 5 0x13c009400b805e00b4001801f05a20b0c210847f009a030400d80130b8e11bc00585e9005602240464003804a014401682c30842031c01b83c5078e00ac001801280a30b444f2404f827e146c2ea83c1018625e41b6802b00c60102026c25101d60f0429185c7005624a4031836d0081001e003836e8097007c22080368093007c015855b0085011e19e816d020500060008078808b00044194043800220d2020c001104500f6000882a806f0004414403580021f6a018c001104d00be0008824805b0004403402b800220ba014c001104100960008830803f000441b401b8182281200bc7d106721e1a009c00110590046097815d1332283a007c1731365000e17580928003000c0008871000221b4216886680170d4c02b4001801e004400180010016010401a401180160164000c00f0002000c01a885f0a5e22a2007c00b03ae002c007847f00220dc4009839b03320522008c00b001e0b0c23f842100220f741f0803b00d9004e16882c300bd0046008800f0052002a008c00f001611fc008839b0292004c0cc83708027002c168842108fe003c008839b08ce0fdc0a4839906ae0f141e1802505b206640ce8013017a252c5108042802301c4005400f8016075c00883c90016003c21082c305a211fc018400f80220f24005842105a2003c0088017001611fc05e819902921084168847f13f60b0c02b801b03c22402008c00b03ae002c161847f084200441b8844d033216840a4401180160f1c21082c3018e000406d80b907620b4423f83d314da005c016800101e2002c23f80bd007a05bc01588db002203843cc8339003d00b6005847f0842005c0e4804508f6066405e40178016075c016800b002e00ba018c00f089900be1e482d1058611fc210800f0205005e00080f10016000c1e384090172036c16882c30842015c23f8797078e15cc21984750cb2197c33685bd002e021422687950b5e16ac3c682410f31005e16882c30842015c2b980fd030e005c2d785ab0f121e2c3c6879903fa08a4171402d8016075c005847f005a13bc1e4402985a20b0c23f842100c21322008c01112090096012800b000200bc06c8059005100be01280010016000c023802f00620efc48388e10f6a23ea018c00100160094023802f014e000c0458037006223ec00a88ee806f000c46888c3013a2382017c2cf05860d3401b802e808f0094014403789220b0c2a083c7070a00dc4ee404389aa0f3c1f5403d85a20b0c23f8421017a1134202819908d5009600581d7008e002c000802513d6010c06c82d1058611fc210803d00ba01841b8814908ce13544a5819f079e095403640478016) (q (ReplayFast.packedGroup 4 0x10b401e4009805a00bc061800500560cf44e84001800a00ac0168037000200c4010800900260cf406683b3061900260178037000200c4016801b0b8218ac2e483ad02ee126c002802b000e007c0258521077a010c00782d1003a126415380fb00810006016803702ee00140158023005e030409b85c90b8e0eb449481350026001c0258000800f2574166803c800b00bc002802d008610740058013018627d42e485c7075a24a400480370a4a05dc1df800680130094017802d0016004c00489f50b822474167803f0562030c0068649006100363128a591292084c0148097008100260048013001711bc24d802480130014021801f08e61074016802f0a3e0f04004816f02ee05d401b8031001610f41e980110049002e016864f0ca624a42e5836d0082003401c80288013147c01680c308e6107400c4005800a00bc22b802d00120b04009851f0782030c000803102ea0f5c1544009807600d401e80090049001602a801e8007000c4968024800700c40178025084e000c00980050056009c24682c3076e00b40618046800b00b424682c3000a14ac02083b10029000e0128427091a29341618003005a00dc0b8846f005600bc06080f7020605f4077801f00921e7c1de83790f5d000e001801f005a0084210847f005e002c01b8a4d0312) (ReplayFast.packedGroup 2 0x3008a00940048013000e126c0048013005e0b040168005003e0004052812301760d4c014801d01a613c4021804903be23ac49f84730cde005a000c49b0012004c0008005001600bc015801f077a010c024841d058e11cc006835301aa1eac4b58a01013d00360168033008202241a4834e8017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14583 : (runProg 6 (evenMask 217) (s14583,get4 s14583 0) p14583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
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
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s14583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6026 u4 4) u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1421 91),Z2646,Z3569⟩,⟨⟨(R u91 Z554 91),(R (R Z6804 u4 4) u68 68),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1606,(R u88 Z2889 88),Z3881⟩,⟨⟨Z784,Z7347,Z784,Z784⟩,(R (R Z2169 u98 98) u108 108),(R u57 Z3106 57),Z4448⟩,⟨(R u85 Z1128 85),Z2377,Z3271,Z5022⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6731 u4 4) u68 68) u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1487 85),(R u101 Z2729 101),Z3637⟩,⟨⟨(R Z669 u69 69),(R (R Z6871 u4 4) u68 68),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1813 u100 100),(R u57 Z2929 57),Z4164⟩,⟨Z908,(R u44 Z2230 44),Z3173,Z4532⟩,⟨(R u88 (R u72 Z1239 72) 88),Z2416,Z3293,Z5141⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R (R Z6755 u4 4) u35 35) u68 68),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1527,(R Z2777 u38 38),Z3752⟩,⟨⟨Z685,(R (R Z6913 u52 52) u70 70),Z685,Z685⟩,(R u104 (R u101 Z1933 101) 104),(R u57 Z2950 57),Z4268⟩,⟨(R u91 Z973 91),(R u37 Z2284 37),Z3198,Z4632⟩,⟨Z1344,Z2451,Z3372,Z5798⟩⟩,⟨⟨⟨Z498,(R (R Z6778 u4 4) u68 68),Z498,Z498⟩,(R u27 Z1558 27),Z2839,Z3833⟩,⟨⟨Z726,(R Z7025 u70 70),Z726,Z726⟩,(R u121 Z2096 121),(R u57 (R u27 Z3003 27) 57),Z4356⟩,⟨(R u88 Z1033 88),Z2329,Z3240,Z4696⟩,⟨(R u91 Z1383 91),Z2578,Z3446,(R (R Z5967 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6714 u4 4) u68 68) u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1426 91),Z2680,Z3589⟩,⟨⟨(R Z586 u4 4),(R (R Z6834 u4 4) u68 68),(R Z586 u4 4),(R Z586 u4 4)⟩,(R Z1631 u24 24),(R u104 (R u88 Z2895 88) 104),Z4080⟩,⟨⟨(R Z801 u8 8),(R Z7388 u52 52),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2214,(R u121 Z3132 121),Z4464⟩,⟨(R u88 Z1136 88),Z2381,Z3275,Z5058⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6737 u4 4) u68 68) u71 71),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1502,(R u101 Z2738 101),Z3663⟩,⟨⟨Z673,(R (R Z6876 u4 4) u68 68),Z673,Z673⟩,(R u37 Z1885 37),(R u121 Z2934 121),Z4184⟩,⟨Z927,(R u44 Z2235 44),Z3181,Z4548⟩,⟨(R u88 (R u72 Z1247 72) 88),Z2431,Z3301,Z5177⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6761 u4 4) u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1538,Z2794,Z3780⟩,⟨⟨Z689,(R (R Z6923 u35 35) u70 70),Z689,Z689⟩,(R u37 Z1973 37),(R u57 Z2955 57),Z4288⟩,⟨Z985,(R u37 Z2291 37),Z3202,Z4648⟩,⟨Z1352,(R (R Z2484 u80 80) u108 108),Z3378,Z5819⟩⟩,⟨⟨⟨Z507,(R (R (R Z6787 u4 4) u68 68) u80 80),Z507,Z507⟩,(R u27 Z1565 27),Z2854,Z3858⟩,⟨⟨Z733,(R Z7179 u35 35),Z733,Z733⟩,(R u44 (R u34 Z2119 34) 44),(R u121 (R u91 Z3029 91) 121),Z4376⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z2350 u38 38),Z3258,Z4716⟩,⟨(R u91 Z1388 91),(R Z2590 u98 98),Z3472,(R (R Z5976 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6720 u4 4) u68 68) u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1430 91),Z2691,Z3613⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z6850 u4 4) u35 35) u68 68),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,(R Z1655 u80 80),(R u104 Z2899 104),Z4100⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7791 u35 35) u52 52),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z2221 u108 108),(R u121 Z3142 121),Z4492⟩,⟨(R u88 (R u85 Z1176 85) 88),Z2401,Z3279,Z5065⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z6744 u4 4) u52 52) u68 68) u71 71),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1508,(R u101 (R u85 Z2746 85) 101),Z3718⟩,⟨⟨Z677,(R (R (R Z6880 u4 4) u52 52) u68 68),Z677,Z677⟩,(R u101 Z1892 101),(R u121 Z2942 121),Z4228⟩,⟨Z932,(R u44 Z2239 44),Z3186,Z4600⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2435,Z3309,Z5721⟩⟩,⟨⟨⟨Z459,(R (R Z6765 u4 4) u68 68),Z459,Z459⟩,Z1543,Z2802,Z3816⟩,⟨⟨Z703,(R Z6930 u70 70),Z703,Z703⟩,(R u104 (R u101 Z1987 101) 104),(R u121 Z2975 121),Z4308⟩,⟨(R (R Z1013 u4 4) u52 52),(R u101 Z2310 101),Z3206,Z4664⟩,⟨Z1357,(R u121 Z2529 121),Z3386,Z5870⟩⟩,⟨⟨⟨Z511,(R (R (R Z6791 u4 4) u68 68) u80 80),Z511,Z511⟩,(R u91 Z1585 91),Z2858,Z3862⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z7191 u80 80),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R u44 (R u34 Z2132 34) 44),(R Z3074 u52 52),Z4400⟩,⟨Z1112,Z2358,Z3263,Z4732⟩,⟨(R u27 Z1395 27),Z2594,Z3510,(R (R Z6007 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z6727 u4 4) u52 52) u68 68) u70 70),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1475 85),(R Z2699 u100 100),Z3619⟩,⟨⟨Z647,(R (R (R Z6854 u4 4) u35 35) u68 68),Z647,Z647⟩,(R u36 (R u34 Z1726 34) 36),(R u88 Z2903 88),Z4120⟩,⟨Z896,(R u44 Z2226 44),Z3155,Z4512⟩,⟨(R u88 (R u72 Z1230 72) 88),Z2409,Z3283,Z5070⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6748 u4 4) u68 68),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1515,Z2768,Z3746⟩,⟨⟨Z681,(R Z6901 u70 70),Z681,Z681⟩,(R u101 Z1898 101),Z2946,Z4252⟩,⟨(R u27 Z941 27),(R u44 (R u36 Z2243 36) 44),Z3194,Z4616⟩,⟨Z1307,(R u44 Z2441 44),Z3315,Z5747⟩⟩,⟨⟨⟨Z478,(R (R Z6774 u4 4) u68 68),Z478,Z478⟩,Z1549,Z2811,Z3828⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z6986 u70 70),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,(R u104 (R u72 Z2046 72) 104),(R u121 Z2979 121),Z4328⟩,⟨(R u88 Z1022 88),(R u101 Z2317 101),Z3211,Z4680⟩,⟨(R u91 Z1378 91),(R u34 Z2561 34),Z3417,(R (R (R Z5956 u4 4) u68 68) u70 70)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z6800 u4 4) u68 68),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1592 91),(R (R (R Z2885 u24 24) u40 40) u52 52),Z3873⟩,⟨⟨Z778,(R Z7259 u35 35),Z778,Z778⟩,(R (R Z2164 u98 98) u108 108),Z3100,Z4424⟩,⟨(R u88 (R u85 Z1122 85) 88),Z2371,Z3267,Z4912⟩,⟨(R u27 Z1399 27),Z2630,Z3563,(R (R Z6017 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6210,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1422 91),Z2674,Z3572⟩,⟨⟨(R u91 Z557 91),(R (R Z6805 u4 4) u68 68),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1622,(R u104 Z2891 104),Z3884⟩,⟨⟨Z787,(R Z7364 u35 35),Z787,Z787⟩,Z2170,(R u57 Z3111 57),Z4452⟩,⟨(R u85 Z1130 85),Z2378,Z3272,Z5025⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R Z6732 u4 4) u68 68) u71 71),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,Z1496,(R u101 Z2732 101),Z3639⟩,⟨⟨(R Z670 u69 69),(R (R Z6872 u4 4) u68 68),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1814 u100 100),(R u121 Z2931 121),Z4168⟩,⟨Z918,(R u44 (R u36 Z2231 36) 44),Z3174,Z4536⟩,⟨(R u88 (R u72 Z1241 72) 88),Z2418,Z3294,Z5157⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6758 u4 4) u68 68),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1530,(R Z2778 u38 38),Z3756⟩,⟨⟨Z686,(R Z6915 u70 70),Z686,Z686⟩,(R u104 (R u101 Z1934 101) 104),(R u57 Z2951 57),Z4272⟩,⟨(R u91 Z977 91),(R u37 Z2285 37),Z3199,Z4636⟩,⟨Z1347,(R u104 Z2463 104),Z3373,Z5812⟩⟩,⟨⟨⟨Z501,(R (R (R Z6779 u4 4) u68 68) u80 80),Z501,Z501⟩,(R u27 Z1559 27),Z2841,Z3835⟩,⟨⟨Z728,(R (R Z7027 u52 52) u70 70),Z728,Z728⟩,(R u121 Z2106 121),(R u57 (R u27 Z3012 27) 57),Z4360⟩,⟨(R u85 Z1070 85),Z2339,Z3245,Z4700⟩,⟨(R u91 Z1384 91),Z2580,Z3449,(R (R Z5968 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6715 u4 4) u68 68) u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1427 91),Z2682,Z3593⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z6835 u4 4) u52 52) u68 68),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,(R u88 Z1634 88),Z2896,Z4088⟩,⟨⟨(R Z803 u8 8),(R Z7438 u80 80),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z2217 u108 108),(R u121 Z3136 121),Z4472⟩,⟨Z1148,Z2388,Z3276,Z5061⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z6739 u4 4) u35 35) u68 68) u71 71),Z88,Z88⟩,Z1504,(R u101 Z2740 101),Z3665⟩,⟨⟨Z674,(R (R Z6877 u4 4) u68 68),Z674,Z674⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u121 Z2939 121),Z4188⟩,⟨Z929,(R u44 Z2236 44),Z3182,Z4552⟩,⟨(R u88 Z1249 88),Z2432,Z3302,Z5189⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z6762 u4 4) u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1539,Z2797,Z3784⟩,⟨⟨Z690,(R Z6926 u70 70),Z690,Z690⟩,(R u37 Z1974 37),(R u57 Z2956 57),Z4292⟩,⟨Z989,Z2299,Z3203,Z4652⟩,⟨Z1353,(R u57 Z2490 57),Z3380,Z5824⟩⟩,⟨⟨⟨Z508,(R (R (R Z6788 u4 4) u68 68) u80 80),Z508,Z508⟩,(R u27 Z1566 27),Z2855,Z3859⟩,⟨⟨Z739,Z7182,Z739,Z739⟩,(R u44 (R u34 Z2128 34) 44),(R u121 (R u91 Z3038 91) 121),Z4380⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z2351 u38 38),Z3259,Z4720⟩,⟨(R u91 Z1390 91),(R Z2591 u98 98),Z3491,(R (R (R Z5994 u4 4) u35 35) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z6722 u4 4) u35 35) u68 68) u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1447,(R Z2694 u100 100),Z3614⟩,⟨⟨Z621,(R (R (R Z6851 u4 4) u35 35) u68 68),Z621,Z621⟩,(R u101 (R u65 Z1698 65) 101),(R u88 Z2900 88),Z4108⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7792 u35 35) u52 52),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2222,(R u121 Z3143 121),Z4500⟩,⟨(R u88 (R u85 Z1178 85) 88),Z2404,Z3280,Z5066⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z6745 u4 4) u68 68) u71 71),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1509,Z2753,Z3739⟩,⟨⟨Z678,(R (R Z6881 u4 4) u68 68),Z678,Z678⟩,(R u101 Z1894 101),(R u121 Z2943 121),Z4232⟩,⟨Z933,(R u44 (R u36 Z2240 36) 44),Z3187,Z4604⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u44 Z2436 44),Z3312,Z5723⟩⟩,⟨⟨⟨Z471,(R (R Z6768 u4 4) u68 68),Z471,Z471⟩,Z1545,Z2803,Z3817⟩,⟨⟨Z704,(R (R Z6935 u70 70) u80 80),Z704,Z704⟩,(R u101 Z1995 101),(R u121 Z2976 121),Z4312⟩,⟨(R (R (R Z1014 u4 4) u24 24) u52 52),(R u101 Z2311 101),Z3207,Z4668⟩,⟨(R u27 Z1364 27),Z2541,Z3390,Z5871⟩⟩,⟨⟨⟨Z512,(R (R (R Z6792 u4 4) u68 68) u80 80),Z512,Z512⟩,(R u91 Z1586 91),Z2861,Z3864⟩,⟨⟨(R Z773 u80 80),(R Z7196 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u34 Z2135 34),Z3089,Z4408⟩,⟨Z1113,Z2367,Z3264,Z4904⟩,⟨(R u27 Z1396 27),(R Z2616 u52 52),Z3512,(R (R Z6008 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z6728 u4 4) u68 68) u70 70),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u85 Z1481 85),Z2700,Z3620⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6855 u4 4) u35 35) u68 68),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R u104 (R u88 Z2904 88) 104),Z4124⟩,⟨Z898,(R u44 Z2227 44),Z3158,Z4520⟩,⟨(R u88 Z1232 88),Z2411,Z3284,Z5072⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6749 u4 4) u68 68) u80 80),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1516,Z2771,Z3747⟩,⟨⟨Z682,(R (R Z6902 u70 70) u80 80),Z682,Z682⟩,(R u101 Z1899 101),(R u57 Z2947 57),Z4256⟩,⟨(R u27 Z945 27),Z2276,Z3195,Z4620⟩,⟨Z1324,(R u44 Z2442 44),Z3337,Z5748⟩⟩,⟨⟨⟨Z481,(R (R (R Z6775 u4 4) u52 52) u68 68),Z481,Z481⟩,Z1550,Z2813,Z3829⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z7003 u35 35) u70 70),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,(R u104 (R u72 Z2057 72) 104),(R u121 Z2980 121),Z4336⟩,⟨(R u88 Z1026 88),(R u101 Z2320 101),Z3219,Z4684⟩,⟨(R u91 Z1379 91),(R Z2563 u52 52),Z3420,(R (R (R Z5960 u4 4) u68 68) u71 71)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z6801 u4 4) u68 68),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1596 91),Z2886,Z3874⟩,⟨⟨Z780,Z7281,Z780,Z780⟩,(R (R Z2165 u98 98) u108 108),(R Z3101 u108 108),Z4428⟩,⟨(R u88 (R u85 Z1123 85) 88),Z2373,Z3268,Z4914⟩,⟨(R u27 Z1400 27),Z2641,Z3564,(R (R Z6018 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6588 u35 35) u52 52),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1423 91),Z2675,Z3575⟩,⟨⟨(R u91 Z558 91),(R (R (R Z6830 u4 4) u35 35) u68 68),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1627 u24 24),(R u88 Z2892 88),Z4052⟩,⟨⟨Z789,Z7383,Z789,Z789⟩,(R Z2196 u35 35),(R u57 Z3112 57),Z4456⟩,⟨(R u88 Z1132 88),Z2379,Z3273,Z5043⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R (R Z6733 u4 4) u68 68) u71 71) u80 80),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,Z1500,(R u101 Z2734 101),Z3641⟩,⟨⟨Z671,(R (R (R Z6874 u4 4) u52 52) u68 68),Z671,Z671⟩,Z1817,(R u121 Z2932 121),Z4176⟩,⟨Z922,(R u44 (R u36 Z2232 36) 44),Z3178,Z4540⟩,⟨(R u88 (R u72 Z1243 72) 88),Z2429,Z3296,Z5165⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z6759 u4 4) u68 68),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1534,Z2790,Z3763⟩,⟨⟨Z687,(R (R Z6917 u70 70) u80 80),Z687,Z687⟩,(R u101 Z1939 101),(R u57 Z2952 57),Z4280⟩,⟨(R u91 Z979 91),(R u37 Z2287 37),Z3200,Z4640⟩,⟨Z1350,(R u104 Z2469 104),Z3375,Z5813⟩⟩,⟨⟨⟨Z504,(R (R (R Z6782 u4 4) u68 68) u80 80),Z504,Z504⟩,(R u27 Z1560 27),Z2850,Z3840⟩,⟨⟨Z729,(R (R Z7033 u52 52) u70 70),Z729,Z729⟩,Z2112,(R u57 (R u27 Z3014 27) 57),Z4364⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2345,Z3246,Z4704⟩,⟨(R u91 Z1385 91),Z2585,Z3456,(R (R (R Z5972 u4 4) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z6716 u4 4) u68 68) u70 70) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1428 91),Z2684,Z3595⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6836 u4 4) u68 68),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u88 Z1641 88),(R u104 Z2897 104),Z4092⟩,⟨⟨(R u1 Z840 1),(R Z7513 u35 35),(R u1 Z840 1),(R u1 Z840 1)⟩,(R Z2219 u108 108),(R u121 Z3137 121),Z4480⟩,⟨(R (R Z1170 u21 21) u24 24),Z2389,Z3277,Z5062⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1505,(R u101 (R u85 Z2742 85) 101),Z3666⟩,⟨⟨Z675,(R (R (R Z6878 u4 4) u52 52) u68 68),Z675,Z675⟩,(R u101 Z1890 101),(R u121 Z2940 121),Z4220⟩,⟨Z930,(R u44 (R u36 Z2237 36) 44),Z3183,Z4592⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2433,Z3303,Z5490⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z6763 u4 4) u68 68),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1541,Z2800,Z3792⟩,⟨⟨Z691,(R Z6927 u70 70),Z691,Z691⟩,(R u104 (R u101 Z1985 101) 104),(R u121 Z2973 121),Z4300⟩,⟨(R (R Z1011 u24 24) u52 52),(R u101 Z2304 101),Z3204,Z4656⟩,⟨Z1355,(R Z2511 u33 33),Z3382,Z5857⟩⟩,⟨⟨⟨Z509,(R (R (R (R Z6789 u4 4) u52 52) u68 68) u80 80),Z509,Z509⟩,(R u27 Z1571 27),Z2856,Z3860⟩,⟨⟨Z766,Z7183,Z766,Z766⟩,(R u44 Z2130 44),(R u121 (R u91 Z3040 91) 121),Z4388⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z2353 u38 38),Z3260,Z4724⟩,⟨(R u91 Z1392 91),(R Z2592 u98 98),Z3495,(R (R Z6005 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6725 u4 4) u68 68) u70 70),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1469 u21 21),(R Z2696 u100 100),Z3615⟩,⟨⟨Z640,(R (R (R (R Z6852 u4 4) u35 35) u52 52) u68 68),Z640,Z640⟩,(R u101 (R u65 Z1703 65) 101),(R u104 (R u88 Z2901 88) 104),Z4112⟩,⟨⟨Z883,(R Z7794 u35 35),Z883,Z883⟩,(R u44 Z2224 44),(R u121 Z3144 121),Z4504⟩,⟨(R u88 Z1181 88),Z2406,Z3281,Z5067⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z6746 u4 4) u68 68) u71 71),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1511,Z2764,Z3742⟩,⟨⟨Z679,(R (R Z6882 u4 4) u68 68),Z679,Z679⟩,(R u101 Z1895 101),(R u121 Z2944 121),Z4240⟩,⟨Z935,(R u44 (R u36 Z2241 36) 44),Z3188,Z4608⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2438,Z3313,Z5724⟩⟩,⟨⟨⟨Z472,(R (R (R Z6770 u4 4) u35 35) u68 68),Z472,Z472⟩,Z1547,Z2805,Z3823⟩,⟨⟨Z707,(R (R Z6940 u70 70) u80 80),Z707,Z707⟩,(R u101 Z1996 101),(R u121 Z2977 121),Z4320⟩,⟨(R (R (R Z1015 u4 4) u24 24) u52 52),(R u101 Z2313 101),Z3208,Z4672⟩,⟨(R u27 Z1371 27),(R u34 Z2551 34),Z3413,Z5872⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z6795 u4 4) u68 68),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1590 91),(R (R Z2883 u24 24) u40 40),Z3866⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z7197 u80 80),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,Z2150,Z3093,Z4412⟩,⟨Z1114,Z2368,Z3265,Z4906⟩,⟨(R u27 Z1397 27),(R (R Z2618 u35 35) u52 52),Z3515,(R (R (R Z6014 u4 4) u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z6729 u4 4) u68 68) u70 70),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1482 85),(R u37 Z2703 37),Z3632⟩,⟨⟨(R Z666 u69 69),(R (R Z6869 u4 4) u68 68),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1811,(R u104 (R u88 Z2905 88) 104),Z4140⟩,⟨Z901,(R u44 (R u36 Z2228 36) 44),Z3170,Z4524⟩,⟨(R u88 (R u72 Z1233 72) 88),Z2414,Z3291,Z5093⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6750 u4 4) u68 68),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1518,(R Z2774 u38 38),Z3749⟩,⟨⟨Z683,(R Z6906 u70 70),Z683,Z683⟩,(R u101 Z1901 101),(R u57 Z2948 57),Z4260⟩,⟨(R u27 Z954 27),(R u37 Z2278 37),Z3196,Z4624⟩,⟨Z1329,Z2445,Z3339,Z5750⟩⟩,⟨⟨⟨Z482,(R (R Z6776 u4 4) u68 68),Z482,Z482⟩,Z1551,Z2815,Z3830⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z7004 u35 35) u70 70),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,(R u104 (R Z2058 u100 100) 104),(R u121 Z2981 121),Z4344⟩,⟨(R u88 Z1028 88),(R u101 Z2322 101),Z3233,Z4688⟩,⟨(R u91 Z1380 91),Z2568,Z3437,(R (R Z5965 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R (R Z6802 u4 4) u52 52) u68 68),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1597 91),Z2887,Z3875⟩,⟨⟨Z781,(R Z7296 u80 80),Z781,Z781⟩,(R (R Z2167 u98 98) u108 108),(R Z3103 u108 108),Z4436⟩,⟨(R u88 (R u85 Z1125 85) 88),Z2374,Z3269,Z4957⟩,⟨(R u27 Z1401 27),Z2642,Z3566,(R (R Z6019 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z6713 u4 4) u68 68) u70 70) u71 71),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1424 91),Z2678,Z3579⟩,⟨⟨(R u44 Z578 44),(R (R Z6833 u4 4) u68 68),(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1628 u24 24),(R u88 Z2894 88),Z4072⟩,⟨⟨(R Z799 u8 8),Z7386,(R Z799 u8 8),(R Z799 u8 8)⟩,Z2207,(R u57 Z3118 57),Z4460⟩,⟨(R u88 Z1134 88),Z2380,Z3274,Z5053⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,Z1501,(R u101 (R u85 Z2736 85) 101),Z3661⟩,⟨⟨Z672,(R (R Z6875 u4 4) u68 68),Z672,Z672⟩,(R u37 Z1880 37),(R u121 Z2933 121),Z4180⟩,⟨Z924,(R u44 (R u36 Z2234 36) 44),Z3180,Z4544⟩,⟨(R u88 (R u72 Z1244 72) 88),Z2430,Z3300,Z5171⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z6760 u4 4) u52 52) u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1537,Z2792,Z3769⟩,⟨⟨Z688,(R Z6921 u70 70),Z688,Z688⟩,(R u37 Z1972 37),(R u57 Z2953 57),Z4284⟩,⟨(R u91 Z980 91),(R u37 Z2290 37),Z3201,Z4644⟩,⟨Z1351,(R u104 Z2475 104),Z3376,Z5816⟩⟩,⟨⟨⟨Z506,(R (R (R (R Z6784 u4 4) u35 35) u68 68) u80 80),Z506,Z506⟩,(R u27 Z1564 27),Z2853,Z3854⟩,⟨⟨Z732,(R Z7173 u80 80),Z732,Z732⟩,Z2117,(R u57 (R u27 Z3015 27) 57),Z4372⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2348,Z3257,Z4712⟩,⟨(R u91 Z1387 91),(R Z2588 u98 98),Z3470,(R (R Z5974 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6717 u4 4) u68 68) u70 70),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1429 91),Z2688,Z3604⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z6837 u4 4) u68 68),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,(R u88 Z1647 88),(R u88 Z2898 88),Z4096⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7788 u35 35),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z2220 u108 108),(R u121 Z3138 121),Z4488⟩,⟨(R u88 (R u85 Z1175 85) 88),Z2392,Z3278,Z5064⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6743 u4 4) u68 68) u71 71),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1507,(R u101 (R u85 Z2745 85) 101),Z3670⟩,⟨⟨Z676,(R (R (R Z6879 u4 4) u52 52) u68 68),Z676,Z676⟩,(R u101 Z1891 101),(R u121 Z2941 121),Z4224⟩,⟨Z931,(R u44 (R u36 Z2238 36) 44),Z3184,Z4596⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2434,Z3306,Z5493⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1542,Z2801,Z3814⟩,⟨⟨Z694,(R (R Z6928 u52 52) u70 70),Z694,Z694⟩,(R u104 (R u101 Z1986 101) 104),(R u121 Z2974 121),Z4304⟩,⟨(R (R (R Z1012 u4 4) u24 24) u52 52),(R u101 Z2307 101),Z3205,Z4660⟩,⟨Z1356,(R u121 Z2516 121),Z3384,Z5869⟩⟩,⟨⟨⟨Z510,(R (R (R Z6790 u4 4) u68 68) u80 80),Z510,Z510⟩,(R u91 Z1580 91),Z2857,Z3861⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z7186,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,(R u44 (R u34 Z2131 34) 44),(R u121 (R u91 Z3041 91) 121),Z4396⟩,⟨Z1095,(R Z2355 u38 38),Z3262,Z4728⟩,⟨(R u91 Z1393 91),(R Z2593 u98 98),Z3508,(R (R Z6006 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6726 u4 4) u68 68) u70 70),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1470,(R Z2698 u100 100),Z3616⟩,⟨⟨Z643,(R (R (R Z6853 u4 4) u35 35) u68 68),Z643,Z643⟩,(R u101 (R u65 Z1704 65) 101),(R u104 Z2902 104),Z4116⟩,⟨Z894,(R u44 (R u36 Z2225 36) 44),(R u121 Z3150 121),Z4508⟩,⟨(R u88 Z1183 88),Z2407,Z3282,Z5069⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z6747 u4 4) u68 68) u71 71),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1513,Z2766,Z3745⟩,⟨⟨Z680,(R (R Z6883 u4 4) u68 68),Z680,Z680⟩,(R u101 Z1896 101),(R u121 Z2945 121),Z4244⟩,⟨Z936,(R u44 Z2242 44),Z3193,Z4612⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2439,Z3314,Z5731⟩⟩,⟨⟨⟨Z475,(R (R Z6773 u4 4) u68 68),Z475,Z475⟩,Z1548,Z2806,Z3826⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R (R Z6942 u52 52) u70 70) u80 80),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,(R u101 Z1998 101),(R u121 Z2978 121),Z4324⟩,⟨(R u88 Z1016 88),(R u101 Z2316 101),Z3210,Z4676⟩,⟨(R u27 Z1377 27),(R u34 Z2560 34),Z3415,(R (R (R Z5954 u4 4) u68 68) u70 70)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R (R Z6797 u4 4) u35 35) u68 68),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1591 91),(R (R (R Z2884 u24 24) u40 40) u52 52),Z3868⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z7242,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,Z2162,Z3096,Z4416⟩,⟨Z1115,Z2369,Z3266,Z4910⟩,⟨(R u27 Z1398 27),Z2626,Z3536,(R (R (R Z6016 u4 4) u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z6730 u4 4) u68 68) u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1483,(R u37 Z2714 37),Z3635⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6870 u4 4) u52 52) u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1812 u100 100),(R u57 Z2915 57),Z4156⟩,⟨Z906,(R u44 Z2229 44),Z3172,Z4528⟩,⟨(R u88 (R u72 Z1235 72) 88),Z2415,Z3292,Z5101⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6753 u4 4) u68 68),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1526,(R Z2776 u38 38),Z3750⟩,⟨⟨Z684,(R Z6911 u70 70),Z684,Z684⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z2949 57),Z4264⟩,⟨(R u91 Z971 91),(R u37 Z2281 37),Z3197,Z4628⟩,⟨Z1330,(R u44 Z2448 44),Z3341,Z5751⟩⟩,⟨⟨⟨Z485,(R (R Z6777 u4 4) u68 68),Z485,Z485⟩,(R u27 Z1554 27),Z2837,Z3832⟩,⟨⟨Z724,(R (R (R Z7005 u35 35) u52 52) u70 70),Z724,Z724⟩,(R u121 Z2093 121),(R u121 Z2982 121),Z4348⟩,⟨Z1030,Z2325,Z3239,Z4692⟩,⟨(R u91 Z1381 91),Z2574,Z3441,(R (R Z5966 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u91 Z550 91),(R (R Z6803 u4 4) u68 68),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1598 91),(R u104 Z2888 104),Z3880⟩,⟨⟨Z783,(R Z7301 u80 80),Z783,Z783⟩,(R Z2168 u98 98),Z3105,Z4444⟩,⟨(R u85 Z1126 85),Z2376,Z3270,Z5005⟩,⟨(R u27 Z1403 27),Z2644,Z3568,(R (R Z6020 u4 4) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14583 ok14583)
