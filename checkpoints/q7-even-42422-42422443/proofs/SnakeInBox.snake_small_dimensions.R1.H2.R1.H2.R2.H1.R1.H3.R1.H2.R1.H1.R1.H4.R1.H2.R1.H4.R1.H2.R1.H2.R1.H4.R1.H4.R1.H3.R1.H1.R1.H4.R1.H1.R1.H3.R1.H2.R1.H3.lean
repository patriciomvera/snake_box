import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s27626 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 7315365933) (lf 7084387492795500675124) (lf 7315365933) (lf 7315365933)) (node (lf 1826959) (lf 127552879132714) (lf 1826959) (lf 1826959)) (node (lf 70926084186217) (lf 1153052360450244718) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339626131) (lf 8264852999531353325596) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 9372062992111659581512) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 990879888884596756) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139654890217658)) (node (node (lf 121506840682651) (lf 954848890426392604) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 114361222987796) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9445746397716005126304) (lf 114361827065916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926084087873)) (node (node (lf 99517413499043) (lf 8265096200508301541416) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197630113) (lf 127557308932200) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 990899681972944964) (lf 66527500754985) (lf 66527500754985)) (lf 3457325))) (node (node (node (lf 107763146588293) (lf 3506547) (lf 107763146588293) (lf 107763146588293)) (node (lf 131403519221927) (lf 9150485882748046737466) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804051) (lf 114361826918460) (lf 14832804051) (lf 14832804051)) (lf 2056403)) (node (node (lf 5838725143) (lf 9297915703657241051164) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 9150621013826612281444) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 8191246162823429537812) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180221)) (node (node (lf 88521357615255) (lf 9150611967044938924060) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 13959954483) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 1044957170078908510) (lf 64328745918533) (lf 64328745918533)) (lf 1157563659344150720)) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 11953940565911115702338) (lf 882786900355088404) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136904835916005) (lf 8560172059089269456956) (lf 136904835916005) (lf 136904835916005)) (lf 3350935))) (node (node (node (lf 368669) (lf 3506557) (lf 368669) (lf 368669)) (node (lf 1466419) (lf 1008911877164236864) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 999907978457628742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114405)) (node (node (lf 10805780629) (lf 7822203199355556839452) (lf 10805780629) (lf 10805780629)) (node (lf 34638576050203) (lf 140754065293363) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 936838892781600794) (lf 53332690034775) (lf 53332690034775)) (lf 70927023726687)) (node (node (lf 8191210140627843072142) (lf 9297933719155262193694) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 1071946878650048548) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 1071971071530221604) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 7046766629) (lf 900814490990870572) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1071941383239876634) (lf 4899528773) (lf 4899528773)) (node (lf 59930565189677) (lf 990906280384888900) (lf 59930565189677) (lf 59930565189677)) (lf 3342663))) (node (node (node (lf 10403111059) (lf 1135030259721961539) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 8412679177889687191624) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430052505) (lf 1044957168870948958) (lf 14430052505) (lf 14430052505)) (lf 13872528070710259515496)) (node (node (lf 102265185861787) (lf 8412553052910864777244) (lf 102265185861787) (lf 102265185861787)) (node (lf 33539064504365) (lf 13960110222) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 8191345245313766752282) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 2885984291) (lf 8486276985408123666472) (lf 2885984291) (lf 2885984291)) (node (lf 1441222253865320504) (lf 1044938474622779443) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 131407277777063) (lf 120960238452778) (lf 131407277777063) (lf 131407277777063)) (lf 3326235)) (node (node (lf 58827831877675) (lf 9371954890327439704108) (lf 58827831877675) (lf 58827831877675)) (node (lf 876635) (lf 882795696448110628) (lf 876635) (lf 876635)) (node (lf 138554371768492) (lf 1153035867104739398) (lf 138554371768492) (lf 138554371768492)) (lf 3195229)))) (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (node (lf 130304812916909) (lf 9371783757939645825076) (lf 130304812916909) (lf 130304812916909)) (node (lf 15034097864) (lf 103365905334332) (lf 15034097864) (lf 15034097864)) (lf 958563)) (node (node (lf 117110136316053) (lf 9297870667660967264284) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 1135023662652325972) (lf 2023615) (lf 2023615)) (node (lf 6376087635) (lf 990888684977618964) (lf 6376087635) (lf 6376087635)) (lf 70926889492573)) (node (node (lf 103914654638229) (lf 8265105201110486532124) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 114361223036954) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 114362363936836) (lf 15504007331) (lf 15504007331)) (lf 141304359002305)) (node (node (lf 99517145063557) (lf 1008898683024703528) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933595480224) (lf 130855843250227) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129454227497) (lf 120960239140956) (lf 62129454227497) (lf 62129454227497)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 9371954898024021098554) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 117112149942421) (lf 1071960074937548860) (lf 117112149942421) (lf 117112149942421)) (lf 9224480056518695862450)) (node (node (lf 14429659287) (lf 6862963500321660567580) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 1117019159479058534) (lf 12953526441) (lf 12953526441)) (node (lf 105180088500219139439820828) (lf 1062963871201722388) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224653501)) (node (node (lf 88521357582479) (lf 9150620974244193681436) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 135804451291228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425541) (lf 846766893926006820) (lf 128108474425541) (lf 128108474425541)) (lf 3260675)) (node (node (lf 11745435815) (lf 7084387488397454164012) (lf 11745435815) (lf 11745435815)) (node (lf 125357748953220) (lf 1044916486940721172) (lf 125357748953220) (lf 125357748953220)) (node (lf 1117020816129425576) (lf 999913479102775356) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3547567))) (node (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 417811) (lf 1026926275673751616) (lf 417811) (lf 417811)) (node (lf 14430134423) (lf 1153030365788504134) (lf 14430134423) (lf 14430134423)) (lf 16980549813)) (node (node (lf 32437539397651) (lf 783712104586002460) (lf 32437539397651) (lf 32437539397651)) (node (lf 138001394393243) (lf 12013797518) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909938719) (lf 936852086921330714) (lf 52232909938719) (lf 52232909938719)) (lf 141304358985919)) (node (node (lf 106113677910169) (lf 8412616104405159706654) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 13959618602) (lf 12953575583) (lf 12953575583)) (node (lf 8707908163813707907236) (lf 103365904662570) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293453)) (node (node (lf 128104984289447) (lf 8265096202707324796972) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399367) (lf 103364831592508) (lf 14027399367) (lf 14027399367)) (node (lf 68726792429613) (lf 1071971073677705284) (lf 68726792429613) (lf 68726792429613)) (lf 3260747))) (node (node (node (lf 1220629) (lf 6641584554839210524696) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9150593976835685220424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 1062977064938602600) (lf 15101239449) (lf 15101239449)) (lf 13872528070710259417144)) (node (node (lf 1946378261) (lf 9371783744745506291740) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 122057804333150) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321377) (lf 882795697656070180) (lf 15101321377) (lf 15101321377)) (lf 70927023808577)) (node (node (lf 15235063971) (lf 7895990182247599030312) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 1112510067393658948) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076843046387410583718) (lf 130855843250218) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)) (node (node (lf 10994736881380184383522) (lf 9298185928430976794668) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 630853) (lf 999889286759956516) (lf 630853) (lf 630853)) (node (lf 69826572574827) (lf 1062970472298020956) (lf 69826572574827) (lf 69826572574827)) (lf 3342685)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 129754989961380) (lf 9371846808334429126708) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430134419) (lf 120958091378780) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 7822122132367603810436) (lf 6862945485923151052828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 9371972933313251541088) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 8117414150532183326740) (lf 8255135771) (lf 8255135771)) (lf 68726792364093)) (node (node (lf 846764701413228692) (lf 8412724189696705167388) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100906021037) (lf 90170691313700) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139264549) (lf 120960239009884) (lf 57731139264549) (lf 57731139264549)) (lf 141304224751809)) (node (node (lf 125906229502117) (lf 8486529186987256873000) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 140754065948800) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 130855843790958) (lf 66528037642313) (lf 66528037642313)) (lf 3424567))) (node (node (node (lf 335879) (lf 3506553) (lf 335879) (lf 335879)) (node (lf 106114751783081) (lf 9298194943326812946490) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416773) (lf 990899679691243588) (lf 16443416773) (lf 16443416773)) (lf 8121131093)) (node (node (lf 14429642887) (lf 7895981168451274506268) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 1144052852273938544) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8781650059574266019860) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965)) (node (node (lf 122608365609119) (lf 9298275991627431346204) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 129754385875052) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1062946280089419812) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 15503515811) (lf 8412553061706957799468) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 87971266150426) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 1153035866433650748) (lf 7449976939) (lf 7449976939)) (lf 3260741))) (node (node (node (lf 1543675923) (lf 774704902311346204) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9298276011418640646208) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 129756331884652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 10404224882845128286226) (lf 6862999529118679597084) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 12013649962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 8560172040397571784730) (lf 17114603743) (lf 17114603743)) (lf 9445881521099734106334)) (node (node (lf 123708011454617) (lf 9298122870339612098590) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 13960110256) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 120958090969130) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 128105521225897) (lf 8265105209906579554348) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012101) (lf 120957017636956) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630434348) (lf 9445723865418042146884) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391829))) (node (node (node (lf 46731190542357) (lf 9371756720948718764056) (lf 46731190542357) (lf 46731190542357)) (node (lf 516135) (lf 9150611991234194735176) (lf 516135) (lf 516135)) (node (lf 15101141145) (lf 1153051256509431916) (lf 15101141145) (lf 15101141145)) (lf 9445854497302812360888)) (node (node (lf 6241361947) (lf 8412616103305648078876) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 135805256450152) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 11812470826) (lf 15101304993) (lf 15101304993)) (lf 70926889590897)) (node (node (lf 55528894308389) (lf 9297996775047603634216) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 114362497818694) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454243941) (lf 1044957166320730154) (lf 62129454243941) (lf 62129454243941)) (lf 3326245)) (node (node (lf 3020251173) (lf 1135001672419770412) (lf 3020251173) (lf 3020251173)) (node (lf 1712327) (lf 1153011674090831908) (lf 1712327) (lf 1712327)) (node (lf 13503584177088541573222) (lf 1062971571809648734) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3318163)))) (node (node (node (node (lf 89070240841860) (lf 3359091) (lf 89070240841860) (lf 89070240841860)) (node (lf 61027123585067) (lf 1144013269855240244) (lf 61027123585067) (lf 61027123585067)) (node (lf 46734814781461) (lf 130853696028782) (lf 46734814781461) (lf 46734814781461)) (lf 2056439)) (node (node (lf 7822230220957885309060) (lf 8412471988117571960860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 9298276029010826690656) (lf 4362543129) (lf 4362543129)) (node (lf 53332555816989) (lf 8191237155624174780436) (lf 53332555816989) (lf 53332555816989)) (lf 141304224768237)) (node (node (lf 52228882915351) (lf 9298167905236374257692) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 16577331360) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 130855843659886) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124410560)) (node (node (lf 8412490009117514285188) (lf 9150620980841263448104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 87970863497236) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205487820872) (lf 1062970470150537308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440955))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 97318457409704) (lf 7822320312737077985344) (lf 97318457409704) (lf 97318457409704)) (node (lf 9003002017000365523092) (lf 1071964472984059972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566517)) (node (node (lf 1261038683667218452) (lf 9150359765465805717532) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 34638710399019) (lf 135802302988339) (lf 34638710399019) (lf 34638710399019)) (node (lf 1135030266232471708) (lf 114359947968538) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513899808129212)) (node (node (lf 122606218043535) (lf 7379472335485979164702) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 90163376373796) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644037) (lf 990906278237405220) (lf 134705812644037) (lf 134705812644037)) (lf 3178761)) (node (node (lf 8486285992611741450374) (lf 7896107278036934131756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 114359545217050) (lf 15503909063) (lf 15503909063)) (node (lf 7449960491) (lf 936857587298123844) (lf 7449960491) (lf 7449960491)) (lf 3211591))) (node (node (node (lf 5570256915) (lf 1008900880973979692) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 8486457146985404858440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255881) (lf 1044956069359321180) (lf 15101255881) (lf 15101255881)) (lf 2089207)) (node (node (lf 102815008792731) (lf 7084387479601361141788) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 107764153172036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1044949473094860826) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 1008911880453079196) (lf 9298275992726942973982) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 114361827221564) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 1044938474622779434) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195163)) (node (node (lf 1044936280432255142) (lf 8412724198492798189612) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 745549) (lf 130852622286958) (lf 745549) (lf 745549)) (node (lf 16913375460) (lf 999913479773864006) (lf 16913375460) (lf 16913375460)) (lf 3424599))) (node (node (node (lf 10182981046451145187346) (lf 9372080980121890029592) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515687) (lf 9371981927318366765128) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 936833394820726804) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8523833403)) (node (node (lf 51131384569877) (lf 9298059818845317169180) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 130853897355374) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821457) (lf 127554087092266) (lf 17248821457) (lf 17248821457)) (lf 70926889525313)) (node (node (lf 10773348927599370608674) (lf 8486403086197690269736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197728417) (lf 135804451684444) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642343) (lf 114361827196988) (lf 66528037642343) (lf 66528037642343)) (lf 3244331)) (node (node (lf 7315234859) (lf 9297996778346138517550) (lf 7315234859) (lf 7315234859)) (node (lf 1827015) (lf 108861181181994) (lf 1827015) (lf 1827015)) (node (lf 17114718383) (lf 1071984268622545000) (lf 17114718383) (lf 17114718383)) (lf 3359079))))) (node (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 11068532865973856059428) (lf 8486340042399976734772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1958031) (lf 129751902421034) (lf 1958031) (lf 1958031)) (node (lf 13577380161132323242088) (lf 9445777921807710224476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117110136283283) (lf 8412426952121298173980) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466519) (lf 9372081006510169096264) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 936838892378947604) (lf 6376104027) (lf 6376104027)) (lf 2072701)) (node (node (lf 103914386186389) (lf 9150539909450900865052) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714816837451367415836) (lf 135803645886484) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913040483) (lf 990895282852692028) (lf 6913040483) (lf 6913040483)) (lf 116061638510497148659695712)) (node (node (lf 125906229436579) (lf 9298113868637915480104) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 135805256990824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273269289) (lf 1044942877501489220) (lf 57731273269289) (lf 57731273269289)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 9298059835337991585850) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 999902480899489852) (lf 14295916741) (lf 14295916741)) (lf 2056371)) (node (node (lf 10268893331) (lf 9371702679952213475356) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 1117018059967430756) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 990906277163663380) (lf 68725987057693) (lf 68725987057693)) (lf 139105067049149)) (node (node (lf 88521357615247) (lf 9298185919634883772444) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971869) (lf 13960110240) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 1153043561135997022) (lf 59930162274341) (lf 59930162274341)) (lf 3162371)) (node (node (lf 3154452519) (lf 8264925065921484406828) (lf 3154452519) (lf 3154452519)) (node (lf 125908377182341) (lf 891794099609845780) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 9445615774628938547260) (lf 128108608659657) (lf 128108608659657)) (lf 3375425))) (node (node (node (lf 630829) (lf 3359103) (lf 630829) (lf 630829)) (node (lf 434227) (lf 9150593972437638709312) (lf 434227) (lf 434227)) (node (lf 12618104422856248573974) (lf 1044943974731415622) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114357)) (node (node (lf 12416458905) (lf 7895990175650529263644) (lf 12416458905) (lf 12416458905)) (node (lf 67623924883483) (lf 81373390331924) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825498701911) (lf 114359544397850) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966)) (node (node (lf 8191210140077751713934) (lf 9371720695450234617886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 103366105989162) (lf 8523341855) (lf 8523341855)) (node (lf 130307497435301) (lf 1153035864823037988) (lf 130307497435301) (lf 130307497435301)) (lf 3195149)) (node (node (lf 10920940896786378440740) (lf 9150485875051465343020) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047028807) (lf 90170692059172) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478765) (lf 999913479639646276) (lf 68726792478765) (lf 68726792478765)) (lf 3162443))) (node (node (node (lf 14161207443) (lf 1144037459110920259) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 9371909869724328706120) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868569) (lf 1062971567380463710) (lf 16711868569) (lf 16711868569)) (lf 113643749955258445950943288)) (node (node (lf 102265051635858) (lf 837755300114546716) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064504349) (lf 13959807095) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 8707854079378573721626) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841345)) (node (node (lf 2886000675) (lf 774711502401011752) (lf 2886000675) (lf 2886000675)) (node (lf 1441222253865304120) (lf 1112516663926652988) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 128108608413863) (lf 122059750096938) (lf 128108608413863) (lf 128108608413863)) (lf 3408159)) (node (node (lf 10994520702001000833058) (lf 8486529189186280128556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1486246157188956226) (lf 891802895702868004) (lf 1486246157188956226) (lf 1486246157188956226)) (node (lf 138554371768492) (lf 9445777909713082318918) (lf 138554371768492) (lf 138554371768492)) (lf 3244381)))) (node (node (node (node (lf 1161964990027153414) (lf 3162479) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 130304812884133) (lf 864790092018352180) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 107763951845444) (lf 5839167571) (lf 5839167571)) (lf 1007699)) (node (node (lf 117110136348821) (lf 9371657643955939688476) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 1117010363386036310) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 1044931880506163220) (lf 8255168603) (lf 8255168603)) (lf 70926889492541)) (node (node (lf 121506840682645) (lf 9150548916650155622428) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399665325) (lf 135803645935642) (lf 103916399665325) (lf 103916399665325)) (node (lf 126459139874978) (lf 1044942876427747396) (lf 126459139874978) (lf 126459139874978)) (lf 141304358969537)) (node (node (lf 125906229469349) (lf 9150593959243499175976) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933327044768) (lf 130855843815534) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738633) (lf 122059750768734) (lf 66527500738633) (lf 66527500738633)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410574) (lf 9150611983537613340730) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 1153024868230365244) (lf 14832804037) (lf 14832804037)) (lf 2007157)) (node (node (lf 10671546515) (lf 7084324429206577840156) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1144040757645934694) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726917660) (lf 1071971070456479764) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224522429)) (node (node (lf 122606352326807) (lf 1116978477548830748) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401632412) (lf 135804585508958) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474425509) (lf 114360215486500) (lf 128108474425509) (lf 128108474425509)) (lf 3293443)) (node (node (lf 11342766215) (lf 7379535393577343860780) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276696404100) (lf 1062930885450235924) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1049465172316979368) (lf 1044949475376562236) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178821))) (node (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 1482931) (lf 1116998268758130752) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 120960238862428) (lf 14967038151) (lf 14967038151)) (lf 16443547829)) (node (node (lf 50031738724379) (lf 9150368772665060474908) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610971) (lf 90169483354148) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 8117414153830718210074) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887615)) (node (node (lf 123705863954585) (lf 900806794409476126) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 16577593386) (lf 17114341567) (lf 17114341567)) (node (lf 9003056068993060733092) (lf 107763951239210) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326221)) (node (node (lf 101716705222821) (lf 8412670155297269645356) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638012103) (lf 107762878103620) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623630630988) (lf 1153035866970521668) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293515))) (node (node (node (lf 46730922074131) (lf 9297933715856727310360) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 9371954905720602493000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 1071984264193359976) (lf 16711852233) (lf 16711852233)) (lf 17249018089)) (node (node (lf 33537051025429) (lf 7822320292945868685340) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 135804585361502) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 114360216453156) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743073)) (node (node (lf 1017911383462019235) (lf 8264925063722461151272) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691323553) (lf 1112518863486812228) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 140751448047658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 10994736881380318601250) (lf 1035922479812231212) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7315628109) (lf 1044925283033743396) (lf 7315628109) (lf 7315628109)) (node (lf 69826572574823) (lf 1071977671552778332) (lf 69826572574823) (lf 69826572574823)) (lf 3162463)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 1062952877965025444) (lf 1008905280094470196) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 117661972979858) (lf 122057603006558) (lf 117661972979858) (lf 117661972979858)) (lf 2007267)) (node (node (lf 7822230220957885309074) (lf 7379454319987958022172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 1117015860944175200) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8707709960891962720276) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 990895282651873428) (lf 8486511165991677591580) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100906021021) (lf 135800693194788) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520133) (lf 122059750637662) (lf 59930162520133) (lf 59930162520133)) (lf 141304224555201)) (node (node (lf 125906229436549) (lf 1026913081534218280) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 1112516666074136668) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 140751448440960) (lf 66528037642281) (lf 66528037642281)) (lf 3522871))) (node (node (node (lf 598023) (lf 3539321) (lf 598023) (lf 598023)) (node (lf 106114751766697) (lf 1144016568390123578) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 999906878946000964) (lf 14295802005) (lf 14295802005)) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 8264916049926136627228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 9445777882225291624468) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053)) (node (node (lf 87421577519247) (lf 9372062967922403770396) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 135805525033068) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 936852087592419364) (lf 134706081112293) (lf 134706081112293)) (lf 3514795)) (node (node (lf 11745419399) (lf 837764096207568940) (lf 11745419399) (lf 11745419399)) (node (lf 12027664485213765386246) (lf 96767359172634) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315742763) (lf 8560280145480326545468) (lf 7315742763) (lf 7315742763)) (lf 3293509))) (node (node (node (lf 1812111379) (lf 1144000075715338268) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 9372062987713613070400) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 130855843512430) (lf 15101255893) (lf 15101255893)) (lf 974951)) (node (node (lf 10404368998033204142098) (lf 7084360458003596869660) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 11812323379) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321375) (lf 936857584479551514) (lf 15101321375) (lf 15101321375)) (lf 9445881521099734106302)) (node (node (lf 864779649745649816) (lf 9298185920734395400222) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 13960085623) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 122057602613290) (lf 61029942616135) (lf 61029942616135)) (lf 3408153)) (node (node (lf 828759099802173604) (lf 9150548925446248644652) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15638077641) (lf 122056529264734) (lf 15638077641) (lf 15638077641)) (node (lf 110016824868412175078228012) (lf 8707908145663846449220) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490133))) (node (node (node (lf 46732801155093) (lf 8265042148516679974936) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 9371972920119112007752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 1153052356021059694) (lf 16711950489) (lf 16711950489)) (lf 8523849851)) (node (node (lf 51131384569883) (lf 8486403079600620503068) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 129754385727596) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474257) (lf 103364830920746) (lf 141302345474257) (lf 141302345474257)) (lf 70926889590881)) (node (node (lf 10773132750418941878306) (lf 7822320299542938452008) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115557171361) (lf 135803646296134) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 1062971565098647594) (lf 66527500755045) (lf 66527500755045)) (lf 3457321)) (node (node (lf 59926403964965) (lf 1144008871808729132) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827025) (lf 11812323370) (lf 1827025) (lf 1827025)) (node (lf 13503521126143666995246) (lf 1071978771064406110) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3440993)))) (node (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 1360121175480811558) (lf 864793390553235514) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 64327672045637) (lf 140749300678784) (lf 64327672045637) (lf 64327672045637)) (lf 2023651)) (node (node (lf 2080579607) (lf 8486258964412544385052) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 9372063005305799114848) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 8781532965983954173972) (lf 51133398294557) (lf 51133398294557)) (lf 141304224768221)) (node (node (lf 1288063580369010710) (lf 9371954881531346681884) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139101174472877) (lf 135802840678468) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328477483077) (lf 140751448309888) (lf 64328477483077) (lf 64328477483077)) (lf 9482770506747171569856)) (node (node (lf 8412526037914533249156) (lf 1116985074618597416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 738671712278970388) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108807456308923179341512744) (lf 1062971569662165086) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506491))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 105564995961004) (lf 8265042170506912530496) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 1153029266276876356) (lf 1761367) (lf 1761367)) (lf 7852564565)) (node (node (lf 88520954929301) (lf 9297933718055750565916) (lf 88520954929301) (lf 88520954929301)) (node (lf 33539064422427) (lf 16577593395) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553499295900) (lf 990879889287249946) (lf 138553499295900) (lf 138553499295900)) (lf 9335178535360133824700)) (node (node (lf 122608365592719) (lf 7895981169550786134046) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 114360215560228) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 999913477492162596) (lf 134705812644005) (lf 134705812644005)) (lf 3211529)) (node (node (lf 1384489) (lf 8265042159511796252716) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 999883789201817626) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8255266859) (lf 8191246189211708604484) (lf 8255266859) (lf 8255266859)) (lf 3227975))) (node (node (node (lf 10134659219) (lf 837768491234181172) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 954873079682203720) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 1062970467868835932) (lf 16711950551) (lf 16711950551)) (lf 2023655)) (node (node (lf 102815008776339) (lf 7379535384781250838556) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 108861181182003) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 1062963871604375578) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 1008911880453079192) (lf 7379472340983537303592) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806492703664705601592) (lf 135803646214204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407277777123) (lf 114362363183146) (lf 131407277777123) (lf 131407277777123)) (lf 3244315)) (node (node (lf 1044936280432255140) (lf 1008900882047959084) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876621) (lf 140748226936960) (lf 876621) (lf 876621)) (node (lf 138554371768492) (lf 1044949476047650886) (lf 138554371768492) (lf 138554371768492)) (lf 3490135))) (node (node (node (lf 10182981059645553156114) (lf 6346391615862070296604) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1515671) (lf 1117002666804641864) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 8117261028144852451348) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114833147)) (node (node (lf 6241624093) (lf 9371846795140289593372) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 140749502005376) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 13960085664) (lf 15101206689) (lf 15101206689)) (lf 70926621089889)) (node (node (lf 10773348927599370633253) (lf 900812291967615016) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115288670369) (lf 122059750793310) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243913) (lf 1044938479454978108) (lf 62129454243913) (lf 62129454243913)) (lf 3309867)) (node (node (lf 4094009381) (lf 8412616113201252728878) (lf 4094009381) (lf 4094009381)) (node (lf 1958087) (lf 13959807018) (lf 1958087) (lf 1958087)) (node (lf 62129856946281) (lf 1153049061915361384) (lf 62129856946281) (lf 62129856946281)) (lf 3424615))))) (node (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 837768494254080052) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065127054) (lf 130851414065194) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657395039200723048) (lf 9445795936206219739228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 99516339658901) (lf 711654510547943452) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564839) (lf 8412724220483030745172) (lf 1564839) (lf 1564839)) (node (lf 8255152219) (lf 114359141744660) (lf 8255152219) (lf 8255152219)) (lf 68727732019293)) (node (node (lf 121506572230805) (lf 9298113862040845713436) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899516968988) (lf 84665818234906) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 999902482107449404) (lf 15504023779) (lf 15504023779)) (lf 141304359002361)) (node (node (lf 99517413531813) (lf 963862686750916648) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545776) (lf 129756332187756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66528037642341) (lf 1062957276011003972) (lf 66528037642341) (lf 66528037642341)) (lf 3457327))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 131404458762415) (lf 9371846811632964010042) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916693) (lf 1044938477173276732) (lf 14295916693) (lf 14295916693)) (lf 1859795)) (node (node (lf 10671562903) (lf 6420241642551826022428) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1144039658134306916) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 999913476418420756) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719037)) (node (node (lf 105014166282395) (lf 9371972895929856196636) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905906333) (lf 13959954551) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328208785445) (lf 1153049058694135912) (lf 64328208785445) (lf 64328208785445)) (lf 3195139)) (node (node (lf 6912548903) (lf 6862999537914772619308) (lf 6912548903) (lf 6912548903)) (node (lf 125358554284229) (lf 114359142563860) (lf 125358554284229) (lf 125358554284229)) (node (lf 136904835899561) (lf 936857586761252924) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 147339658756124) (lf 3383707) (lf 147339658756124) (lf 147339658756124)) (node (lf 483379) (lf 9298167925027583557696) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 1062958373240930374) (lf 14967038163) (lf 14967038163)) (lf 16980549861)) (node (node (lf 828750302635278484) (lf 8264925057125391384604) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 84671925215258) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 114361021710362) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894)) (node (node (lf 106113677910173) (lf 9297942726354516951070) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 13959061546) (lf 12953575611) (lf 12953575611)) (node (lf 134705543946405) (lf 8707854084876131860516) (lf 134705543946405) (lf 134705543946405)) (lf 3244301)) (node (node (lf 97318121824421) (lf 9298059827641410191404) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047028805) (lf 10738581546) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930661) (lf 1044949475913433156) (lf 68727060930661) (lf 68727060930661)) (lf 3195211))) (node (node (node (lf 14161240211) (lf 139646433361987) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 8412724213885960978504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101239497) (lf 1071978766635221086) (lf 15101239497) (lf 15101239497)) (lf 13872528070710259515448)) (node (node (lf 102265185853586) (lf 9150422815860589019164) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860085) (lf 16577593486) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321425) (lf 9445777885523826507802) (lf 15101321425) (lf 15101321425)) (lf 70927023808625)) (node (node (lf 6644129827) (lf 9150359772062875484200) (lf 6644129827) (lf 6644129827)) (node (lf 106115691421873) (lf 114362364092484) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 127557308317738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440927)) (node (node (lf 10994736874783114616866) (lf 1026915280557473836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6241755205) (lf 114360216305700) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 999920077514719324) (lf 1957999) (lf 1957999)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 103365905588388) (lf 7822320306140008218676) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107619411) (lf 108863463473222) (lf 6107619411) (lf 6107619411)) (lf 111830139851395718072385586)) (node (node (lf 117110136283269) (lf 6346436651858344083484) (lf 117110136283269) (lf 117110136283269)) (node (lf 2023575) (lf 1144031961552912470) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 1062946279015677972) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 121508719763613) (lf 9298122869240100470812) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 1112516661644951578) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1062957274937262148) (lf 1876069) (lf 1876069)) (lf 141304358772929)) (node (node (lf 125905424130181) (lf 9298167911833444024360) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602263833815416992) (lf 135805659644014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 127557308907624) (lf 66527500738601) (lf 66527500738601)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 9298185936127558189114) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 891820487888912452) (lf 16443482325) (lf 16443482325)) (lf 8389599349)) (node (node (lf 14429642899) (lf 7379472334386467536924) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1135043453861691504) (lf 16711688377) (lf 16711688377)) (node (lf 105181121517887267174711324) (lf 1153035863749296148) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139104664527069)) (node (node (lf 105014166282383) (lf 1134992876326748188) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298010295745849426076) (lf 127554087092275) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681093) (lf 990882084149346340) (lf 130307497681093) (lf 130307497681093)) (lf 3318163)) (node (node (lf 15503532199) (lf 7822257251347178405932) (lf 15503532199) (lf 15503532199)) (node (lf 125358554259588) (lf 1071938084704993300) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117020816129196200) (lf 1062963873886076988) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195205))) (node (node (node (lf 95668115988614) (lf 3506559) (lf 95668115988614) (lf 95668115988614)) (node (lf 1532083) (lf 1135012667536048192) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 122059750490206) (lf 14967038103) (lf 14967038103)) (lf 16443416757)) (node (node (lf 32437673615379) (lf 9297942725255005323292) (lf 32437673615379) (lf 32437673615379)) (node (lf 855787295844221082) (lf 98417297702948) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932669026390) (lf 936856484967907354) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 141304358756543)) (node (node (lf 106113677893785) (lf 9298059819944828796958) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 130849266098218) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 108863462883370) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178773)) (node (node (lf 128104984289445) (lf 9150539918246993887276) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399365) (lf 108862389731398) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630630956) (lf 8560280149878373056580) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342667))) (node (node (node (lf 29139004465171) (lf 9371720692151699734552) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 8486529204579442917448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295834777) (lf 1153049057486176360) (lf 14295834777) (lf 14295834777)) (lf 141303956185273)) (node (node (lf 51129237069845) (lf 7896107269240841109532) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977645) (lf 127552879132723) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101305041) (lf 990882088713158692) (lf 15101305041) (lf 15101305041)) (lf 70927023743041)) (node (node (lf 1351717) (lf 8264979106917989695528) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 114362497417267) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 1044956066809085994) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941)) (node (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 761933) (lf 1062939681543258148) (lf 761933) (lf 761933)) (node (lf 62129856897071) (lf 1153042464845594716) (lf 62129856897071) (lf 62129856897071)) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 9371954894725486215220) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 127555161145448) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 7822230218758660702340) (lf 7822176177757792567324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 1135030259722092640) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817045) (lf 7305793440084505690132) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672658288700)) (node (node (lf 990895282853224596) (lf 1008892085954936860) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557138605) (lf 10737836074) (lf 106115557138605) (lf 106115557138605)) (node (lf 55531981545509) (lf 127557308776552) (lf 55531981545509) (lf 55531981545509)) (lf 141303956119745)) (node (node (lf 6641602578041397330052) (lf 9150611973642008690728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 811075) (lf 1112516666208354398) (lf 811075) (lf 811075)) (node (lf 62129453998121) (lf 999920075367235676) (lf 62129453998121) (lf 62129453998121)) (lf 3359035))) (node (node (node (lf 2751668231) (lf 3187075) (lf 2751668231) (lf 2751668231)) (node (lf 864788446912544936) (lf 9298276008120105762874) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330671253) (lf 1044942875219787844) (lf 121510330671253) (lf 121510330671253)) (lf 8389566565)) (node (node (lf 1253401) (lf 8412490002516081475612) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 135800692301860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 138553499295956) (lf 96767761924122) (lf 138553499295956) (lf 138553499295956)) (lf 9445872513900345131228)) (node (node (lf 105014032031887) (lf 9372080982320913285148) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 130852622024755) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132933) (lf 936856485638996004) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 15503581351) (lf 7379562415175108132908) (lf 15503581351) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 846761401870942234) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960547) (lf 8707854098070271393852) (lf 7449960547) (lf 7449960547)) (lf 3342661))) (node (node (node (lf 5570207763) (lf 810742495423397932) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 9372081002112122585152) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150857) (lf 140751448162432) (lf 14430150857) (lf 14430150857)) (lf 974935)) (node (node (lf 10404369013426501156891) (lf 7379508363183486566428) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 12013928590) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587351) (lf 990906277566316570) (lf 17114587351) (lf 17114587351)) (lf 9445881521099733975230)) (node (node (lf 1008894837821505688) (lf 9298194927933650157598) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 16577593520) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 129754184122410) (lf 61029808365639) (lf 61029808365639)) (lf 3490073)) (node (node (lf 1044931881915957412) (lf 9298122878036193493036) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044949476249747652) (lf 127554087403624) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824881924623227781164) (lf 9445795923012080205892) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359063))) (node (node (node (lf 46732801187861) (lf 9371846792941266337816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515699) (lf 1035937872975020104) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 6936669407425293664276) (lf 16711753881) (lf 16711753881)) (lf 8389615675)) (node (node (lf 4093878293) (lf 900805694897848348) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 135805524885612) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890896033) (lf 13959954474) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590849)) (node (node (lf 10773348923201055662114) (lf 8265042157312772997160) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115557105825) (lf 120960238452787) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498697) (lf 1062977062656868394) (lf 57731273498697) (lf 57731273498697)) (lf 3162411)) (node (node (lf 4094009387) (lf 9298276000423524368428) (lf 4094009387) (lf 4094009387)) (node (lf 1958097) (lf 103363622961194) (lf 1958097) (lf 1958097)) (node (lf 13503584177088541573166) (lf 1153043564357222494) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3490145)))) (node (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 1360147564766552102) (lf 8265042167208377647162) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 51132995510293) (lf 882808890587643964) (lf 51132995510293) (lf 51132995510293)) (lf 2023603)) (node (node (lf 5838675991) (lf 756690506821730332) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 9372081019704308629600) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 936857584076898324) (lf 68725718605853) (lf 68725718605853)) (lf 141304224768189)) (node (node (lf 10551960982613777399830) (lf 8486529180390187106332) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 108863664947270) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328477483045) (lf 999920074293493852) (lf 64328477483045) (lf 64328477483045)) (lf 1157564759124213952)) (node (node (lf 8412526040113556504708) (lf 1144006672785473576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868503918762827842) (lf 81373390258196) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 108807751488355205487591464) (lf 936856487249608764) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277117))) (node (node (node (lf 4899282969) (lf 3416479) (lf 4899282969) (lf 4899282969)) (node (lf 105564995961000) (lf 900825486107148352) (lf 105564995961000) (lf 105564995961000)) (node (lf 52232641470535) (lf 114362498007110) (lf 52232641470535) (lf 52232641470535)) (lf 7852564533)) (node (node (lf 10805780631) (lf 9371720694350722990108) (lf 10805780631) (lf 10805780631)) (node (lf 67624059232299) (lf 135805256138803) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553297895580) (lf 999887088542007322) (lf 138553297895580) (lf 138553297895580)) (lf 9445872510601273245884)) (node (node (lf 7010483411371519295630) (lf 8264916051025648255006) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 114361223118884) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 1044949473765949476) (lf 128108474179749) (lf 128108474179749)) (lf 3227913)) (node (node (lf 7046766631) (lf 8412616112101741101100) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1044919785475604506) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 8781541999571487998020) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3260743))) (node (node (node (lf 10403094675) (lf 1144013269854871604) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 9150539933640156676168) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255833) (lf 1071977667123593308) (lf 15101255833) (lf 15101255833)) (lf 2023639)) (node (node (lf 837756402579759250) (lf 7822257242551085383708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026781) (lf 108863664799814) (lf 35738222026781) (lf 35738222026781)) (node (lf 193522637217886) (lf 1071971070859132954) (lf 193522637217886) (lf 193522637217886)) (lf 70927023841401)) (node (node (lf 1008911880453062808) (lf 7895981175048344272936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11806492703664705601592) (lf 990895278289027123) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608643271) (lf 1044942872669356074) (lf 128108608643271) (lf 128108608643271)) (lf 3277083)) (node (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 745539) (lf 90169483280420) (lf 745539) (lf 745539)) (node (lf 15906668716) (lf 1062963874557165638) (lf 15906668716) (lf 15906668716)) (lf 3539287))) (node (node (node (lf 10182981059645553180693) (lf 6420178592157042720796) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 2023609) (lf 1135017065582559304) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 846764700808478740) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980598971)) (node (node (lf 88521223397525) (lf 8265096193911231774748) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570745373) (lf 81367283351572) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821409) (lf 120958091526236) (lf 17248821409) (lf 17248821409)) (lf 70926621089857)) (node (node (lf 99517145063587) (lf 9150485872852442087464) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 135804585902174) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243881) (lf 1062952877964492860) (lf 62129454243881) (lf 62129454243881)) (lf 3326251)) (node (node (lf 59927477723173) (lf 9150485876150976970798) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630351) (lf 120955809267754) (lf 1630351) (lf 1630351)) (node (lf 70926084202605) (lf 1071986467645800556) (lf 70926084202605) (lf 70926084202605)) (lf 3309929))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 9150422829054728552500) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206729) (lf 140747018862634) (lf 15101206729) (lf 15101206729)) (node (lf 1657395039200706664) (lf 9445795942803289505896) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 99516071190661) (lf 9150296715071022415900) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564823) (lf 9298185950421209350228) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 114361021661204) (lf 6241869851) (lf 6241869851)) (lf 70926889558109)) (node (node (lf 121508719730843) (lf 9371900838335818137628) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 114359544471578) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 1044938478381236284) (lf 15369789603) (lf 15369789603)) (lf 141304359002337)) (node (node (lf 125905692598437) (lf 9150548923247225389096) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 135805525426284) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454227529) (lf 114362498285638) (lf 62129454227529) (lf 62129454227529)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 9298122885732774887482) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 1062952875682791484) (lf 121510330785941) (lf 121510330785941)) (lf 1859763)) (node (node (lf 10268893319) (lf 6641602571436743295004) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 9298276031209849946212) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983244) (lf 1044949472692207636) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224653533)) (node (node (lf 122606352326811) (lf 1035913683719208988) (lf 122606352326811) (lf 122606352326811)) (node (lf 7084401006900703232156) (lf 16577593504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 96768029442084) (lf 130307766132963) (lf 130307766132963)) (lf 3227907)) (node (node (lf 11342766243) (lf 7084360466799689891884) (lf 11342766243) (lf 11342766243)) (node (lf 116561655931012) (lf 999880490666934292) (lf 116561655931012) (lf 116561655931012)) (node (lf 1117020816129425608) (lf 990906279848017980) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881))) (node (node (node (lf 96217938911367) (lf 3408255) (lf 96217938911367) (lf 96217938911367)) (node (lf 417827) (lf 9371954901322555981888) (lf 417827) (lf 417827)) (node (lf 14430134471) (lf 1071965572495687750) (lf 14430134471) (lf 14430134471)) (lf 16980549845)) (node (node (lf 32437673631771) (lf 8412499009715336232988) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 10738581555) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 990888685380272154) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985951)) (node (node (lf 123705863954589) (lf 9297996769550045495326) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 13960110122) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 9445777891021384646692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 128104447402149) (lf 9371846803936382615596) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512069) (lf 11812470926) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 1062963874422947908) (lf 62129722662957) (lf 62129722662957)) (lf 3244363))) (node (node (node (lf 7748434236364146507923) (lf 7379400274593406222360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1008916275210747976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1153043559928037470) (lf 16711950549) (lf 16711950549)) (lf 13872496543863466164280)) (node (node (lf 1286173) (lf 9297996768450533867548) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 120955809267763) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 96768030408740) (lf 17248821471) (lf 17248821471)) (lf 70927023808609)) (node (node (lf 11208532131) (lf 9371720700947792756776) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 135803646279748) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 129756331606058) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490079)) (node (node (lf 10994736881380318609451) (lf 9150611975841031946284) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7315497029) (lf 990882087505199140) (lf 7315497029) (lf 7315497029)) (node (lf 62129856929895) (lf 1044956073788506204) (lf 62129856929895) (lf 62129856929895)) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 129754989985965) (lf 8265042163909842763828) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 13960085646) (lf 14430150867) (lf 14430150867)) (lf 2023669)) (node (node (lf 6641530511650192507012) (lf 6420223628153316507676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361316282518) (lf 9298185957018279116896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 936852086518677524) (lf 6107586587) (lf 6107586587)) (lf 68727329366109)) (node (node (lf 121508719730837) (lf 9371909845535072895004) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 1071941381091909658) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731139264581) (lf 114362498154566) (lf 57731139264581) (lf 57731139264581)) (lf 141304224751841)) (node (node (lf 99517413499013) (lf 9371954888128416448552) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 140751448465536) (lf 565315) (lf 565315)) (node (lf 57731139051561) (lf 129756332163180) (lf 57731139051561) (lf 57731139051561)) (lf 3408183))) (node (node (node (lf 891803995751956615) (lf 3473785) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 106114751783085) (lf 9150620990736868098106) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 114362363789380) (lf 14832803989) (lf 14832803989)) (lf 8121131109)) (node (node (lf 10671546503) (lf 7822194192156302082076) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1144050653250650224) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715324264476) (lf 8707854076080038838292) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 139104664527037)) (node (node (lf 122606352326799) (lf 1144000075715706908) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808193998979228) (lf 135805256597608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681061) (lf 114361021792292) (lf 130307497681061) (lf 130307497681061)) (lf 3326211)) (node (node (lf 11745419427) (lf 8264979109117012951084) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 1153002877997809684) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 1071971073140834364) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227973))) (node (node (node (lf 1204243) (lf 3309953) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1144019866925006912) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 127557308629096) (lf 122609976631495) (lf 122609976631495)) (lf 991351)) (node (node (lf 50031738707987) (lf 9371729701549977747484) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004373065261234) (lf 9529876522) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357932669026334) (lf 8117450182627737239578) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 140203773386943)) (node (node (lf 123705863938201) (lf 9371846796239801221150) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 13960085555) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 13960085546) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227925)) (node (node (lf 128105521160357) (lf 9298113870836938735660) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 13959954574) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 8707854102468317904964) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445))) (node (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 1026930673720262728) (lf 516153) (lf 516153)) (node (lf 16711852185) (lf 1071986463216615532) (lf 16711852185) (lf 16711852185)) (lf 16712016057)) (node (node (lf 4093878299) (lf 8265042150715703230492) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 127555362472040) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 1062939682751217700) (lf 17248821469) (lf 17248821469)) (lf 70927023611969)) (node (node (lf 55528088969251) (lf 9150422822457658785832) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744801) (lf 114362498310214) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 1062970465587003434) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 33538124898341) (lf 1116987273641852972) (lf 33538124898341) (lf 33538124898341)) (node (lf 893005) (lf 1071946880798015524) (lf 893005) (lf 893005)) (node (lf 69826572574767) (lf 1044957173300133982) (lf 69826572574767) (lf 69826572574767)) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 1116991671688364084) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 129754184401004) (lf 51132995625029) (lf 51132995625029)) (lf 2007219)) (node (node (lf 7822230220957683957892) (lf 8264898035527627112476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 1144037459111051360) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 936856484565254164) (lf 68725987057755) (lf 68725987057755)) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 16577200170) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971973) (lf 129756332032108) (lf 59930430971973) (lf 59930430971973)) (lf 1157564759124410592)) (node (node (lf 8412526040113757855906) (lf 1035920280788975656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 1153057309863182440) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1044956071641022556) (lf 66527500509225) (lf 66527500509225)) (lf 3391803))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 864788446912544936) (lf 9372080998813587701818) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704470204565) (lf 1062957273729302596) (lf 134704470204565) (lf 134704470204565)) (lf 8389566549)) (node (node (lf 1677910037) (lf 774704905331245084) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 16576307242) (lf 1531963) (lf 1531963)) (node (lf 123160135106716) (lf 846764701211131930) (lf 123160135106716) (lf 123160135106716)) (lf 9445872513900345000124)) (node (node (lf 122606218076303) (lf 6346436652957855711262) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 140754065555584) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 936857585150640164) (lf 130307766132901) (lf 130307766132901)) (lf 3383707)) (node (node (lf 15503515783) (lf 7822320301741961707564) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 882790198889971738) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255299691) (lf 8707908141265799938108) (lf 8255299691) (lf 8255299691)) (lf 3162439))) (node (node (node (lf 1812127763) (lf 864785690951942188) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 8412670170690432434248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 999920073085534300) (lf 14430150809) (lf 14430150809)) (lf 2040055)) (node (node (lf 10404369013426366930962) (lf 9371756723147742019612) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548349) (lf 103363622961203) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 999913476821073946) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881518900173848766)) (node (node (lf 8265006124671624773784) (lf 1144001175227334686) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 891816085010481203) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 114361826246698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395)) (node (node (lf 1044936279962468516) (lf 9371909854331165917228) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 630851) (lf 129753110659180) (lf 630851) (lf 630851)) (node (lf 139104127590573) (lf 990906280519106630) (lf 139104127590573) (lf 139104127590573)) (lf 3408215))) (node (node (node (lf 10182836931263069331474) (lf 1143997876692451352) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564857) (lf 9150620998433449492552) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 7305604288900155785236) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8523833435)) (node (node (lf 6241361941) (lf 9150485866255372320796) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311901) (lf 130851414065203) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474209) (lf 122056528871466) (lf 141302345474209) (lf 141302345474209)) (lf 70926889525345)) (node (node (lf 10773348927599102173218) (lf 8412616109902717845544) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197728433) (lf 120960239165532) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 1153049056546455594) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 59927477723179) (lf 9372062976718496792620) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712271) (lf 107761669537834) (lf 1712271) (lf 1712271)) (node (lf 13503584176538450182190) (lf 1062977069367787624) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3514795)))) (node (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 900822187572265018) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 891816089842401340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056419)) (node (node (lf 5838659603) (lf 9150341751067296202780) (lf 5838659603) (lf 5838659603)) (node (lf 8120639513) (lf 1035953266137808996) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 8117459186528457113620) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 1288081174635470870) (lf 1026906484464451612) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 103915996946589) (lf 135802974896198) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139018789) (lf 1044956070567280732) (lf 57731139018789) (lf 57731139018789)) (lf 1157564758855778496)) (node (node (lf 8412526040113757855876) (lf 9372062974519473537064) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940561512800755778) (lf 96766956519444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108807751488355205353373736) (lf 8117450201319434911804) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309885))) (node (node (node (lf 1188989886728962054) (lf 3441021) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 105564995944616) (lf 9371846814931498893376) (lf 105564995944616) (lf 105564995944616)) (node (lf 52232641372183) (lf 990900779202871366) (lf 52232641372183) (lf 52232641372183)) (lf 16980582645)) (node (node (lf 101715631349909) (lf 6862972507520915324956) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232283) (lf 135805658841139) (lf 67624059232283) (lf 67624059232283)) (node (lf 1826911) (lf 1044923084815794202) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 9150359766565317345310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 135803646017572) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 1062963872275464228) (lf 134706081079493) (lf 134706081079493)) (lf 3326217)) (node (node (lf 3825541157) (lf 8486403088396713525292) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 1062934183985119258) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 9445624786226239815748) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 14161191059) (lf 1008911876090257472) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 9371900862525073948744) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868617) (lf 1153042460416409692) (lf 16711868617) (lf 16711868617)) (lf 2039929)) (node (node (lf 86871888846994) (lf 8264979100320919928860) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723839311931) (lf 13959807027) (lf 68723839311931) (lf 68723839311931)) (node (lf 193522637217884) (lf 1153035864151949338) (lf 193522637217884) (lf 193522637217884)) (lf 70927023841393)) (node (node (lf 1335331) (lf 8264916056523206393896) (lf 1335331) (lf 1335331)) (node (lf 1441222253865320508) (lf 999902477677985843) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 131407277777095) (lf 114362497417258) (lf 131407277777095) (lf 131407277777095)) (lf 3293467)) (node (node (lf 32438613270563) (lf 9298167914032467279916) (lf 32438613270563) (lf 32438613270563)) (node (lf 876611) (lf 846766899429081124) (lf 876611) (lf 876611)) (node (lf 16913375404) (lf 1071971073811923014) (lf 16913375404) (lf 16913375404)) (lf 3178845))) (node (node (node (lf 99516071190675) (lf 7895918118056491204636) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 1144024264971518024) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 114359947919380) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816699)) (node (node (lf 103914654638235) (lf 8412670146501176623132) (lf 103914654638235) (lf 103914654638235)) (node (lf 95507501207548606221221916) (lf 114359141818388) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345375905) (lf 127555161292904) (lf 141302345375905) (lf 141302345375905)) (lf 70926620958785)) (node (node (lf 125905424130211) (lf 9371846801737359360040) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 127557308317747) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755017) (lf 114362364067908) (lf 66527500755017) (lf 66527500755017)) (lf 3440941)) (node (node (lf 7315234853) (lf 9371846805035894243374) (lf 7315234853) (lf 7315234853)) (node (lf 1958111) (lf 122055320911914) (lf 1958111) (lf 1958111)) (node (lf 70926084202601) (lf 1153051260938616940) (lf 70926084202601) (lf 70926084202601)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p27626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x384a2b6c65b0ad9159632d85649c1b196c70645678cb6159a2b5c65b0ad505ae127816a88a31974228461d8c3a3aa2398c731101f36943f7c3fd18411f3640787ee8e9703a40298e7f00891cc66bc8c211b5a1cc43a580e70f9a323c403c4f1085e12da3e6c0e716b62d640748cc909e23bda3a5cd9d07821f341f7839109e23b7402287490e961fc43d088070f6a0e7420a8d570b66174434184b89def048c06f8159002601841b5837b009a087c14748118fe220423e6c3ef072204046648edd008a1d2c3d087cd1aae16cc1f18ef1891a3b9e2008da88e6336b4398838109ee3b9c073815d02b2048c66480e91ded3bbe29485390c513b9e7788dab1dde3b9c77a4ef78182323a77ac42b07593b9e2868d570b6607e474b47319b5a1cc41e18dab1dce3bc2398cee70e613bce36085f48e6336b43988ef187a210ac76d83a51a66143477847319d5e36b46d5810b1dde040466484f108561cc2777c01f1a6607fc28c8eee8e63323c0298dad075a14343988d331de307fc777ce970b623bb62018dae8e6314340128dad16b62d642a28eed0e62072c0e28e991dde056c05e828f044608ea777ce9906d608c4147802700991cc611f839106f6053467b8671032a11ec0af843b00160ecc398872e9ddb07b474b8eeb8b66355a774c01b03313b9e0738eaf89e23aba772c36b044a08f2771c1f917e93b861cf8edf8f5e173a76ec1f91aad1cfe3d0873e9db710ac00f83a69c4f1a4425541cf84e61834713878e833f073c1474197833e00440cb4ed98c8a1aea76bc133051d1ea60778cb88f2709cc3d487929dab19ac2404759906e1d62720c4810b5e39042d34ed38b5e16b4282856c9da3340c0788cb68e771cec3a1c8370e853b3e20a84809b47007c1d44d9f9b3e1a246d147e58fca203c3d84ecd805e0062670c0ef01f63382765c1231d553b2627f8ebd87a610223bacebd0ee93b1e75c84ba85a309341a782d0997703ec0778cba9d8b093416842cf849a0b3a75fc3591d7e0c023fdc82d0ff53b0e05a80769037206c3064ec1802a06623b3c7f70ecd3afe15d8bfa8e9f20943a747f390561fca3abc7571d7b20d43d547d9905a1f6275dce9f051e19b43904eb98cfa0b3a75bc4db09553ad6129817a9d673a7c0ad479d901e1e72758c7a10e953abe21584b68fc320dc3f04ead8cd61c7a755c05d01bd3aa614086270acd1ff63fe839e9d4f04340ae475d901e1d72752c0c108660242751c20504693a8633587208fcf3a543f34e9f86de0dfc1474e9d9c3a174274dc01d086a0e9a74cc129025a0a3a74bc3ef008a38742e74e958fe2201a749c01f0755396e32c83511cb51b5632c86d49d2319cc32886df0bde1b0a747c24b010a0a9413442cd849a0b32746c0c102b93a2e27884ba9d1309ec13b81429d0f138c25d4e678f9a0f8a166c34f05991cf6412873c9087399c4214803906e200a162c245018e0b12422c84510853a1632b82b10ce13a0e02980d28f5b20dc3d64e818d6612ea73fc0d31cfb387c3a04e7b8e961e843da4795908a1e52106c18504190aa61c382870189099e32282a904960c640c582669cf3149c3144e598cae0ac472c481980de206412c4e778cae16943384e6d9cda0e2a73ac6571cb139ce21086289ce303040474e6f835208b2736c28503a5096612182589cd7196433d86d08fa320f43e84e6984960c64150864904d1399e42288268ee7205c3b94e658f4a20ae416882a84db092c1364d058ee6205c4174cf784960a841344c918f1220a263acc7501e2324265ecd050f4f32f415d8cf68e6b1cd43d34e6380d202e2730c6570c82397413c86709cbf195c32182a70ce1206672f80b88e6f1cdc40c860c9cbf1e243a94e5d8a0a15a23c4c83d0f11396e33f86d48f1b1cdc3c682728ff321143fc4e598c7e19c240ac8171029395e311828e8eab192c13546b58cf61ad410486b68e671ccc3aa422b8ca6140c1154e558496099a135c24b04d5349e6938e5383e207fc6aa4d3184023522693cd3103f2349a728c3ef03f216cc2e847d5908a1f52727c67b0da508ae1d88558845308a4142822a9c9b13c4060810b02b91d4640787508d7b09341678619051d099612582648d731af430886b885a7093433e82d28a9f093416645498cb606c42848566871b1524309854e87130e3413b83889c470f8c0228e230f85392e5238a970dfa2a6a724c277050a075a556ca4b155a1b8c5574e47821610d425b4e45855e07621bec37d06da0a3a3fec7b30b361cb639687fc8f5f20143c2c8250f5d110e32a844283b7205c3c241ad835a15aa0eac1d504f2076a721c1b50a0a159a720c2af1c2d38fe41a87749c7b0e3c3a087ab073a105402280e709791cc639887c09c770e3c1f38517073d38e61f385170b9d38de2558e358e8e38ce40787e49c630e3c1f38523073d1dee396877a9c5f0e3c1cf81791c5b1ecc3b7c7f10edd38ae1fa83f704591dde41b87769c53110430687d71c4f20f440d47b7906a1eda712c7751c4720d43a04e21840e177270fc8350ead387640387f10e91386e3a2876d904a1db23fac7f70fe9386620584409c2f196c0d6828e82ff05fc0c680189c2b0cdc1b04e13836a15b2708ce11155216244cc4e118ae215dc4cd4e0f8ae215d453d4e0d835a159a705c1d103920a3a704c29305b20d6a330c64f0cc1) (q (ReplayFast.packedGroup 6 0x5c048416f9b4a00941c883bd1af204be5ad8b590e62002c27883e9100e3bdc6478cc900a603a42f18d331e3e04bc02281550e821d1405a87230e7a1e1401f816f073d3d1e25d84b70d3e39ca79fc3d11e7d3d161f68f1f1e821d0477d8045191e03c43fb8cc89e870d343e44f419dce0fb46ab878e9e7f36941de8dab1e673bb401283910aa60ed43dc8f331b4e3b9c6ab83ed0f85355e2dc8d569e67002c7574e8381d23a0a2f1c2070bc53a9600e8ea4901f0f9440745bd8f4216f2707c6a70bb1203e20e839c8ed319ac27e872080171fbc00540cf8d061762005c00b1c1e36ba040c01f0a860eb2005cda5004a0e446ab880f0102039c2dc8c21001636741f480451af21cc41038d3302c2033a005cd571af2039c0408c211b4a16e40128391101e1cc41038d3302c2002c0678044801705840408c211b4a16e4012839107da002c6d38215021604040f28c8f19921de4029872680171cc46d280250722020407383d907da369c0858101191e33243b480531e66002c3ae80d3022e01340068ef49b530f441d440cf81021d243a0877b0e4607a406783ed1b4e042c0808c8f00a63322067cda90f1e369c067810119913cf627e8f398e421c7c790c67b0db139e61a8867f0db1203e790880f1b3914ce2998e78901f203c04080e707d201143a287850e620f0479c4f219aae1fbc7904f3b8246044a799c50d0a6a05d40e08daa9e4336947998d3302c21cc404080e71e3a36ac0e08f21191e042c00e8da707da01143a4876f02ea143479ac43307593c860e080250722020439887691e6e05d23b4c08101ce1da43b687230e8a014c0228cc907da04046d34e1983be035a040cf211af230842018daf18423cd46ce83e903da355c2dc8f3b1b4e020441b4145839608fa040c73116b22d6c01283c11c321ee41d983b5087615442a98dab039a14dc2d48239047e065c321821f044605141bd814d051e009c67b8081016538661c787ad0f860e74243841d1c313cee6108f351b3a0fa40f687310216178c6d583fd1b3a0f146d78da5004a3cea2f1c1cd0a6e178c11f81970d5a33da79dc1ed1e4e36ac2a983b50f721eb479cc39f1e6f14342ee4f359e4207b4799cf230e61108e21184310c513cc624380d69e57147c1df8f2a9e5f1edc3d54f2d8a3e0f141cf4f2b873e154c3d587b707693ca61b5816704593c9e29b85dc9e4b19f41b583811d8a040435b4f238a861772790cd331e3f07c46ab46478c8e1ada39cc7b70e713c7629a85dc9e371cbc3da4ed589fa3b5278cc05301da034a057c0ab015e006278bc3c107693c5609280e30b871f2474545c1883a0fac2e185c11e2712b43f28ee09e2305840f24f0f8e5e399a786c15b016a01e2773c4831dcd3c161e0839c9dd736b40f24edd89fa05626d6c77d1ccd1cc678287311b4e36b41f78eeb0e82308476e812319923c2e07880449dd73c1408b8c2102463bac6644f059c1e3c1223fc4fd08fd3c2607e8eaa9e0b36b43988da71dba0fbc6d785b118423c146d487409e0f1d040224eeb8e62369c0788dad07de3bac7634da988020ff46d48da5104b120c4124f059df6323c02280e701e23aac6644f0382ce0062780c48701a93bfe21486289dfb0e0411e4efb81ee011277cc01d07593bc607e883a8a8b14c42a286289dc310741d04ecb8a0a151a763ce1f090e034c003878e9d73121c754c05301ad3a462a983b49c7b17cc40887be9c33323c07e8cc89c13007421a83ac906b382c11e473189e235e47048731106a36b46108eed02463324094812d07de2d645ad85fd0bf636c46d583811c16057411f823d03da087c09780bf191d1d2e246874a817f02ec05f828e9c1313c4704455b8ab6142a704c731106a36b47048e0f88063082704cd791b5e17f46d8884f8702056241ec4c90f1d20ee02e8090837315840dc483581ce36b41f78edd008a3ac40808cc91842355c2d98835106f0ff46d2483587223bc4733482d839a08fa412c3910f1d04be08b812f0e9612346d44823849a3b1a410c3e91c791ff61c787fc8ab3194c2ac45578ca6155a1cec38f07390e861c783a087370e3c1cd439f871e0e7a220c6550881207e32a8e188ccb193c33246698c9e19a2331c64f0cc5199e32786668d8b194436246c38ca21b0a1dac391076920762b98e0e84af090c12b43b387220eca40bc3331c111fde07e8eca8f93093475c47a1905a1f22139c82d04e51cbe3d0872e8efb1e843be47718f421dc23b0c7a10ec11f0e41b87c28e4b20dc392476b906e1daa3edc7f70fb51f4e3fb87d28f03205c3c0481b907a206a405c83d10751e5e41e87968fe31fc4427479f8fe21e7a393c8250e4d1eee41287ba8f1f20d43c74723906a1c8a3ffc83510151fae41a87ea8c1b208c30647cb904218323e4c81d0c191f1e40f860c8b7b1ffc2de43e38f920f8a3e2c7c707c51f0e3e283e28f231f2c1f1478f8f860f8a139c79104e51ca63c7827280171ca400547258e4a002a397c72f00151cae395800a8e4f1c9c00547238e46002a73fc38f078a145c1f38ee09cef0d047484e4f8cb2393a730c2b11ced16862d08e609cbb196c72e4e438cb6390a0d6c65b035938ee1e28e3a8da3196436842d5849a0b5236cc6590db11b4e32c86d28ce3195c33846d78cb21b5a033c25100cd09a612582688ad3196c2b44e138cb6) (ReplayFast.packedGroup 6 0x1406b5033901620a2818ce1b02f13bfe3168efea05f1aac25d502d8cf21b12815c2a30c96062c13542a7854e190c72a502986061e763ce8746a04f05840b94f0f842a08f20f0c6a90bbd077e0ef81e11e1d409635985dea0470434740502183f2407e1f78044a03b1e143e2501b87921022358c6b10c51406602b809b01a500ae01580189047208c0715017854a099280ac26100ba023a809c1fb008940461118f889d8300347604e3d9c7a0ed22f9c5f310271df4409500f8a0a159239cc739007d403605a84d902b5402e1ba8ea6a0130f7400383df20060aec803c75f200b1dec0f45003857603cc06b500180c2048406f4fff854609927fec26103293fee0818f6c9ff304241bc832e9fc316e47f04ff78a8214bc314459d8cbe397c2ce8599037614340cb4ff58d2216c474e4ff3848a0cec3c94559834a140c2ac431b86361ae23aec5b303ee0aec1f187910eba1dec06b80051f493fc61f4839c8fdf0f443f74fef8446087c7c48fed9d32056a1dac0250769129e3f284a69fd73e240ad4fe989f210227f3c5370bb53f067e0804486e31aa42ed414586e2051240fc0a1103d3f9614b866488ff19ac23f4fe3826e03927f0c6c10be13f7e0e18fdd9a0a199a7edc58b0ccd0e1e155838685530aac1544fd98036025400b819a9f8f043c0494db78c621992500ca0117c22fac28b8bec9403280428f852318d1280661b8519186915162a289a9803e0eb24d3c2f305f20b9c50048a793520b8c45382d911550b8e4d482dd05c6269a4becfc712fa15e44bc4d75840e177a4dec9c1137a16144e14d599b6e35d41008d589b6f07e40fa8db69faf0fa45b24e7d80a6035c73e8044935322a44d282ef13513f360fa8d311aa934a60ff81f91a5134c60fc8d308bab02940a140a781123f32051c0a7014600622e6c5cd07b617527eac10b086a007404b4fd3804a2b727e8c10d0d5612e27e7c76f0e920112056c0ad00313f36326826a9f970fa46e24a71878a0f0c6dc4a6f94e229ba7abc6331ead3f262c089269f8f164c2be8a76933315ec2c885951331023e00d808e9f8b016c047494b943e23d4063894a94e329c47e285950b0e26527e2ca711336163c5514a718b22165c2c5899294df3f145388a6f0b1a29ea538c5890b2629c27e2c97b12fa16144bb4fc3801e00340594fc19c6a12a27dfc7ad101d3ef633e82d09f7738cc2574fb981c63e3c06f4fb78d82133a7dac2af03ad3a761f78e9d00893ece69e83f717d53ec61ba823a9f5f040406f4fad89f610227d5ceb900f60b942564f19890e3c627d4c7e509593e9e1ce87e509513c5678a80de9f4b16cc0f44fa3804a0eca7d0c62f0cc13d3e0da8566888700747a7435d814213142214337866e0d72191c3231d1d0b4606c82d09dff1bd414d8eff0cc93e7e33584fd08f53e7633d86d49d6f120c75b4f71803e3dc27bac3911ee93e6e286859a9f33166c39687be9f2f0d5c36c4f7389de3dca7cac0e703da01127c9c68309693e4625686830bbd3e3e1a787c8900f042c4034ef782023bda7c5c4f11f153e3608084b69f170e0433586a70e413bfe732835a886f10dc77f4f89818602f41474f8781e2121c2544f8587c638cc2534f8381fa049c75545e38a6e178a7c0c6570b513dfe29a8e089efb0734103823e9ef707c40b080450e4e1d127bcc38102b93dde1c0823e8ee31dc44044f759d2216c47af4f738d4e12d27b8c5431de93dbe0b081749c5b38b41cf4f6d826e3aaa7aec64b1eb93dae34185e09d8b19f47624f6988660f441d34f679c5a05d27b2ce950f213d8e29183a09ec316cc3c74f5f8f761f127aec1911ca93d6e2d987c29e9f10cc7a74f598b6607927abc2970cc53d563ba839e8cff0f9c1ce43518cfe0d443694f5386b208f27a8c42b1e9f0f1c1d34f4d8a7a066a410ce3f10413d2e246878e9e7f0a941344837906e011209dc34d059d04e609c813b051d3cce0828d0180ba038a005c00b1a013bb61d383a90a52108a773c28f0cde16ba76bc18300313ad62dc81e48faf04d476b47d380ba3aac25e849181c604d43e4448f891e124420f87d30f951f462058441083e1f443eb4daf86a219fc1674da7803a369621983a69077041441d4445888a104a6cec5b10bda173a6bcc04f01c934ce2a18e209993136c25342c38ef61caa160c2c10586073a610c7510e8d2d6e217809296b313dc25d48379cf60e7a0b7c19503321504134412f8d4e177a005c16f1842002c0978d788e6310541cc8eb5012504be41b812f1b4e100c6d783910e6236741e08b5a8e631cc42018daf07223ba45ac412f87fa1cc46d28391004a34cc664812f1b39355e2dc87c299933324398400b9842002c6ab4dab8b16227a6abc3fd1b4e36ac6d2802507863bb41c88ee707da154c1da87b91aae1f0a005cc2107fa36ac79f8da5004a3ccc6ce83e91b4a36ac776800b0aa60ed43dc87ad073a3d2620a8f4789e212da799cda51b563cfc7994f45803602427a0c46f02b93cfe00583c51d5e367278fc01703313ba62a18da29a670f046ce8cc98a6a1fbe21583a481333ba413440938132003c049416f8fde05ba647c5410a5e3d1a0b7cc211e7e36741ea84031b4a0e441de8daf02de369c6bc8b5b87d2002c3988f410f560e7c1ce850d082a107464780c10bc62d667a28d328bc7081c0e6801b0332))) (q (q (ReplayFast.packedGroup 6 0x8fa55bc20914131acc2ed4a07901e39ec77d4a038972024c35986ad1ca926ce28f81611ecd208e10490248f3b058475a449180ba124475542b1878a37ba121c4830b721e3a120c0252111060e0e5818283c7121c2418cd6819f094412680e28067078c0198ad304122b5c56f80cf01ce03ec07780f515ce2b1c5628ac303d713d402e90751045033e0f18ad30066081c565820915ae07b4122824307d201140f587490a1a1e7c067830283c70fdc12081e3006607b41f4800b168a2c841588b0701de01143a4877b080642445c44783a0520112120c03304122d3a0f1c3f71642090401981ed03c62dd400583e901f601143a487410ef6387c7988b050806421458741e387d22dd40f1804501f6002a0f1c12304920914123838f0e921d043a2877b0e461d3c0118b4d009a08543fb81e315f9090601982090481099e4058782806700cc1338ad28d5f01143ce82fe8563092412183e90fee2bfc7a480f500f6308402242678066090212dc553076909061fb8b4e828f105404940338492091c1f4838f028e2b1c56f85dd0a1a00cc57384f508120fc41de8adb073e009478d4033828e00cc56f85dd0a1a2b5c1f480fb07ea2bdc0f58acb0a6e2bb41e2839f0f661dec8428ace83d70fa40fd8fcf20dd05de0608f448067051c124824707d20e3c0198aed078a2b7c2ee850d073e1eac391802507e22b6a019c1470492091c12183e9071e38b45638acb06ea08fc0dd85dd0a1a2d740bb80332089060e12d8196828f1abc201814703060ff411c823b035a0fdc20085dd16ae177c35382671cd607ac1a287c883d728245c44183828e090420186af07d20e5c10a821f044617742868e4303d60ac411f838106f6280c2a08a07157626cc1fb8b891412060c0c98b1104d126ce1228ab7157a2afc55c8ac103ea17fc4d94b11851e009c02d80189577100436b4a078f92177a501c2450486152c16786d3168226963258e5485631abc20185dd1c86088c10f8147072e0ac40c585df0f920fdc5c489a50cf628224d2cb891412100436c42b1848a090c0eb854b05460ac41678a05134a281c5018b390af22d820a3d00908061abc1f482150bba14340f5908d07d21abc20182150bba14340f58e430446087c11881470316072c2ef83f70d52393c350824117122aec504828f0626400416a41eb848a091c59a8b2d162a16e40f583c51ea9051e1228243072e075c58882a3055e152c59d86a91c9e051c5a0c9a514122d020a3cb3b062641a40a3815c96770cbc19480ff05a9152e308861f0a95051e091814705aa0c9a588cb35165a2c545b68b108d5f3c9c3574ab58cb63e02357c3f70d5e100c5c4800b167636c483b46afa01241447168241080609141238243072e085410f82230d5e2ad2828c04b201308ec1ba8ab587ee2c82357c375047e06ec3578ab7157e2ad42dc81eb03e236c40b946af86ea08fc7168e0b004e177c2ee86af0d42149c314816b00c600640108109017e054a716c5371efa07342ed8319032d2dfe0998e0a96772cec5a281f121212d76123824316b92db6123824303e2147c804909096bf1acc0868e8696bb38b40bb4b578bba14341f48b4517122dfc5b68b57077e0e7a5abc5b90f661eac3bd908516ba2d5c4128b5ea09f154c81fc5ff0d822aaa504c2450486282450285eb140540263bc876d02f13fd613081969e4b08047fa4eed87a23bb24d3ce6b209d0b8e4d382e29cfb03a473e4c9186ea3c922e0c3e10b810a5e14b8c90a007121c8014fdb801240227e6c62f1fb5266616b8fcc92fb26644be4d29840234a2793c2071e4d40b61a49050867b0cf481645598aee15627e8c4f71fa13da600e8f689ec70f9c7b14efb87da3bea75cc0ed1d713b7e1f38edf073d398618c903e814f0a9405343238c920c8a320c6411cc142461228247211f16e40f4508d86ea08fa04cc099032d42162dc9084967307d40fd8b38a1170ef42045089877e3a42843c7490b724012842c245048e07d40f4508387820e7a83bc24704861774793850d20ee2cea840c4ed081141fe08084ba9e9304047a4507d8242054a83dc1f11dd52d3620e8b4ca0f3136c7db4f3181e23cc283bc1fb02f13cc612482451e6141d6092836b02b12d36124824301ee01ea5a0cb4d03e22d02839c4e3096d3ff600d8ffca0e314f4749506f848e090c0bc506d820a3aaa835c10709790b1e07f82c7024a0372834c3090626054a833c12720cb03fc06f47fd8aa61ff23ccc82b0f3136c63b68778985736c41fb8c2aa0c701fc00c486f80ea21ba7b5cf6b095541861e7853d1b453dd61e18f74a0bf14341d24f35803a3cd282ec5350fdd416e0808eaea0b3120c2564f679ece0e7a225c44b08f1415e241878ea0ab0f0c74850538b6217ec2e7505182920e1a188c3111e8541061fc83ff0ac932468208c911ead3c0e02e80dc805b00b4781504f8dae396c1a5832aa09b19d434a4ed18c7a0962349c6350d2532ee65d8ed0903f131440f4f3f8c9a022479f504b8c5e1634824c29d0cc51a4e2e4867505d21a4a14fc29f1b6d411e14e85930cd11f563ea88389c37386c7b750458ede1caa821c1a3038541063198256a07f0a8481ec6491ca904460428110a07707e45ee503999aa03a4651502f821a40ba7f2c6331fc940de1aa86d68d8b19cc36250359c7e387c0f381e307c2) (ReplayFast.packedGroup 6 0x31847268ba9169e2ef4080904502b93c962d883e9071e281c5d48f2520ae31847c18bbd090e3c7a81dc53b207642d61de871d078a313a81dc53b07d2400428b839f0f6a3ac4022903b1f7616cc859c3f517f540ee07383810d0641dc81d84f7097205742378720a0ef1a0c0738a0701f642cc27f8ba520ee002a859c38102ba1c8406084750e3a2e9283bc205158d40ee1c08c4b09fe1c740ae84750e4140061fa8c4e9e4b0fa43a0804501ce3a32772c1ff207512763d987ab0f6a3a543c78eb10ba612740224ec98b663c447b7821503763bf238ec4ff081117de3e48daf0e39158e102823e8abf03ec792453b9dca0f041de855f1d920e042df83e918962b845728c3d09fa19ac2fb853b17ca07fc83b88050f0a0e847708415174a0304240453b870213f433587210e3e19ec0e685af0b5a141429d85630c521aec223820508fe08dc1aa8f889dcb3b241c090011dca3b241c08be50a4638c43d9876f0ef642c675d823d215b06ec7b78bfa9dcb3b241c09001215a07342af8ec907020fa4772823d047e312c5708ae517f608541108205140e002c5d280fb206a006c05f804517721d1477887851f0142b67648381200242b2857c53b0c92065a856c1cd0abe3b241c083e9071e312c6298a070b622e9411e823f042a08140058bfb01f640d40228bb90e823e0c82b8c4ca15716bc2d685050a9941de33587210d0617dc2e98f318b662fea2fbc50d0a463cc42d7455f9d920e04800855f078230f41fd83e907023b24800855f1c9a2e9427b866b0e421aac00580f5008a1d2474a8683077a314c2fb85b117ca148c2e9500183da07fc11f8f31839a2f92787cf3116c13aee10a8b4117f517de27b8381039a08f4335871f0b5a0d540da822c8abf3b241c083e917f616cc2af8be50a4638c40b087b31ece1dec0dd8f0f03c9157e76485f7215630f42af8bfb0b662b9457084f707020fa40e68ee5047a08fc10a8221040a002c81a8bb90202400475d828f0d0619b483b8fbaa15713dc764838107d239347508ba50d56002c07a80450e821d143db8785076a38c41cf855117ca14340e68e7a8bef3b242fb8c52a06b0aec07790351e0d17de2d884f71d920e041f4866b1c9a1c7c3908ba50d7e1a0c3558fbb0016143429180f517ca01140e68749047a16a440882150aa217da854c1bb1e1d429e05a803e9ce70fa43da8eb1008a1eac1c785b11e3e12747dd442d885a39ca329c4b5097610540738ac08ca3194432985f0a02b041c25d4e398cd616ba583c261160d1f4e08287d29b63041425e4b5387d20e7c7f8850d1b612d3e0748f4b1e0d123e68b852319d50c261fe830887cf16c42fd8e388613363c8518cfb1b1e0fa42478d2f0a460c246438b111c621ed4758804501ce100c6c883e70b623eec341849d21363622184cb1107d238c450387b51b123ac427883090089123e67d8d87169e2d4c6c783e9071e2c442018d910b62429c6439015008a1d043a287b70f1e1e141da839f1fe215543fb8521198a121c24750158182039c8548d8901e203ec6629015001542a60608b2d0fee002c0778cc4a14f0fa41c78a071b1213c418480450e821edc3c78fa3214e10046c550a79e96331426084c9024604044404309940e362407380e901ea331400584bb024603841848158a14b100c6c850a383f2353a3fec51707d217ec1df87fca14313f438e509f9ac63d2c661509d8cd613f438f509b89e210bc25c5099868a0c243e45097818213c408584b902ae39840494ac582022b1215ac66f05694096060842f2049425607b86891d392d7610a8b5c8f2735043c98cc0a12705a400c4d3d8a46145c69e448b8b6e122c3c7444d889a3f0a848c10d09710a86150828ea03b001406947938b623d2a1f3c3e7071e34bc80e8d90816f02dc3c947e78fce173280ec5b120393c6678c8f9ea10f118c0ad50778a1a16a2837c487083a03b42544eb389fa3aca834c76101ad414632e865909ad411623684b6a03b4074718502582160242804c0c11fb3042413080929f9f19bc1474fc78e12393a7d7c1231f5d1e2e79f82690c9212e210ed03d0125076e10e81db0f153eee1f3839f0f5e174a7c0c4150cfd3d262d890569e8b1e1433f4f31800600fa78fc5b10f1d3c6e2d887c29c53106c20b8e289d6b0d2c36b4425884a3ad2596c42f16593c6621d8fa29daf3eec3d84eb580be111273dc66b0b5138b60b4850a9b6310547ec4d038b6217421cdc50d0735320604b8017033931f639b882696eb1aec38c4b6d82c22d862918f6696bb057c7ac4b57830a0a8c18f8264969b040c07140db814a0a3a055c0ab01b52d062d981f31e212cee2d88ede9673121c079875c966b0aec6834b2d84c23f1a58ac3c11bb92c461e08d86833f071c0cf4b0f80c20392583c05d0206023a06dc34f01b604fa582c3c50782376a57fc0f518fd2bf60c98ed695ef065c734823e95db003c78f49a393b6268c2f789e095cf03ec6884adb83ea07ec6954ad387d203c45698ad79c6a0112569c48701e212aa567cd391bd61e746b04acb80260392563c26102120cbe1ba832e958b048c0704ac3958603ec07b8c7c9587340c07a8c808b87048c08080df01c2004c55e85c29583011473d839c957f0fa407782bb210e011255ec223025a01323abc80f0eae3c6255dc375070230aa55cc37b03a2)) (q (ReplayFast.packedGroup 6 0x2ebe0f682271a5208ea5cdc1f903fe34aa5a9c3c11bc51de629185171a8d0f9e1ba8e8c80eb0f9c1de8fad00e914ee3448d0280eb0f9c03a83c1187901d61fd8c5307ce0f1462780750ef214ec62a85fd1736002c5a9855f100e312a5cdc1cd0ac52d4e2d88c55216a2e9203ac77907ce14ec03a47838f621d4403e47318bf617f46fd407587d22f94291807518a616c43c185ce80eb148c1f4880510121db43c28eb11ec6011401d80e702f601d45d280c10e611e0e2fe8c548ef30f9c1e290251d7640ea2e6ce330959170634485b107d20e3c26d848320ae3e144008399219d0f9e29d83e90ef217041f387830a2e0e7c3d987b51d2a3ac4022851707d217345d780f518551e0e5a983f507ce17043bc87830a7631b45d48c6b216230921f3c3e90b822e6c28b839f0f663a541f3853b17fa31cc30090bb1dbd2ff61fa8b9b0b820fa428b839f0f663a5429d8c550c02432a5cdcb9b040a17043bc87830a7631b45d48a0718b204345a983f509ea3a1c63586831f012d4e3c18c4e8b8308040fc8bf503f214ec60383e916a6145c1cf87b31d2a07e40f687790c022e745fd85c117fa04347a245c187d21a2407b85c09e8b3a1c3418a49218d3a1e1ba84f502b20cac80a834f09ea02940ac8e8702852d4e0fc878318011de6862853b07d21de45a98517073e1ecc3da8e951d62011407385cd1856301c07d85b318be3eec62a86832191173630085cf0b9a16cc3458bf49d1b13ec7464b538f062e6c862853b18da1de46128b53200231aa5a9c01b0b6217f42af8fd118b22d4c5de4779a18a2e6c3c1853b07d20dd4102810904c20cbc1938683056e1de46008517073e1ecc74a85cd0c02301a3bcc01b0b663eec286819d002e057c04b81e9082a3d143bc50cf8b6217f42e550c5840207e48628bf4a19b042c84d50c989ea12ea862c3e90f062e6c0fc8c010a2e0e7c3d98e9503da0424130832f0d064324524c5b10bf6172a2cfc6010b9a167c52450c381ea329a694c3751a51167e37a859ea17f148c28b8fb297371e0c2df83970a760fa4500839f0f663a543b7877b217e0dd45cd90cb21a616fc1cb8a010c0243325f8cbb901d22e925cdd0bf219e0fa42df83970f0628041cf87b31d2a0e3429d81ff21862fac5f88b9b01ce04343008be70d1217062e085caa17f0fa42df83970f0628041cf87b31d2a14ec85f90d1218a434e62a8c6d0bf6434a862c60120024312868c5cf0b9a16c48688c5521a70fd463950d18d16002c1fa8c28a19f0fa42df83970f0628041cf87b30ef61dbc74a838d0a760dd408490c3219643343008bf120ee301a866cbeb20ee3002865c5cf0b6216cc864cbfb218f0fd460250c58c022cec63550c383fe2fac5f886012183010448f50bf83fe08045ef50bd84ba0a3a85cc4f121210876060810b085e087484d4f8187d217f42d885d11d3a201407387851f0212da85ac5fd1ea542ce6b5903519bd42c62fe85b11ea50c0607783008f073aec3c150ad8a4638c43d9876f0ef641de5a090a91edd3aee1e98fac8f071e0c83b878317ca148c71887b30ede1dec75d47838f0640960fc8bfa9ea71a2c07a8e9c8f071e0c0e6853b07d2158c62a8ba50016281c07a868b1896011427887450f0a19fc20a8bfb06023e345dc4301808a1d243cf9035057608547a983008f07006c06081cd0a760fa42b18c5500161a2c5fd87830f6a3ac402280ef01f62ee46258b5380ba40923c1c01b07d219fc5a9841504a63bc45dc80ef05761e0a681c5fd1a05429e27a810b096d41de0ff8be49d772f948568eba967717f459d4ebb97ca16fc75d823d04720dd4108504581ea01127fac2051fe93f4634580ef1d39158e1ba85629e4b039c0224f0f8cae196438f4ee58b6635a2764cba9140e3162052c0a502b914ee7928ee50a7642d479283e90b7e0e5c500839f0f6a1cfc3d9876f0ef63ac47e89045008a0e04073907709fe057405a8efb1d920fa47878bdc9d930e04073815d0b7e0e5c5008ec901822e6a83bc38121622f92822cbeb03fe3b246004fd18a7642d41f485bf072e3c94500839f0f6a1cfc758838120ee429c82281ff04022f9c7e88bdea08b0e0429d90b51e4a0fa42df839714020e7c3da8eb10e7e41dc85384ff008a039c0ae80b521660fd482250b387d22f9c787c1c11e1d429e1f48be5189607fc0e084f7008a2d840738003214e057283bc381189e2fac62c8fd103fe30940228e4d01ea2ea2792d0b30a7642d479281f920ee16c46025077871e0fa41c0853b216a41dc28b839f0f561ecc74a872d216642f479281ed047e06ec85f84ff03f242e460250bf98a616c42fd90570b96167c62686830cbe13ac39050bda16614ec85a83e920ee145c1cf87ab0f6e1ecc3968e951e4a08040fc81ed0a2e42d41c0823f037642f45fd8fd107e230a41208c1e814b02940ac50bd9896317427f85b1217317ec2cf85cb0cbe1a0c39050b38a7642d479281f9216541de29d90b51e4a40ee0fc8c009fa31c7427f8fd108da402a792d03b1e4a41dc85c904587020fa428b839f0f6a3ac402280e709ee057485e85b118a6411438e50bd87d2145c7dd86830ca541de1f48f250a2e0e7c3da8eb1008a40ec85d90771f7542ee2d885b3180942e662e85b1216f17ec73f4f25a07614ec1c083e9071e313c63584ff0e3a16c47928c5907e6) (ReplayFast.packedGroup 6 0xff46f0428d82464192141c60f0c3219645ba427b8246039212ec0ff02a5051e03a840300ea0fdc0a3817700ea0a0c12e83fd04f60a340dd81c5039638046fc8b8b171a377c74c8e3b004a01343da80270e7e00fc05a8eb2851b09740a38177051909760a3817700ea09ec700825d03962e2c5c6879284bb09742b1827a84bb05dc2448147050601d46b485b31c0208541f48df917162e340058517206a3eec66e869104ba37aa141c14702ee0a0c13d81cd051b3bf47004283828e05dc03a82231c020e042008283171a2e2c03a814702ee1e4c700427b828e12240bb8d691c020e048568d40828f01d41fb827b00ea051c1fe848902ee0a341c086510e62081411d473180ea10043e783e9071e1cc42e18d650ef2002a398c7cf07d20e3c6b28def0016107c66c4651872e0f543e785b10b7e0fa41c690bf13f60e7c76f87ab1bb617b43db83b484f73aec0a3848904f607346f18efd00ea10040bb8c2b0ca2170c3fb8ded140e32b2328c3e9071e37d466f841f1ad509ee03a81470802122413d8381047608f40dd81c903a213f42df821108023c3c3288159064a3a82328c3e902463a643d78b6d1679127607d80ef19a909ee2d8817700ea0fa41c78d43171e148c71887ab093a2e446fa8f4b1bda3a1c66f414780ea0fdc0a38075042a12243e7817707d20e5c1c7827b051a3d141ea8775001619445c08b830e62100412e87788f9f16c428b85fb1dbd1de66f7866d1bcd19463288d648eeb08140a289c10bf62e0c5c087928e6316c41f4800b206a42dc66c428d8b621cc476f85171bf509ee2d8817707d209ec1c090bf073e3b7c3d985fb0ede1dec6b290771f6509ee2d887790e623b7a0a3cebb028e073403a8223091209ec1c085630802002c141828d0eea13f4787477580ea048c3ba8251049a03923bac79300e90a3610a83e9051a2d2c81a8b0a851b0fa410a828d0f2509ee0e68075042a05dc1f4838f0ac609ec61584011ad637d433685c31bd919b612180fb1e0d0a365a3903516110a0e3368f3c84f730ac1f490b2828f3aec03a8215091205dc0a385231c621dd43d98b471ad62d2c3bd8e7308022b3c3d7825d89ee3bda0a3c0750b7e0974108822f0446087c24481771a862cf459f84010f262cfc13d8147024603fc76e425d80ea088c10a848902ee0fa412e85231c621dd43d987b5168e35ac5a5877b1d6239cc1c0823f159e011470584f701ce029212ec07502ee097413d8283051a350c3c9c38109fa3fba12ec0750446087c59e8b3f15720a3a0a3c5b107d20e3c59e8d3b19820a3c3c98b4f0f56320c33f80bf021209740a347759c621dd43ce47af8b620fa41c78d2b17fa38c2244c48903f201d41fb8d688b3f0e0411d448980ea12241fb81f907fa167c328c3e90a2e0e7c3d587b70482357a2cfc1f91ac9122603a83f702ee080455d81ed105a2e6a0bbc07507ee12240bb80750a270ff458244a78db61cc43008df8891301d4201848902ee129c6fc86011dca39fa253c1770912129c03a83970b6217f459d851707fa0f544e0820500163d4c7e88ca70fee3362253c5bf07d20e5c1c68d3d073e2cec3d98df91a823a5439686010382167c4f282331325122603a84030402002c1ba81f903da05dc03a823f037635946b487fd07fa357a20fc48d01de1d72180c68b1a0505de75d807502ee0c041e083fd0806377a180c17700ea0fa41c785b10912073420084a7060217041fe83c1083e375c5a7880719390c060bb807508020c02253c07503f208045a3800b1ac62d2c1ba8de30b82087c1118d611f1213c47534183840a060a244c5fd0b6205dc03a83e9071e2e6c20083010b823e0429185cf10023d2c1fe83c1083f2dcc5b78cd31d0e375a180c3c107fa37620bbc075175e1ebc20f83010d12281c24484db09062b4c25384150806337465580fd00ba05da180c41f0f5e2ebc0e6807507d21944102800b1f0a1a2c2d98fbb0a1a0c0455a84031716144a328c1cd00ea0fa47c285630472002c10a8227206a2e2c5c685139bd63a1c66e448980ea100420f84031be5107e3d78e8d00ea2ebc3d78b3b0a1a100428985210bfa16c42f286db07d20e3c6a386c11fbe0814005868b1ea6340c40088051c7e1ffc245878f0f0a1944244867f083e1f3c39b908516893f7e0e68ec1157a1b5c4f94f63853a3f7a743c4f11ded351e03a8baf039a1ebc59d850d080217f42d88de516f62df46a384f11ea6002c1ba82051bc6060c7f747af80ea07e47c28075175e07340f68401040207e474386890f5e14340cb800b1ac6098426d8483190a10742534e8780ea08040fc8d6100162d1c5a584f106ea378c80580c31fdd2ebe03a8baf0d122e6c7438f630a463eec2d98f85880635a27b1c075175e2e6c74384031a812ebe03a84031ec62ebc03a83e91a8238c43da8eb1008a37ac5c58b8d09e2201c77b8cab01d233725d7c07503fe2ebc6a04f6380ea0fa41c785b11ec62e6c59d85231a763e0669c8b3d167e13c44038ef719062d3c6604f63880201d27a2c3fd00e9129e1f484a70cfd3a3634483e9071e16c42fe8d031d3a2004402878f0f0a126c33f47af87d20e7c3d790ce9d0f1a241f4838f0b622cec68185231002415c2008d3a9a8f351c6524de386ea3a8a6a3c7f71fea335c7e8800a9a5340d400542b3856616a25fed09f0f55)))) (q (q (ReplayFast.packedGroup 6 0x15e20d841715c6030401983e9097e3e0c2748bb910f203c400580450e921d043a2877b0f3e387c3c2839f0a1a04c41038be517f614540b0903520060aec02b8f0103d20cfc08f85bb0f421d92098c0c109d221e40058f8317722b8457285db0d063afc0ad823f026204ac705430d81820f2c2258c4d1daa31544fd800b04120dd418689c1136a08fc37e85a5138527ee1f489a181f62b5c416487982120dd40ae482d8d1a3ada186c2090212176c456809301e20c346808bb8889713a422545e3979e10bc08580c109e239342f1837b14051ffe06f80e3024a1f242ec437184120dc23d9c0150a4231a216ac7b305aa1ff60fa8c008f9f07ec7d947b385aa07d40fd87b317f63c9c75d8bc28f670b5416b8d590a43122400a8774893713b425b42d585aa2f2424d8ebb1849123e5ef81f117e90f9e08483e685ab126c29082d502122f5216ac49b0a42123c0f68bd515de2bc41ba908d047606a43d98261158e0c9c350834d05aa02fc58347b397d607c4600448f8936148424747af962607c458b47938392382c05f907c8a4300543ba8521039a1de675d85128a4307b429185208eeb3aec5eb473180ba0e7c1ce850d082a176c071830d012d19fe6b781f11a89194e675863983e233d2291c5371fe914868468513978607c45e2449b8016122c627826103da07340cb85370911123e00a8c6889172f940f88bfa89130054628443f89360e7220fcbed03e2300a0cac195047208fc1a3837d070d10365d28a0718950c0657f800a8543088415042fb8cb6195c2d6406d80da01120cac24b049e0652159c37710590a86112828e84b30e7c1ce850d082a006c1028261021e3202113c3d3210104e60328628802b005409c83f7044d08d60e08f6e844f01d45e281f90f9e08d209cc01500ea04e41fb8bd4827300541fb813882ef382c773416587a63fa209cc075046a01d40bb8b9902ca0fc45e68227178607341f48259039a01d407380f501d22f245d88205027208fc286837716762f6a113c2270469076e1f88bcc82cb01d40b2417780ea0fa40b283f1179a076c5e181cd02ee096602287410e8a1edc3c2839f0a1a096212fc3d309ca102212cc3b50aa20f4c2d5417780ea05dc11ac3f517b105de11a87b30ef63a5403a8bc504b208140bb8b5d1ff909661f48bc901f603bc1808bd117622f6c8368f3309e63e3c329423580ea0fa41cf867f0a1a10547fa8bc901f603bc5e88bb120da3ccc7c78db083b701d40b2806907d2148c71887b30f6a1dbc3bd8eb1008a089c5e285b302c22d047b78fbb02f23e940d181bf05f618e412c833903b5089e1f48e310f6a3ac402280e70a4616c459d8e731f762f6c5e8868309e612ea083c2b7020d05960fc8bc4828f092c1504139839a065c57680e3060e08fa00ac075002a2f3c11387cf0a25005600a80751a29041e0b08fa4802b01d41f480150376073467581ff16c2032e0b08cf4802b051c201848f028e01d43988d0f044e0fa41c78d190b6204e400a850d073e1ecc3d587b51d2a1dec3db8f1f1d620ed402280cb1b3a1dd2065c0e7056e032c0708cb8802b01d4113801518fe281c68885b107d20e3c0b2820515da10046898b4f1972041c06f401580ea0fa41c78235009a00542008d1319ea097c00582051ff9097e20f866d197241b4688423580ea0fa410a8cf5046a08147fe8ff502be14347aa8f58846b33d410a83e9071e002c81a8cb920da34440e7c66d02c71004689413980ea1cc46878147044e123c68c83e904be31fc09c81630a1a0e7c3da8eb104720114102818381ea002a0b1c2270b6201d41f4838f02c6059600580f5008a1d043db83b50aa242c473d8d1a82c7081411a8aed032e0c5c183840101c6344c5a78cb8827316c403a83e9042a33d409c850d073e2cec7dd87b30f6a346c341877b1d62079c02282b701ce03d4244413980ea33d410f82150b622c8c5938b2516420fa41c781391a262d3c65c87d70522060c00580f5008a1d243a087450ef61edc78f848b0f0a079c7ac8fa3081a0e7c15c816502c610fc29081ce84bf01d43988d0f028e089c2478d190b620fa412f82b30a1a0e7c7dd87b30f561ed474a877b0f6e3ac40bb83b5008a002c6ce82eb0eeb079c67a42b3891e006c03a8147044e2c8c59383e9071e3fd467a800b0802344c20f866d19723444099805d020a12440718daf0566346c11e837d02ce00a400c42b38d161b044d08a83006e21e421784710971097e03a8d190b620fa41c7821519ea097c286839f0f661eac3da8e730ef63c7c7588d1103ce011415b80cb1e6632e212fccf5008e087c10a801b1a322c8c5938ff50272002c68990350cda32e468887d700ba041412f9093011e384c159448f828e01d428983e900ea1cc4687822719d638c43d587b70f661dec74a85bf091e0ed46ce8b4119e9089e03a82268e630ff40a3451388063462244c00b040a0ddc195413996462c9c09b81391972060c694422783f233d20bbc2050471051e5e7807580ea0ff40a383bd02ee089c582871d0911089e75d8075044e0ff40a381770b7e144c1c0866b09fa08f40e6840307021c7c390867b047610047cb865182b20c94108451387823782244c3c516a5089e0a383bd1f5a089c03a8513028d089e03a8223044e12241c084fd0cd6100479c44899d7601d40a381770782) (q (ReplayFast.packedGroup 6 0x14e42948d17001e16c41f782ab1a3617f474b85cf01ce03a44008cb91c7e038c0838cf48917014c7bd448590563e82155c4ef0cd612d424084770d3602a431480c5088a09dc1558f3884cb09b43258264887f003c2224265854e09b413282a30b52184c13c856c861b280c15b80e4860714d418642bd87a214d41d242b990223f82148c00b022a1a4412a80e1056e0c0a0dfc7bd0f9a1332036c1ef162501466848b0700a201b40df409f8b7200941e083910e821d143db82430f1e1c8c3c283b51f4612141ce8555013e38a20dfcd17004a0fa479581351a2a34445928b23041200cc1e083910bca194c67a85b902c206fc07380f119723db4689861909061eac7758731042a003458b41bf878216e421f87b9076a15547d183e9004a0e440228f7b0e821d1404f82430f1e1e142428e29073904d600583e915ce404c3a083910bca04ce200861880db01446848b0700aa208c68b406b8782147c2a981c11f32090202ac3c1001607ec67a822719723ccc08282b70922208450140519a1201441e0848b18fd01466848b0707220f040128d1700a2082463f83e9141218e4286839f19ea1ed40b08eb10e5e01b47174051804a0f041c8800b18fe2c8c5908b2501ea0fa40fd8f2b202634543a487410e8a1dec3db8785076a0e7c1ce8cf50aaa14947bd822700d632e412a81ef14061e7415b82b9057a085c027805500a2039440d8133026a1ca47058291037e09940628868962f08ec11c804d06922dfa172c05d169905e60b085b11d2a1dbc3bd85d302f20b945014b138576280a583caf307ee342257fc0251ee914ee1f5853a95ef38ec797824095eb1a248674af387820052578c5530bf60f0c0e085191f320ed239cc3c3004a070439c8e9083870a740e1475783e21d5a3b8c7710b9d2bbe0f88d6895db03bc8094acf87da379a563c255142929ee2dc816120f517ce2dc85f30f391e4e28c8792940705848474a01891a03ac15d81610b7207bc8038ea8938309540bc49b581ea0954818804492f73d543ce43a18f0a0e82225c0e91995106e20d80f7089510fe1f4838f0e861eb43e1843f00890976091825c916313c454b48ab98ea03bc07d8c7a90f72cc4599828e8fff012c07247fd902217c23d9c0e501be03fc16747a18d6640523c9c1ff0b6217ec74b4757808a38943ce473f8d564052358c6a30d61186667a8d111a26090c68c448f8c32395a244c8b310f6131445842ff95b6002a0f5c42700be0242052c261014903464be8a7b14ea16044bd40a580361d5a04ac0d101aa00141f081e880af00545eb8015091e309c02b803107d202545d580f5008a1d043db848907ea0fc46378241188902560528015091e309c02b83e9003612240f58c5b01f601143a487410e8a1e7c70f8785073a105427d80c11de22efc60190030576013c7808095022e094c0ad835905fd07ae2448015091e309c02b83e9071e0fd46378c030b7207ac5df80ef008a1d043a28f4b0f0a318c1ce8415026107ae08581ea891f00545eb801500ae31442478c5b140e0f9c5d5448f802a00c405282050e7e314220fc31f0129029602b80310ade00541f4839717da28040e08f6702c2300a02bc01500ae00545eb848f002a2eac57a8af306ea01040f6803107d2314420f873f18b616945df80ff09f6029483a877921191cfe27a900b016a0fd463783f1188a009412087c10e7e00fc0dd908c8ef3072c0e2828e8eaf0e7c1ce850d082a32022f1c0c1165916ee17484ac891f00545eb801518a20f9c02b441f802a107a02bcc2703ea300a018c48f0f6600c402b83e917523b2462c880f083a07b407b87b11c66313c1f98c6109063e422d2c80f0f6238cc3a8841d0eae014c8378117201a01e2290c1fb0015123e0188bd50062015c5d487b307d20e3c62783f307ea13d46308c6b1046309407a848f008a1d143c2839d082a12dc60081010b722d3c5de448f8ffa3092245cceb1a2218e4503440d840e16ea01ac48f03ea07ec5ee403180ae148401883e9006a1034286839f0916281c2f183e90f6a3ac40228ebb10461692245c40d0a6e1de2206c035081a281c24585e39d762f42245c03507e62adc1fa8f270bb21ab4353826d1cd63aec5e48bd917862f4c5ed82550d820f4c508440d83da16ec3bc40359d762e62018c52100ae122c1f48ba5081a00c4286839f0f6a3ac402280f51046002a018c40d179e2e941f4838f156e002c5fd80f5008a1d243b7879f0bb21a0c2ee820717ca09540b0830302e60aec0188bb91ef6040402787fe800305cc000803500ed122e290805703da122c2ddc1cd0a6e2bdc7f345a581ea2f2220bc279082d112e07a8db48837324c07d8cae882f09dc11643cb80ba03f407142d58a1a3d9a06bc0d7000a07a2145c28b0459089e0b08abe80af0b541f4838f00ae089c5ea83f318c20f2c62c84fb018221e41fa8c2518d619b460043cb885e429a186c2090bb9089e02b8c4e8263042c83940578f660b5402b8ebb044e0f4c1f98fe907ea2f445e98bdb17b227ec3608bc90412047e2ef8e6b138d015e5e782d50f66178c1f48c4b023e002c07d80450e8a1e141ce83e9023e002c07d80450e821edc0608415061a30f402b8c4d13f63c6462a411f95c22b94060820902120dd443c8153047e08ec26c84fd06a631543c98bb901e22b4c45b86f91155) (ReplayFast.packedGroup 6 0x10bc09845e78bce0ed2598c3e9073d2cb61f285a493af06144eb41a7834e0062593c62f0b0a198a592c38f07ca090a124c0fb106d091e12382490e5d2c861e280148b4b03b42d24b1789ee1a9c25c4b139aba0aec668486f90de342a54fc34b07ea1b6230fc6110c3e15324cac57d1329264e5898a9f132615cc4cb4a9f8b1a160454f4b138b2615e42c28990880f0fd420385af0b4e07242b64b07850a09dc0eb823c90df21bc677851f1a1921be28b851919d1181633c85ef0d861814425c815109514266158ce5057635da0b5c1b10a1205aa433c0d71ccd01ce72f848080e301cc038886e80e7219c03988d4955b364c1fb8c1a93af0a8c81e499984960a8c147494386aa3c821b1c7051cd50d7e1b1826f06bd24ee3768a9c91a7234c4e8893d09962782469c8d31276130c4a148d3898a131c4eb47918d7e2ab43c88a4e8fa7266446946bf8d7e1f4a1d0c3e9074106f600f81bc82f3007c0bc429985320cda57ac3eb15e92b9e1c88f4a956f10bc84b4145840a0512559c3911aad2ac61038fe694a30f9477042c1848a0b022cec56f0b39293600583f7184d29262dc8f5f04c90ae6132855305721efa214c4291ddd052e00e843520da391c0a58ef09383007406084331de123661c88f1e91a734c46be48d1870242823f2c39f0fca12aa453c00b07ee308a3c5c01d0f1521a63448ad2904303dc71b8efa900703ec80945d586a617523fec791155a1f5e3c887d68fa71ff455687910fa51ff637286ed0dbe29423ebc6f915651e4637e86e90f211f4e37286dd14991e4637a8ab087430e84022478b879a3692082c105096d1e0e3538b588e63393408585ab1cc2426a394c20101ea3a5a2a5c54b0bb11c0621a81308cef24bc49586e712290b8e45382e30cee234416d88d28cef0bb417088d88cdb19b433b8a430dda2a6a34dc1fb03e2352233bc6eb0e02294a336c6fd0df61b945234653803609840ce40d78ec21df406b415f803e07340af45ab821603045ad4555849a094409180fd01b90c9e08483268a73092c1288e70864f0934125837504120c9a196c2090659093e10381cd0a6e065a0cdc6b3212100ae12782510055033e08080ce82f30a0413a81790336081c0ec419b849e092c2a1819a8003000c0004491849a094409180ff01b90cb6126824b0d66043419642918a6a0a4212cc5350bb107461618fa4839f05844e041bd840e05e6127824b0a8606720afc24f04963d3209ac1f103f62d0a081c3e903ea011455f8741000a387c80140cb83ea19b2052c3ed07d2370204fc05d05922d3202ac01f1ea10146028805501960e4468a82650f72029400581031a2e16ac68883ed013e355c67a410395e20fbc57f8ceb013e14e468840a59a2a09943dc876b072e032c0528d171e6a14342a18ceb038207ec7b78cf4814b345457885fb0abe33ac0de8d1080ab2c9c591805101960e4467a85b900aa1554181852519d6194c68b8d1102c20fbc04f8f1f0f223bac40087410ef6085429d90211406346c07380f1056e0ddc65c823d1e0607240e887d6813f120c2438d131ff632e202accf50722002c0fa80551a2e14d47048d1107da073a02accf5001607d42dc83ef00aa3444573869120421d2474a85d30a1a186202ac3ef19ea002c0fa84351c121f4c286853d0f5205e4675405181960e441d785e51a120f041f480151a2e014400d820719ea015468a83d50c72154c13289bf0f7207d43d68d570016029412c81031a22121c65c405580a234241e080151a2e032c02a8491013d0146593805119d5027e68883c1002a345c1f48b251642032c09a800b19d62b9c00d8537040e07340cc8cf502be07d404f804480ab34241e080151a2e032c4118f2700aa33aa0bcd01302f21d2231cc1ad201e15240cc4619803a10cc1e883aa8be31ff43df45ab821e1acc21a84bc8b33150c79a4555839a14f47fa453984c2043c74d8435012611c425b452587a23a6a291c1cd0a7a38e2248c1cd0a450d062868370860310ac25a42679e5e09920b1c783073904ce152878a819704cc1d780cb160a005468a8d1704821ee43a187ad160a058c1f4839f0a1a33d455b800b0602086e0fa804482c731fc4078d10819704cc0658163037b124c6848d150aa60f0c13287b90f7e200c408872d1ee2345c2d883ef0bf62bfc71e85f1068219dc206850d149216642cd85cf0c5a1b740de81f904021a54133821a881b007c77a416382660e4468a8d1104ca0fb43dc8cf51aae120c0b143a187421d12099c13301960f0400a840d1a2d04ce68480cb081a345c63f82ab07de33d40fc83910bca344477d81330e810ace10282b2855714f43f740cb99d6032c1cb8b2700a1032e0658cea85230f442d5413788563dca083c5ed0f39032e684865318fe0e440658d1107da3bec3a087b704ca345408383031a2e16c482b8162820f31fc0658d111df61d043db82651a2a1d143a787490ede03dc1d785e5022a041c09b8d1684cb009482a413798fe002c12a83d1057a10541328cf500fa23540b0803d02e5041e63f8d111df61d243cf874107da03dc1c885b11e3e415c2438d13197204dc14840cb98fe00941c8842b020e34541e181c115e23a4468b87b90ed60aac359906b1972014c0658724855731fc0058255019605ca083c42b164e2c8c63f85e507a21fbc15e83a70a1a))) (q (q (ReplayFast.packedGroup 6 0x2462017c0ab1d1e264c1c382a504d20d2c1a381ad0a12252c816807f010e395479f846308e621fc26b802f040e08e2017c34b050a0a2412586b9055205a429590930a16157401783f71a25265e47588f9093e23ba483cd07197e03cc68f4509854a19c40d6838706960a1414480ab04d23a3c8168f03010e39540b58f3f12963494483819503da06447498cbf132e1424683868d15a62c4a4cbcdb3057635b2483c8e311ca1b94474457b997e33e468382bb0af5142626c854f197e2cd467c41ad870e0d1c1a5833101560a941348e8f205a3c0c72a816b1e7e08cc0c581cd13523a144a58965035a181447a88db11ee142447d46058732240c4608901120e23743728604835b06b448f88e1124a1426372850893270a9472a816b04960db44c981cd165e1de24c9c16b13260bec5974993854a09a472a824b06fa059c4c980290355264e7f48bce92fb2c146e249659b423574589857b83ea22a20beccd11b9a03cc6d0416b81563cfc152824b0ade05ac0be86570c86397c23a847304d23a3c1b6838106fa1c4425c807f0ef215ec493c0e3197515ee2bd88f5112615f40d888f28af715ec44e81b10b06249a2bdc5950af606c444d496191f2236c17488ac81a3264c068897d0afe165c4cb46bd8d7a258444d8579113925862c98fc88d7b227c495857d125104f61a4813c8d03135c43f88a6876f160444b42a988261a0431441998cb20d2c0a3417d833205f40b582a5047206040c88a6f0d7a0aa40db81ab12c20edc4b1c14d018925860a480c4876f05f40b581990472064435e818114de0aa41428b7f01560382154c65b0ade092c0a3837d06d60edc0d582a8833306640be822f13321af43258e8f12c2164c2c089eb0082249a4b0c9630af2226c020896092c722740208962833305f40cc89990d7a192c747896493330d1c32d81b5028d25960cc822f02fa15bc152824b1332266c4f689650afa27ba4cdc99b14ee15f402089289337010444f49998cb60a84721499381a225f45548583133506660be87a9033208e209ec0e30279252e1a4836b1e0632ea4a4c03b113d06b60d689e6833305f40cc816b0ade06040c88207124229bc35e8aa3129206c42b5c1ab076f0edc2b58403005d25260cc80ab14560a947348aa705d629343008c2b070203123d4c2a50f5105f60cc816b054a08cc0c5817d13ce06b43d4c14d010a03120d6c041124105f60b5818b04660664152824b13320314042817d0692264a0bec16b054a266406280851e7e02ac0c58233135205f40e281890332092c4a5865b1c2e0df41a581ad054a03140428f0300d215bc79f85910f5211c422e88f114ae29844a48a73197618c405084cb09261f423d4c2a5018a1ea453281ab076e2a823d4c2a5018a021437d8c2b137a2a8420487a911e126f61fe901b18a9252e0b582a513320314042818b046606644a5499982d6062c1198199054a092c1b5814d1327385c4a5c1ad0af2278c020891c835b43044f2419982d60a940cc81c5035a0dac4cc881d8c1e0b9e0608268835b066411980ab046205ac0be81c50312143479f82a50496031403f8085135206b41fe82e708e211841e489931c2e26640718659027a252c40e8571125227b45b08a2e93270f241a4834b06da3c0c1fd84d700161ea443f89931be9252e2c2881d89ae207443f8cbd11c520763d4800a85cf143440e8e1706923c0c4fe858b0b0a26f450f894b11ea0b9c65b49fd8a1a27f42c389ef14ef010449549fd937a23dc4fe8a2103ba0b9c67941ad854a031403f856f154220740d684031d99207640e899514ee161453a4aa1854a031403f83d507ee3b320ccc50d02d63cfc4d48bbd0a1a05ac2b7819903021af455081ab03620edc01783f707a92a86550814083332a840b58199003605020ccc16b0a1a06640b38aa117be0e1c144819497bf1434125837d0cb61af25dec50d14dd2ebe07a88aa96ff05ac1528181031e1af432d8147036e06c4536801885fb0bf444888a105d2223217ec4d719c2234c17e82e712e12d86173800a96bb224c2c688f6954305340a4836b0a1a05ac05582a50d7a196c0a381b502ce06dc11c818f036200640708a6d84d2185403349938cee17fc6f9416b932605aa4cac5870b162aa20b5c2a50ade075c80b82a51caa184c15389a50ade1af42b48a6f076e05ac0d54993854a405c03f8087054e26940d381b10d7915de4948577113d153e46f88e50dce23a21a2c92311c20ba445a41b18362153a055c2a5068a02ac5ae8e548d7b264c7088aa3132a2a822a7c1b703550b3e02b8c3481570d141528b6116fe153c167848f0d7a00a4055899187e62f3a4bcc1c30c5a2eba4bbc5770b1e29d22c4c58912ee15f42ca8a6c92ef16244bb857b132116262b885890b0e25e235ec2a5068a0b3c30882690d7a06aa5d7cd050cc12eae0d981aa96ff2d74747454f854a0d14167854f0c223aac1344b7584021a4445d4b6181822d8243fc87f16ea2424265891a96eb131c262890e90ff220443f84c311152db6014821f00992d86152834504d22d7630882ce96b700a40264b598d2203e420e890496a722cc45d849f115d050615280c481570d1435e8149028202ac01480190036031235ec1670d792d3657e89a48357021c83141a78356069a5a1c00b07ee302259dc8d910012cce3448eb68263) (ReplayFast.packedGroup 6 0x5ae152807f14d904f60a4813c82cf0ba445940478dba246a00cc2a5008e39540b3836d0c22101c79f89a51df23984153801908e21c5c0b581ad0db20fec54f83d4835b101c152804702d6006479f89a51df206961f9819587f20f520b5c167008e0a9472a860f04960df41b689a5080e382c0d88e7a82cf101c0238e61054e14241678019205a11c423080c1070e0d2c285887f09ae348a023c40700fe142428080ab0182011c1a4813d0093100409f4047808e101c060801908c211c40d2865f02da01fc2848501059e05ac0558f3f054a01240ca83d3001606dc0d58b4d0302059c0d6819910fe135c0fa82010bba35ca0dbc99915fa16a20cac4070182065411785090a020b3c0b580ab0af5065679f816b059e14240b681a50156006428084070182011c024846108e206ac0c08167035a0664340887f09ae07d46b84047880e03042848501059e05ac0558047009308cc0e6857a808f101c06081a50cbe01fc28480ab008e3b041038195009204f20cac4071e7e3be40608509059e00641de816b032a066401481b70b5200c4685419581821184238824b10fe135c0ca8d210b5206c41be84b70636142c6914195956a2e52023c40701820064230847100fe021c28482cf01560a947ae840b036606540cc8503008e04f2281d05110fe2caa205c2a51eba08e20d6c88d115e06b445241a5880e142428082cf003205ac0558f3f08e211840608475122e242c48188e50a2a066449984c30816182431d89210316227c2818387028e1b6c32d833d125624a442485eb034a1fec2ab4503922e242c49984c30a062392205c509059e006423a8471122e11844858515033224cc26180ab11ca0304280840b0a070d2434084d70f4d102e16780ab0a12006423a88e50a2a0664499867908e2245c230890b0986091479f890308161954060807f054a0e1c0a386db0cb60cf449488471092206c3ec8503103e24844438f5d169a062c09e80470471145616780ab0a12006423a88e51e7e240c230890b08e2245c060807f00d20a140b3838703561b6c014813d110e028440f84c50fb6213419e89330e1224c431b849f0fa1101e28482cf003205ac0558f3f054a092c80b82691cd2101c0b6860f0c56190c3258471018a0dac0a4838108c23e243bc81a116da1454295856d1262221c48588b91242245c47285c90cea207c174849f0faa1a5a2b6cf6311222284446889705d21bcc615452b91fa240c44a89050de625e228ac16d045e081c28a89031182098c44a45158a2a24ac4988921122e171424f8c5a8a2b145413188c9119a1bc44bc4515913a226445088970b8a1bc424f8e048a131404088c14d02211406055850100fe02140714501854a03140558149029a038224dc0e70266106a203c47102650b3e07382cf02a2101c06081328897030480b440781560b3c0a484070182106e5d788ab01ee112a203c0e701c10b3e16782a5018a039c055807f01c50b3e07382cf1e7e12dc65d42cf88e20062131c1a31ec506b60d181c3053a18c47ee402f914200ec47c402d91de23dc37988f880333cfc01786490032405c04284bd005905f645788dd05d22412016c019202e030401640dd9c1616ba016c02d0032405c042807f010e00bc32586430c9205ac0558f3f049603741b68e4102fa038c483417d805e192c3218f3f049602ac0b586490032405c0438085005a03741b68e41075610240be8409132e379a0bec50912f903761c380dd046616bc1c3834b1296142c69240dd868e0d2c19883ab0bb6252c295850b185625843028344805b00bc32586430c26183c1258151005a16bc2d38e0b03920db406e850107e2101a06ec3ff07f215b2016c01902d60544017864b1e7e405c04383ab1a1600640b58fb3005e192c80b86430c9218ac307802d00cf0d1c0a381af175500b60a88f3f015605ac03f8085124e11740a8802d070e1b6c3868fe900ce23b447d88f711e223ac46d88f90caa102c33986610a2a091463e40678a122c12016c33106960db46928677005a1814490891f0dca2492016c8fb0dba23da00cc02f054a098c167802f04c60a9405589630c2a03140a4801901c2019a00cc24b054a3cfc055816b005e183c32486430c96098c4c981ad018a05241b581470ef20e044b18e930c22037424d802d003208bc2ed817d0a1626a44b2417d82fa01d420d401982ce08e40c78018805b102436982210472063c103802c8937092c15280ab005e183c32582630c86258c79f816b132606b4062814901ba0dac0a387790702102400681b31d82081c016849a935332cc6158e0716b2380a4c9c2a512c604cc167c151018900be1528269018200ba016c24b0cb206643bc8b6d005a0b3c11c449b8d7206b424d802d028e2e5c5c98b0d16c603cc285402d838a00b411c897d03220eaa24dc24b17061de40a3823916da0b3e0c88e93059d00be1528e55005e126c0d68473132506b60e685af0b5a06440d649939e7e3a3c25b450987fa2f3a24dcf3f1d1e00bc24d816b1a2906b64cc8238805f264c0d68387068e0a9472a8509005e16bc0c88238933726a417488e5117e266c44849a9911a229445c899b834625e2295c6b90a5619dc4cd8d9f1499266e346868b1b9d19de49689310dca24d2295c6b9185637445ba8dd48a1719dc28586f70dbe246a285c9310df6)) (q (ReplayFast.packedGroup 6 0x98c0248199028e142c59b404981c601245b64263877a015c5e783d3079a21ba129c16300320c5c1b2837502fa0c1c15280c500fe2ca40a380e300922db45e84049809204f2106c01906ea0a94062826102fa33b20b1c47102fa05a400c816319fa0834107c2a5018a0984673420d80320c5c18a83191ca606ca0b1c47102fa05a400c8315062e0c6405a83790182058c6c48aad0366011c6c786890b8e2a5449684a11511068e1848c0e82c70de455683bd062a0c5c18c825307a60f3410681a3008e083c6468d85083a0f940208162841f0de4556831706321a241078d83191610740208904841f145c1fb8c0a841b06cc6cc8d971b02145c4f489e70de627620eccd9903f23542023c37d008d06ce5a981d90366277a0ecc4a5094627220dbc1d9036e128c24f889483b3260c4c684a1114106de18d8896836712844e7417d80320c6418b817d08d212f20bec019062e0c6425d416b810e03120b4c01906320c542ed40ab8de62ab2023c92311fe127c488401980320a940238285070602ac0609017031214040b581a682670cec16240ab826600641528047050a0e0c06080ab00320a940238285070605240a6815101c2126a0b3c2eb209904ce1528019008e0a141c286db070605340558f3f0266059c0b486830366240c44a862d209220bc40a89011686181c0be85c51eba23fa0d9c2a50032011c1428383029a054479f81690d0612e40b38133070a1b6c2b681b3036d070e41887f509bd06de0d08917122a225c28a882f0ee6070c0b6844a8367127c0d7cd8903470fdc608416982ce04cc1528019008e0a141c1814d034605a40d08f3f119a241449888a1036606bc2b681ab202e05b47b141a3854a0a141c18149042a2d6c60a8ebb181d059e1528019008e0a140b3838282670a9400c8047050a0e0c09981678c860b9a099c133054a00640238285070605340a481511e7e098c4cc8b5b02ce05a60608e6882cf0e1c25c8331059e22642c2889c82670a9400c8047050a0e0c32582e682231fcc26e4047803202ac79f82a5033206dc1a48133068e0444023856f02ce190c1538e5f08c61c5438884750d0212e40ec81691eba0cf417e859505d222da0b4c56f03b208340d1816901321764107420d881616244bb889c82cf011c00c820d02cd0cf64b08b42859f163449182cf11fd0cc64818931059f127c608426384c615dc490426384c622642b9889a84c716042c6891c82cf011c1a3811102660a9413181671349098e09983470222011c53786bd0ade0064152826304d2184c2b483fd07e2303a131c2630332006423887170689098e09983470222011c152903d1cd200640b3820d14de1af42b781a302d215aa106c56f1c89068e2b383fb0ad1059e2b7818b0d7a397428283fb0acd011e00c804702ce0d1c0888133036e0d2414481990496068c74f8cfb081211840b2858e8347006402383451cd1059e0a887130711011e1a38111026606dc1a4819901563cfc15281671eba068c106804711c2220c49288ff12422444263856d0679011e10681a3068e044409981b7069206640558f3f06620b3c2a782630a12011c48b436f91fa1bcc48143318c5e18ec48142cf803206640d1820d059e1c5c1c442cf803206dc1b78aac84c724d42818919067a24c2106c1a3054a0d1c0888133036e0d2414481990032092c3218269068a3a7c2d741a3854a059c7ae8347022204cc0db834906620b3c0cc801901563cfc0a883890db61c5413181a3118221f446788cb118e18ec106888f2092209c42286c50996117446141a3854a3cfc1988f5d04c6068c49288ff123e248473b856d0aad068e15283311eba098c31a84851256238c442892f0346083444e41a3848a193c0d1829d2092209c422878d0d8a046465a4485854a0cc47ae8263090a17ac47444858c6a0cc412285eb1266222c327820d1146068c14e9049104e1e34050845d121d098e4738935119a248c49689310cf217bc36184851091059e1a38111026606dc1a482cf0332006405582630a1a2d0c2bd816702a20e242ed86db0c06239c45d892d03ba171c6aa46038fa622f445b85eb8bde39dc2e2884b0c05059e79f817d0c7615ec25c81670bd6127c663860511520aec6a8460583ea35422f5c8e7126a140c45d833d03ba24c46a9846309ad0cf6373833c85d324b417488e2868b03041c4426380322d0c1a38111026602ac15283450c9609a406082a5134a062c0998347022206dc1a4819900320e2413187150b5f19ac231858f89ae21fc690426380320e240b68f3f015604cc1a3811102fa0b3c2b6857b0b1e24c413188a08b1f1b6c4cd457b917e233417488a48adb18c431b89308aaf210c330452b853a36da28ac5932091142637986e11265140e48c8889098e24d20b3c8df02ce2462205c89911e2165448f4407880e102c2c78daa881724842cb8898868f1ea41a3433d8cc2210c19e440796ba23c21c3c9171222163444b4347815606dc1a480e0826706dc1a480ab01ce0384099801902a20e1a099c0e7036e0d2400c80ab02660d1c7818387968603bc65a437d86fa12842518a8686fb2a142528a8e868f0504099c0190182039c0998347168603d4644434781f62d0a18dc981094a26320dbc2a5003206da167c019054a0d1c0dbc383103a051a0d6c1f5206904fe0a48349027d) (ReplayFast.packedGroup 6 0xc5c1528029018a02240be8067063233f40d9820f03e233c2014c0c1005e115c2308019008e40ac1bc837502fa019c01483170632031c0d781b7005900be0178047018240ac152875500320de40a4837502fa019c0148315062e0c1c18c82d7018e00ec44b889f0156228201dc16d205600ec0888aad02360dbc0d786370d12127c484891711be1954050829d0dba091419d891b033206841398f630efe021c101899901c5046e48c893111ce241448686e70c9e0a74050881f126a1f740cc81a11fe5031e1ba8315062e0c64020803b836606ba017c047018240ac00c837902920dd40338029062a0c5c183831905ae11b4017803b018e01044af895d02d624da063caad027a0a7402081510b2e04cc4a080c7023504ce33a86f30c5a24f433387990265054649c89bb02d626e209ec04113ba274c0b5893e8237277c4ea813d128100ee556811b007625b44b786f312e1046e50e8a210de6288a017c02f0223222444380ab110100be017802d805a2ab2017c02f1292046c08880ab1211046e055811a822318b401d88970de613140888660827b0cec0b3411d823a227c47b85951255047608e88930b22227208ec5970b2623d208dc917112e165c47740e39166237c0ee88c4810f244c1db891680cf046c02380e32056021c15284710316019c0a884691cda04740e483a70719047615280e30032011c0c5815100ce39b41b2902b010e11c408d84690c96051c30d811c81c7054415280c508e2038a08ec3a70a99046e00c8319062a177a071c08708d20e9c00c82610052011c32583150632177c855838c80cf054400c8377163200641b4814706ee019c0a88029054a031423881b10b5a034467f406780320ddc02382a5031640ac043807f034e074a014c4730032011c23a831500ce00a409e8409181d00a600c8319023602240718317062a06cc023865704c205a408e8507035600a40a383691cbe149c693411d854a046c0608169023a006418c808908c601fc023864b0cae0c1c12582a882d3011c00c831500ce04f61bb86410471038e00c811b00fe0c5c183813d0032011c08d808904c2118c060808708ea0c5c18c84b9062a177c1d3861f071a19ac07181691a3a135c1a5818987fe1b4a0b4c4bf02c6234a071c0e30cfd058e1a586d480cf195c033811a827f2bbc6a0413d827a0b94200813e82370a9408d80c4823b0d2c385838a823711cc02382a50eaa11d400c83791cbe14dc29e840906ea303c1848d7e808f011c237804701120064152820d008e029c044817d02d2006418a8317060e0c6416b82a502c60314234846d08ae05241b38379023604740c482530802067e1f98c0e83130c5c32684bf10fe1b543108da30871047624488b3116a22ec45688b90de6162c0888fa0823704742518041127a26bc4e880c7067619d405081330f361d9c08d411d823a01044ef411d831203c408e418984de062419d8343067e288c51a8a27145a28dc4fc8fcd0332266441381a914621fe44b883b10ab10626138826f12a625644a6894712a23f342c58339104e25143fc89990456255208ec11d0082250208ec24b0312288c51a8a27145a0284262811d0eca20ac3ec8fcd06ba0a741d889711c2e28c20c4c167008227520b3c0a1098a059a0b5c4c5018e0cec0508167823a1d943b187d90f2e1104305813282c705f40d7414194e225f2071c1ff03f234b2023c04702a20a940628141008e058c04383ab003209840a884d902d20c5c18382a501c633ec27c838b06923c0c1fb816a81c70064130807f02d20c5c183837702ce038c0b5cbc317962f5c5ed8bb103fe21a20b3c01906ca01fc0b48317060e0a941fe8049028e2c6c43d8af3163d0506023815102fa006418b8307028201fc5e88b2919fa0d9402481468283011c0a88140808f006418b83150632011c0d9819f060e05ac4f489cb1362279c4ec88b50de618dc0b384df0fea21020b5c019062e0c5418c80470366067c0b1830705ae0a94125816b137622b44d589b7138a270c33a863b0de61a5441f883910561e54330852b026615cc4ad8939137e0d2470b416b80320c5c18a8319008e06cc0cf816302fa0c1c152824b0312098c1cc81d906ea0d940b58dcd16d203720ecc17d03b236020e1c1c31f41098e0d989c9139e26b44e686f30c6a3e8441588af107e059a0ecc163074906262c3858b13dd011e0cf816302d2006418b830706320a9412581d9008e01044cb8189075609ac1cc826306ca0b1420385751c2e2652162c041008e0b142e485c71259098e020826b07320eac13142c596d636146e9836501b909ae48288dd12060dbc2c5869320663e82131cd8503f2352a0c4c08700320c5c18c81d902c605a4152820d0082349c4cb8189036f00ec0db420d86ea03120ecc17d02d207640b681ff0cfd07660be8169041a07620b5c16b0755094e6a981f91b35067e0b18019033e397c1bc83771fd233ea0cfc16308c611cc32b817d02d2006418a8317063219ac0cf82610182094c1a4834b06ca349c26b81b311a63652129c07f00320c5c18382a50716051c0248409179d067e00c831502c6190c239865702fa0c5c18c82a504960314135837506ce067c0d781b3036e010401d899682c711d400c816306ea0a94062826100fe0c6418b847104a6011c18a81b306ca0ddc0b483070082))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c7ae8a7304d22a0c17b82df11f628940428e8f16ae06c4308897f02da1634821813b13fd09a615282d71eba29cc14d832305d240f447d897f02da0b742c6829c8387069c4e3811b142202341528a81147e29ac37f826906460ba419088fb12fe3cfc7ae8a5f14e612842c681c284d3069c4e38a81023628440418829101628fc53586ff15061c6c3168c2b06160c7c51288fb094641320d3c08d1502046c508808310661cd451f8a6b0dfe0d7c17a82f315060c8c47d408d811a0ab206cc31105ce2a0c17b88fa811b29ac51f88751502046c508808310661cd441887330dfe0a8c0468185138e0d7c14d82d705ea0364541894f0c92026c7318268811b046c50882a314d628fc540808310661cd437f835f05ae39543268480810728fc53586ff053636dc52f86650cd218bc2b78a7305fa25fc81582a30316020c04681a703ad0bf68238a7e82372a045358a3f0dfe3f945408a3f14d6046c37f82eb90661cd41af411b8dfe0a6c17682f105b2271c5418a25062227fc7f288330e6a0b3a06cc2f515060b6c1798a2511f603641a7811a85d30c844eb42e7861e02c2167c33506c10b360c28ffe855b0ab44bf42c5866a0d6a15cc6fd14fd0ab601b887485530a6c1b08e65164d0a768218281944a0c444ff4273885612e205dc6331031006605d801884e328f453e82df143d09be3538d7483531aa4130820b1ff1036e0d480da84d7082c50440a1818210cc050426395262a5437a8a40849b10ac85c424b9f2e0562034c0e902d203d40738069049609341fb8bb4849b09341fb8bbf176601d47578bb684a71b04127c5530be20992126c6b32191092e03480e902d203d4073800b049a331427886b32122092c104832f014e402a126ccdb198a01d47578ccc849713c45858b091d02336c03a8ccd003e10ac12285310759091625d84b708421ac2115c3c100ad01a607480f7198e03a40b480f719aa01a40448cce80d301a420d80e902d20dd407b8cd501ce01d467183f3041208ec27d815d02b20fdc2ea421186f21aa43b4420f9dde1fba106c41f0121077602b83f1179a00c41f48e210a1a0fd41cf826717b10766105865283a7120c3448cc8837b192413441b780a6121c20e880f0f561ec470f87511c663eaa0d9c3e50bbe1774341850d0fc906c60429016835f081c11b41ab9376283c1768a3a83433ebc09180130099066620e84a90fc61e1479b8a5082fb0fac34487e7166505e620a905e82d714f41e88e92821f017c00d810f04c2109c04b416999720fdc5d84167804a3caa0afc50d12f505461f48f2a82930f3c1d4414781e2121c7d34135855a19c206dc35301b504ce1ac87190ffa30aa058c0d9059902b605880ac82370c4c76240ab9cd6177a03fc1ef1405011e2b785e50db617fc3608e6b14fe2aac2bf8583155e3a144ce402b804200ec5b283f715b100a61e08030804302ac1c7803b00fe092c0238b85168e046c1278b3d02c204cc7eb81f1026a002c0148b77028e2c0401080f5005601145b78741004a1c8c5918053019e2c220a3c02916ee092c2d58b22818f0f041da40298496093c59e8b4703e20e3c01480fb008a3ac4063813d8b72399a09ac0ab008e2e1403f8135064e2c8a09ac0ab008e2e1403f824b0236093c59e8b4703e204cc01d8b01004200ac5b783c1140e2c8c1968b768267011c570411b808e046c1fe8ae08237011c01d8fd701562e045c28627050215a45b783d515c20f145a3838f08062e2c13285530f72292453a87ad005217fc1cf8b77171e1434707404780fe011c27d901b08120ef408d83f700ad046e1f48409077a0a0413f83f707e60fd47158fd300622ba456e8af915a23cac0888acd15f6081c2cf41118bfe0ae2055c07f002a046c08883f10155046e03a807e82230f0458e40ab81562c8a024c61704ea0122071c3e903e226ca055c03b00fe01d45b2403b8076022401d804787ee2b2201dc07f00762b845c0815f167a092c1288b2301562c240888b771faa2c0482e80e9170a0fbc02380450e822d1c2d980e282232d1c0558b0901e20fb40f880450e82031c2dc80e387fa10045b78ae716f502ae1fe84010aaa033c2488b6f16f62c042018b77026a0e4477d8b8b07da1d041218b4681430f4476a403b80762b240448ae08077100c03f80a107ee2e2c028803a8143028403f83fd01562d1c5b78b8b16ee09941f6802915661ee2055c3cd015500a6014848316f502ae2b783fd0c3a0fdc05581bd170a2dbc5c583c30aa617ec53a40ab8ade0a0413a81d7080215bc13a86170c3a03443388381047a085411f84fd07ee0ff4313862304fe1b6446880ab0a8e08441d283251e8102ae0f6856f0c3a175c2c48b6f167a2e2c5a385530be5028605083fd019e092c1288fd507ee2c045848b6f01d2014c05580c788062e2a055c025072215bc13287b90e861c945a3902102c22e140bc8b3c81430fdc591408989f6021e1e6840880ff2d441fb8ad480cf1afc3fe8a5480933fa4338404783fe2cf201dc3fd16dd00be1e28056805b1e9441586688053093412884871fc62c2200cc01906320c540238067054a00a40628261005a00ec1b2831700fe02240be8307179e0124017814703662ca201dc78b0bbe3af41c6402f803200b41b282a500520314130807f062e0c1c3d781470092144a016c019062a) (q (ReplayFast.packedGroup 6 0x2c07c80a31a123ddc6bf40a387ca3c4a04dcdcb07ca294407b8fa880df25d45078a6714d6164c534846f034a21cc51d81ab00de1bb400581b30d52372a01ec01b0c8a150c05480b108721884207809d031a003429785370bae058c0cf80bb02820fec1fe8f4f030200f404d85950b22262c4c780a312d5026e0c4809a807b06140d38597035e130c557846f007a21da0d7c1891515069e4ce84c3130906162ca8591030a267c0c4c1a502350616261898712d2028e0d285ef014636420c0c2b11b85058e1dd81888163102405840c594b225cc2be8a5a8163064c0c685430bae058c20e83c5004225cc52d80b10afa29640c085a10d521c44062800a8303195c0c685370bae19140d38ff70d3204d40c241638152006c0c685370c8a03dc0c08162834f003c2238412830b0ff408d4181830206140d2c71102690616240811d029a04520c0c6a9063a04d408e41638a8606342eb823f1afd03164db8a0d05da28e205dc52f0a6e4102058c97314b6164c52e40a98a6e02c40c0818d030a058c068819f0cb602ec34f801b0a5e150c2eb8021085a323c240847701520ee42b48279018a053408d419f87e20fd48074163830202ec05885370812313a0a7c14f02c6278437289dc830b060405d80b1031a14dc2eb8645030906262048140830b1a9c09a84090235060627680bb09e22f3a09dc65708ed02ee05883f70d3e063429785430a6e100c1fe900f004202ec216865701a22e0a05dc4030a6e0ff4807854301620fdc0a084010d3e1a9c359818d001e175c32280bb01a2195c09a8ff7082610ec22d84b701ce0fdc322813b1b86372c0238dc88277063428683e916621eac3da87b71d6208fc0228b4303ea3e8c6a640bb8a6e150c007850d17063fdc209843b0282371459887ab0f6e3e8c6ed40b18a8614dc09985370a8602ec297813b1e9e003c286802b01620ef434f86a7013a06340c08ff7085a1114209843b088e06246248c4118860614623418983123e8c3dc87ad1662063e6198c3b209e30e2018c031182906261148031806230d20c2c5ff0d8240fc4ce8581155d0606144828a82771acc2eb818d04722d0c3538193001e04ec25984f11f720e2416982e2827714dc2a180bb0d4e175c0c68239155a1acc5a1800f005602c404e813b029e058c4d18c1882c71bac37d89f6829f27bc4f986e713b504ee0fa8bf282670fdc1fe83d481631a7c32b846b1fee117c209409d8162064c0c6852f0a8614dc2eb81a50176027206cc2e3047e2d0a05dc3fb07ea0f5204ec67b0036003c0998e6b12863e5c36c8e790d521a9c384823701ca0274089841b05c61af46bd40b18cf6064c00d818d001e14bc29b85d701b202ec35486a70e0e1c2438280b11e72250c7cb8e79013a08dc07280d102260b8c6bd40b187ea03640c9818d0a5e150c29b85d701620fec0a040bb81b219ec32c8193031a14bc2a185370bae1b5413f8ff7017602c206cc3ff01b100860108b6481b306342eb80d91c9e0d2c1aa8401046e067a099c7051cea09dc72740d98d9a1c2435386a907e6134433d800b0bee036208dc23f181d03660c9801b001e175c1718113022a049c3d940b18cf6006c007816d01620d8c7358f970db239e436d86a90d4e1c24072809d0226106c068811a81630fd405887090bf2036208dc8f705c60a5c46a40db8806303a058c67b0162058c1aa80d9880608dc60740bb801a02ec05583fb07ea050205dc3bd050a1b3c1f985670282113c1dd40b183123e72051cea3035e1aea04ec2850d96159a04dc9890b2e2a4a046c2af01b5022e2d1900e810b3ecc1038df6805b2a0451f829b010a00b4508808d01162a0c15c8f5710661cd440b82c50501022e046802d1422022c0428a81147e0a6c37a8f5710661cd404d8a25061e02c419b894e81371bd47ab88330e6a205a046ca8101160214046830f144a0c945418a3f06663bfa046c085147e0234540402d8116021451f8a81063e00b4046ca7f011a04ca016c08b063e02145408a3f053629fc09986fd064621d4016829906b6253c1998fbd1449022e0428a81147e022c54186f50c5a0a6c33286f505d5022e47d808501062a0451f8a7f0136022c52f409b811a1bf414d863105d6198a046c585011a1914539408d8ade164c2c2857912fe29cc53c81870bae3b2a045c6fd0536022c50882e912fe0bac17e408b88d2114c43a8a63013a02ea042c083147e2a040428a83011a23ec04d84b114be18c453f82dd144a0c444ff82ef14220ba44bf833505361bf404585148137021454182dd144a0c444ff83350cfa0b5c15c809a811b2a0451f8083010a2a0c16b84b3057202341918a1105b22894188867d13fe0cd404dc09b14e60aa453f409b8bae3b62046ca81147e020c0428a8310ea023451282d914220ba401b897e811b021454182b9062227fc04d8a1105d202344bf409b9fca0cd414d808b90661cd41b0408585ae0a6c37a82f705e20b7c47d8a11144a021443a808d12fe0a8c16681850116395452f8611053e0b44418894f0e66026a046c2d705360234539864b032209b40458a5f053e20c441987330e6a0b3c4ff80d9129e026e04d8e62811b0a6c82588330e6a0b3c4ff80d91c2a253a042c14f054a02140d8818f0302028c0624083950228fc14d811b1422020c4178773011a0a940d389c70386) (ReplayFast.packedGroup 6 0x5c32942e98ac23f3a173c3d5115901c66ad8cc300e2321216fc68301390b7606081d885a336340e08d2e859f042c21a8f468573030415c42cd87a2148a139c4ef04e5023e1308109011d0b26774846501010b1620c80eb1d520afc15d85bc857310cc7ec41d984c204240478093002e10541cd81d8856b03fc16480e085633efc3dc42af87a23ba2098c1f5114d0416217810502610ab627e8f7884e71aac13942a98f021f1a152c6c70d32234214fc05301d601ea095c0bd0256113214ec6ff14150a663f78529048b043412241e982c216cc7bd829903d10a6e1048fb085330adc6bc42978a6a383a145c3910f1e1edc2f3428581f620b2141c689087606c426584150e06197c23e4281802e156a0e8c16103a108de39583e120090876075805302c20aec393875b1d5104c60988ab71d120872079c0f3046d09fe1b686cd1d5901f612a807c84f3082435085de84eb100c5e7416981e205a2134c341073d099e0318ff684a300241ef877102e909067ed8b38846f16e424382bb0453035c09e41cf83de073a113c0fb1c4d0776034804483a70fbc829413b8cba04ea0e4c3c11bb1070e66282bb1a9d06e66c68d870aa636420dbcd87078235fa0dac3810ed106c61f581d2835f08240f041ab89c240ba09ec3910279069e1f58b32834b1bb43eb419f8c7e06920ccc34b1f8d06560fd89b483270f947d340cb87da032a0c7c2fb1da506361f68820820703bc081418983ea089a0c2c2012161060632b828282c70e4478d411d83ea2afa067c0cf1ded03660e48221037103461f69013090e0272062c3ed15ae12aa04ac2bb012902ee326826c816300140b940a99f120ad2038c0eb00e1028e1ba815a813b38d4256407187ca06da037c42b078e0e92032c25100ca3fda024c121161d00f601e85430a6e04cc0378049031a150c2eb8c0b1eee2f2a037c5370a8600f4037807101ee175c28683bd083a04cc34180a3090601240c6809b1eee07745e7409b981e0fcc6094071807a012400d818d0a8614dc2eb813317323ddc5cf406f809202a40c685d700de2f447bb8c1080df00f429b854302650126024803d0a8614dc1de81330061012601e83bd0152006c2a185370d061434024806f07e601c459887ab0f621edc71983f502660fc404d809d01ee03e204ecc3f04ca317204dc3e901363adc61f824118b9026e620824118c901c602483f3007a02742a1853702660fd41f8900f031e30b2037c049007a0ef42a185370a1a01bc59887ab0f6e0ef41fa813307e231cc12d8c4880df04cc61d40498092150c01e8537026630ba024c03d077a143405483e9073e1ec471980710a8614dc00d8683009201bc04d80f7083a12b424181331899026e65684db1949012601e83bd0a1a02a41f4839f0f6238cc2eb85430036063429b8683009101c62a1803d0a6e0652024c3d5077a0124037c1331895012602481b3095e120c20e83f91949012607b80fb18fe002c2b18c86807b02a400d818d0a5e14dc01e809b009201c403782751cea4104068406f81621a840c6803d01360124037800f1fee02ec0688467088902c60c6801b015200f404d804900e2003c2a185370c8a1adc33e80bb07f20fcc26980e50282106c08988f3112615f447a40718d5213ac38780708093063404d803d0152006c02486a90e1e034403884ff02c501c608a8ac302390126024809b078a01c4024809b0a5e150c29b83f1078636ec32283f50aca36fc0238dbc80e3012404d85430a6e05041e283fd185d01260c6809b00de00f405481930036003c29785370bae191403880b107ea0fc42b280d108ce116c0d2804909f6104c7fb86a10cfa045406c40b1813602a400d8543192e328c0588ca480e3026c01e80a9031a150c29b85d70c8a01c40b180d1018a069411f8d8882c7063429785370bae058c11c8c0f07fa100c2b240c581a2119c0d280c5047e10746bf4071831a026c037803d0152064c00d800f0a5e14dc1fa83f10aca0344038846708b6012427d8413022a1a847fb407181a2119c23980710189058e29785371e9e06d41fd8e5c813700f400d85430a6e1a0c286809b02c613641f683f3194e371407b841d1dae29420b1c09b007a02a429b84e51bcd026e01e84d90152006c2a185370bae1a0c286816307ee31845d48c3518b2120c1f680f7033100f6054801b0a8614dc341850d007a026c20481639bce329c6e28def01ee107424180a2813710242008c4e80df196c32b80d0807b02a401e806f08060fd4625406f807a02a42a1853700de0fc41fe8c4a80df143403784091b8101be2048deb1bae050404d403d813a006c2a18537007a01bc2418163192e0fc40cf83f507da325464d8391078609942a987b914ea29e42f487c282c700f40378409016103e65d18265175902c600d850d078a2cc43d580b119562c9464240b18036100c5d2406f8036150c286806f016232941e28b3107f21eac64e87b704ca0ffc65540b187e20fcc1fa8ca119620efc04dc267166101be64b83f3193100f60c685430a6e175c01e806f01360fdc1f98c328137370c2008c2e80df1024037840307fe3132037c50d14a21eac3db806f07fa10046f982651bb101be03783f9189901be322900f0312034201ec03d0c8a150c058809d0326063429b85d70a1a102424184150d0601bc26d809b0d52))) (q (q (ReplayFast.packedGroup 6 0xac6e48d911ad203ac005803d1a8207bc0328145071e2e340008cdd09e2033a01ec00b0066372400c8d690db6081c7938df903ea0f1403280ab007a32ac3fb810b19ba03bc09988ac807b1b6c07a80db0a1a13c42ed803d029d03ae01980191ad237245c6820906ea0264052823f0376023c6a0813f02c20ff46ef85dd07820b52047c29b044608241ba823f0ef2009c2ee85df02fe1a84133400184aa07bc246821d057603ac754875f00021d6a031c0270bbe177435080630a650066607808f0db600ac00c8c2f17ca3134019809900161b6c015801918a61b042788105174a095407a818b177241fc735816e831700cc629818917f50416278810482df040417888d6828b1cc465540e18da239ac2a540998d660434745409783f62682047cc4d1896120c617838f014a1b6c015801900662f9402f8c5300160a6c10a8a7b17f5019618b8dea80bf07ec4fd404986263632023c66d034a011c37f86ef155d011e0d2866d149e1b9c52540198032303a01ec63f0589006601982f71cd6023c024803d0d66002c019808f040e315457285dd00361ab434f820705b609d47fb8047021607ac02f84270032025a023c23f0316098201ec2070bba00cc17b808f00923dc462a86b300161ab41038e6b007a14bc16d814504ea09841bd816f0d661a7c0238ae500c9011e617850d0d66002c356869f0066313c17783c501b607d46b18c0516960a04023408f840e14dc0e68ab91efa42bc2b182391e520262024c2071e460a2417b80490066023c1ba800b185e0e3c5fd8c4d1896032c629408f840e029411d8215011e002c7a181ac8093081c14482f701c20dd41bd836b1cd2065c0e28c552132064c02481e1091e183c35b40e185ee00cc1038289047608fc0e281cb18aa08b41a6835303260394070800f002e06f40ce40e181fe03820c9cc2f189e2ee40c980f12071064e1e28c4d174a064c625416f8a9238340b741ad87962ee40d68bfa8513150c2868033014a30bc62783c5071e0e7c3d58bfb189a312c1218c5285033fdc29783d509e210b46478447029a11ea130c2e30966053c336826084eb1acc34f82d305121f22130c28104c209d218fc92b0dce24ba047c0c1011d0c6e6f584db1be50c666e285ff1b910c5e4fd8df2862b116c843428985120192189c5ff1b210bde17b85de8623019c5c842f7840e303a13bc6d70da209dc308867080c7018c7c482f685fb0bf40348c9e861f375c26d8dd8844f0fac113424187d60902056c00f015909e637c827886170fa4560428587da0a12183c52f1c59011e25f804684930e44524414787da051a0a1c3ed049102be057814285fb03c40348c7685f707d44fd42f7889202ca056c41101590bd61de8ee902810b6e09a82da815b02b422842ed9a360bb4689429d95260a7454a42ed89b6344216dc641047d0b1672f8e85032d037e09180de8547362426d8d8a85432a5c54a86e314810a7636e8a9684fb0884005426384c609f454c86fd14890a0650b829d142509f637c86f70de2290a13cc6df0dee291a13ac2e11435098617682db1409089624e800a844303ec07a8ca2834b19b47258a930dd22902033c6bf00ce1e440d286f114a507863bc87c9009105161038541031633dc11f40018ede1d3c000403380660fec2018c3c82732ab46c489fb1b15038e0f88efa81a303dc0c940b184aa03d40584033880600cc5e740bf83f60452019c403017e201c0718c0f017e34cc617882300162fec5d281f5006501960328138817f038c6078d33185e081c11280d1075e050401080a504ea002c0a28375053608840f08ae5189631541508261017e2e92130c0f70b4a064c5dc8261189909d60718c0f01a20ebc6998141185e02941038bfb189607d479b824883c3081c0f04225844a0dac11d426180c2419a05fc01b04c2042405f8fc48067034462783bf15c600cc1f485bf0bca03d441b80450a1e146c3a0874509e2387c3c28ff1082a3e345dc83ff189a12341628ae68327136c241819283af07d46a74193883a064a08dc6b30499038e2018c0f023603445f28c4f0382038a08dc02101a209d479a852d050208241ba829b021209e408d822103ae3ed413e82a3086e024a140c0d104ea3cd4286801d00161cc421980c11de20bfc5dc8be517f6313c625823507da1dbc3a48aec84eb034413a8823041217742868be517f62e9462581f11df61d143b68235189d09d6068800b07220bfc5fd8c4f17ca2e9401281c102c208dc12a817317721dbc82d87491df6312a071cbfb185e313c5f283bf01c504e60808f14822b147c06dc3e9106d034620180d1181e34cc17b40d184ea036c01084030ade0e445f28ae505ea009478e853504b22fec1048683001603445dc8115020204e41408fb881a314d40778237174a3be47bf841501a2312a179c3ed090e03c47e042e9804a08da058c0b100f504e608081390bb108de0b082bb03de08740298236852301a4245412183ea356a08ac2590a6a0f4408a82f30242049470580dd05d20a4208ac2590a6a3da41e881150752003c7dc42f78ade0bd60148c2e85e714d415e83d10752003c008855b084619f4072403b87da4162010c03b00410bc6136864d0d5a12f209cc6ad0d3e04e47dc42ef80d203bc63c407389e243342d580c1085e1a9c03942eb857639f2047c20b011e) (ReplayFast.packedGroup 6 0x26429a80631522218c02f8209040e002c02382331cc2263c50a81711a72032c69540478db6011c523863f054e1adc50a867d05b228a202fc041000600cc36d80490d82017c157830305fd021632d86570b4d01260248f1c80c72ac42ed8209001601243608a9715222a7404a86f10d1a08cc54d8d39131e0a9c0b88a14809300cc0828dea8083000c36d80330082012404280630d8204747358f7103aa0b444ce40858066010402480630d820a8c067406380663644020c0030db600cc02080eb0d82030c73586b30d5a002c03182070bae382413680850bfe2864552808f02e2267472c8233008d023e695806f022234da042cd151f663594653905b04aa336442e800080c7000c04286b300161ab401986db1cd6023c0cf814f1ee239843e785ff14320be4170831f1466324403140858d66002c35680330db639ac00185bf019e17fc08f82070bae02147048ca704da2b1a08fcf230f9e017a08ec301000503ae00180410066030c35986ad001634647b8905b0e62350466e8cab04da09546b482d300020aec42d40c380060c04020c0030db600cc08e86c101d639ac02084db05da379c69985ff1a72047c0618047038208cc4ce411f93e6047c047404180661b6c0758e6b023a1b0406788630bfe379c02082090316002a020c0330db639ac001805f011e010448d831d00163c8c3e740eb823a03ac26d8de71ac2312c1fe8111061d03ae08e86c1000600cc06780eb0bfe08246f3800b1aca1a3443080ca823b000c36d80331bd60c6c08280ab01d6023c0cf814f1a3200cc08e8d41023f0dd4290408f8db6023c023411d9e46000a082c3ed00660824103800b012e3502075c5db0a7e1b6c05580eb020a04d414e40eb8bb614fc36d80ab023a025409a80ea823b1b6c05585db012a2a7429f86f1026a2a6a083c9f10dba27ba075c6df0dca2a62067c6db152e3ad473580ea8187396473a819f047a030c0678416820b1b6c15080eb84ee098a070c48d05d5033e025815a813339ac12c409584f224ec522408f9cb208fa032c1f50129006628683a08007000c00c4063801600cc03281f519e9017e05589e0803333ec0198d1900322f3a01ecd19003301441fe8d0e800700f46c5803d006637cc6e1805f003202646b185c3114e07d466b83e901de062408e80451a76000c3a08f2707fa1edc6f781411d22376202fc03d0032017c6e18de500c6229c09183fd1ac607240fa8a071e123292031cb7d16f6362c091837505362db4808825c80bf00f400c8dc319ae379402f88a7006637cc0818d6280bf37941f280f11b1600cc6f98b7d16f60a6c0478d63042a1d5c69d403d80c600cc36d8019007a1b0402f8d7f07fa0fa41c78099020e002a031c01900661b6c01e86c101c2017c04c800b0b860ff40318f27019e0fa456d81051abe330c69583c101de2bb406d87410a1a1edc278873101d63e8c54b8c85098a1d2a082c0190066017c04c800b0db600f436080e10b860ff40318f2715b6033c1f485b902be0624669816f07820fa41c7803301b60114286874101d61edc3c788b109823e8a067c03300be0264005801901c200f436086db1ab604840328207019d017e02f8d7f071e362401e81050016032c6a7410582fe017c6c482a301c200f400c8d4f090635fc1f28d870d8216e45928ab30f561fb440684cd099e3f842fa83b1022e08540688ff11662013464384150a1a004c00680c1041a1772031c3d5028229fc73c8eb51cd609c202fc019007a05fc08280a500c6002c08f8d611abe0a1402f87df1a561edc79382651ac9047e1c780cb03ea375c01281111bce3c9c69c818919aa048c3fb8221008a3dec3a4804f0ef60c32031c0a5003200f4015817f020a038436086db00660a6c031903707aa050453f41059b7204146ad81111b89038600c803d028a04e41fe809900160e3c36086db00660fa407081079a9e361c2dc81f5020e04047d781230fee2b1400b80ad190e0d4407a8045121e222c41e8740820f07d42dc8cc50386123408f40e187d2002c01e85ff0032170c0708d651abe330c79383c1091a03bc695828b0e82404a070c0190b86002c01e85ff0d821b6c0708f27001607d41f4815f0312334c1e08107008a05be39882ee820f1d243a0877b0f6e041c1da415f83ea16e469b8cc1091a0aec08fc0ef045103860fa80330b7e0f540a0811f040e0214070818919b204043fb90c311f504e60af800b02fe051401e80190db605bc0eb813882df0e3c005819307d23c9c17f89fb1bae358469c8025031233543fb8221008a1d243a0877b0f6e041c78b415f803202940bf8145071e00ac01e816f00c6353c6c480a51b0e2c943d5848315661ee41c781b7004a3c5c06885ed190e29ec06081d91a5d018e104829b1e4e08540318dd71ac234e41e081f102be1772031c29b0446087c10a820915723c9c0cb8b4b1d32018c147419789060e3c5928a7b0f5634dc1e08f37166105be2ff8b8302dd064e2ff8de70317032c6b2417f87fa00620b7c5ff006601246f38d650536023c241821514f63eca0a2c03d003200cc6bf83191e4e356c08280990016033e1fe8db9072234d45b384f10e62033c64b8001199904167938d351ab6370424183fd1b720e4408281338196002a082cd5b0536029410a8a7a81d739ac2ec4065815627ca01ec0190066)) (q (ReplayFast.packedGroup 6 0x3da465240df865e37cc62683fd1bb20fb41998def055e34ec012839101ee037c66b80531ef6358a06fc3d10a6a0ea400783ed189a124c06f868d051a229a199c2491ac50cc626d84930db60bac17683ed189a0ff46ec832f1be62df409281e3092e12641988df101be37bc1328d8b0f72053c3a18d630436229a198cb7d189a17f42af88a7029e362a06fc3d1189a1fdc65282af0a6a34ec1d4800f01be039407f82b7114e083c0fd825520510bae26d832f024a0fdc1f88bd318ca3104199848717763c24098cba7004a3aec6308089054e30ca092c33109b604c41fb8bd3065e319419983e1090e125c24a8499177604941758c630bfa3a740fc8bfe85d7304c7d6808917fe0bac1de8c3304da229a199c3ed07ee0fc4620832f18ca3aec630824917fd04c626d8331065e045c36d84d909260bb46268df302460ff466b81e31bb20ccc741813119490cce1f68761066504c606080f107da0ccc75880451b1621e40988d62866704f46b14331822e10041f983f907fe314c5e78c3d024e0e445dc83ed090e303c19887c31cce1ee43b082651d06313c0148ba51ed230ba198c5b917f50cbe20183f518990cb65f788d917c50cae0198c5286533da4627844315e230f2193c3eb000e3d22188c0f7179603045d042a383ea0a8a0c0c6570cb2060418841ef83de409a191c5b910490c868518d8e863f0ff45b9431d830a002a173c14105cd0c6e2438dc08633001c1ee80d2862f37dc6ed88d91bf10c4e6e5841d19590c3e2d888d90f1e0e3c616426b8702088441a424589e201020d8c4f10489065e297826a8227065c0899056832f1f7c4008af502f206c2089c8631cd62182046c38109fa3ddc046811306e204d4354902b032d0b862d882e0844313f433583810441024e1c0909c8123139c13f405b8122024c02d90bc861b0844005430187ca420a17cc00b02260954761815485ef36446c68f2b1a5d0bc6241907885df059455642eb84124234737829a85c7105480442e18bfa3bca16dcdf90382350214cc4f105310b6615782fe85ab363c1578d2e85a713c43f7842b0a1a3e4c2e942538b6217ec12942c7879a1c72162c17900f50ac627a8408854f42241df82b08547002c1008d6680fb002c1098c2100f90a8624380f707da1d343a8874f1c3e1d1c3f18eb90b763bea113c0fb044d09060ff85190482011214ecd0f00a23462145c0f701e231e2113c22703c10a261328d5e8507377409e8d6685030fb47c340cf819e054a13dcd5f1bc232746eb82511bb50276344809c84f301d458a805684ef35ac3ef81a684eb2c8403a8d1e84e334545908cfa84a316cc0fc825084db07d4185426787de0772131c6db011d098634586911bd905f6300817c84bb15c42e942279c6a089a128c601212908de11b800a83e70aec005410f821e1ac20a4c51903e608d200ec01d079e052421483a6848338740e9423f8402002a058c1fb016105c61f68170829f12440a7406581de0192119c3d704a1010625f8040845b39ac25a422989fe0232110c71f12861c8210fc5fd020908761f28f2a84270fb4401420f84fa404c005407d84fa01f4005420d9ace01d46ad41a387de068a0f5cdc500ea37da0f0c201203d07661fa8032839313cc39f4157847e055c11d408d870202320e1c2011dc505ee360886481af0aec06b40b78c1a0a5405b40af82f205ea00bc4f10216393421780c10e62006c04881551076005c1a480ae814f043410486b3065e402c053819a811b3ddc1568f0f047602340ac41bd821610bc27880c10b5612041568e5e836f1f842438f6a835b043483941a582da1cc2054c0a9051d01b60368aec83470804822419f88563bb421f820e820f041c36f86e513e901b6712806c833b123412441979cf20ca20c9c3db049d062e72486d682ff39e44d386a9065505c607884870b7207d415d8fdb10cd05be27e885882bf0a0c26641579c9239ba02ec05d012d053e1ba812304ba2db47c48abd00260b1a0a2c5b91e22280c10a82b702732b2c02641358d522342090c1f7048104767b08741204101de12a80f500ed041607b86891df642543a383e10b99033e1b98367051d030e07f8158811f363c67d80cf155a362c0d18c0f1afe04141bc84fd023e321c1f7848301ee04841e8808f026a030c08e413587de1d043ef901f095a07fc20a90711a5d030e1c884830185048624183ef1b1a100c6c88aff0239047e060810902b904160248d88819f2ab46c581a3020a35fc67d8c0f20b63314067811d87fa361a067c39107de033c5a1410599f62d0c6bf8d8907de1a4407d8d31020a303c02287410e8e38cc01d841502d60f4405082131a5e3b54643840304aa405c6c888551e9104165a18d891b1a303c85280eb8bf6157a067c48d01de1d746a740c39ec2353a056c55d0b4d026638f8f3906ae055a04bc1091d49025669c82551945023e34186910ed20de400540638d921c7a02fc01701590126355824c808f0fb404b40418006010482e8047054601243418047000601046c4848300be07b429a8619031a321a02fc0031e3a0102024c00304b20102023c00300824174001804100661b6c04c853500921b0402384db05da0abc15e83d10c320c0c69c8431075209f41368ca30016096435b800f04aa312c33e88d704f6044a023c0030082012436080330db6) (ReplayFast.packedGroup 6 0x4c41038be904261d243a087450ede1dec3c7874f0f3a280c24a8215056e08f41e581bb01622e9a098c3f707ea31940d788a717fe05c45dd8ae907e2310411480fd0261065601d83f701ba304a096c03b07ee03745e9803b07e20fd41fb806b17b22f345ed812d178e0e440d78bc901962f12096c03b07e20fdc5e683f517b2120c26c8bd707d62bfc75e8bd4807700245e780dd00760024035840307fa0a7404741298a7a007c6d440b7818221e4010800b044a07f40bc8381016e056c08b812d025209ac0ca812b0482376a0cac16d19ba37e416d80450a321d243a0876f1c3e40740ba41799c023784095c5b10722388a05bc659063e2e340498af1170501966178075181d002601d80dd00d613641f680091ac635ac5fd8d670906100c1fe8d691abe0e4457f8d6500ca024c11081b507020654106400987da00ec06e812b03b22b7c5718c4d18a230f424185b303f20fec6298c0f00ea30bc1e38443174a03dc77d811d0e921d143a38009072a001c1c98e950ef61d3c71981e50432085c0bc849f0d0a1a3c03d80b700f105e625681790ba50766095803b01ba01ac26c840307fa37746ef8dd91bc216cc0fc84831b0e01d40f783811b72001c06f8ddb012608840ca81b481bf0c7c24983ed09b217ec075800b023e053c64e80df19a60bf43a2874b1d3a1d3c08b849f1e1904ae1d7803b01ba01ac26c812b03b21014047821d07c2125c24c84831be637c46f781f90bf63a7210ec39107da07bc6fb82491bf907be1f681f9023a3d8407d874100160dd408f80de83b30e441f6803b01ba100c1978c51189e120c2d981f91eb604741e18f610f72128c1da880104ba3942095c03b01ba01ac26c839107da04ac201832f18a2303c2418075023a30bc07b8f69174904ae1c883af07da10140328199090604ac6fe8e01023a0e0404981b501ce19ec12541999bea0a341c08093044206d46e181958cf63e5c11d82cd0ca104ae1f6824301961d040058abb023e037c0fc81f11bfe0acc69f40df87da3bec0228b03029e0a2a032c3ed1b1e0c241908d8b1b223d246bf87411ed23bec643403b81ba01ac0ec80df07fa00ec0328d8b155a36446c38d4f09060e441f680cb0492002c1088d8c80cb33ec01dc49301be0ff40ec80dd00d6136401d80a5025601446f98e011bbe35a40d783c1053a002c07d81f5008a281c3a4874119561dec70f87b70fee3e8c66e84c500c901460ec83fd02560e3c0288d5f1bb2378406581af0015014624981d907fa04ac1c780a500a20f040258df51ad6090c06587ab18560e741ba811f0625012e02883811e1e06bc00583c1004a00840ec819503323214060815b025a04a4025826b047a35943bc821d1a5506661e08025054e281c6b28f2705fd065607d838f020609b40658cd7083a0cc2095cdcb1b8637246ad8db9035e0e44099403b81be0ff40ec80dd00d600ec092ce011bea35ac6f0848307220fb412480cb1bf60c0c615403b81be0ff40ec80dd035e34cc005803b0a1a14d41f68adb01f601143a487411d621dbc3db80f3024a35a41448d64824b08d46fc8ddb064637ba01dcf35092606bc13e85dd03da037c1fe81d901ba0fb402287411d6203cc01d8ca5195632741918c8481e734ec6958d371a82120c09e403b892606bc13e85dd03da0fb402287490f3e1dec3b785d90d06002c0ec80dd04aa0c141ac803b1be6358c3ce90a903dd00ee24981af04fa17740f683ed008a1d1c71985d90d06037c1fe81d901ba136401d829d082a0eb41d2800d157a3ce423a82ad1e76056a06fc1d901ba01ac626840518aa0cac1f68c0f035e002c07d8bfb03ea032c022838f0012001c3a28c2f0e9e0f1c699844317ca2e940ca8255058902be12a80af01610376035840107e6315406f8c0f012310041ff83f318a60fb41fc8c3d004a2b8457281af001603ec5e782a5012230bc01482a7043a2e945f28425040e3fdc2ee4091854a2b845728d3317ca404c3a087b704ca313c33580911dda0f4429a812b01b9037e1f98401179e0fcc2008c5107fe314c0358c5515c22b941fc84d901be30bc07985fb181e313c13f83d10cd6024c26a86c708fe11dc77680bd07460372079c3f308020ffc62983f9187a01ac62a80f30b620fb4607812503321742092c3ed0d06125c0da8aff189d037e13c8c0e80d7136409280df08020fcc1fc83ff18a62f3c61e806b18a203cc2d886890bfa0fb429d81999d3a200424c88d881e710041f9902480d70fcc20083ff18a60fe461e86db00d60bac607800f88020fcc1ff8c5307da0fe461e84930146313c1e882bd055e14d418183a904b2002c01a864717f6003c079867d01ca2ee2051c40107e62e941ff8c5307da0fe461e849304ca1ee43a18efb03da028c5f280811dd2150c22a846d0bc2135c0cc815a814709943dc87430e72083c05a80a285d73da46d384330b323be462783bd17ca14342ff82650aa607047cc406b98a60fb461e80250db630bc1e08c0f005215bc2ff82650aa60a9c03583d50f721efc5d28be50f5a1cb406082071e0a167476740df89b61b6c24982eb05da037c6e1800305190cc63fb8ca4851b31346f880750611037e17584db189a0ff46ec832f1be6124c36d82ed024a0fb419880df1be217f434488d9100239446b140df87da31341fe8dd9065e37cc1998def01be)))) (q (q (q (ReplayFast.packedGroup 6 0xfc405741b387e230b20d6c3ed090609241f88c1e82af02bc0358157035902fe6168be3078a02fa0d6cbdd17ea084c3a087b70359055e08a819509062fd40ab820717e506b61f8826517f1055e07d8f2317ee0f1401d81b2815f06541f680af18aa055c00580fb050a1fa47588045031707d45fd4157815e31540c68c4f032a0454035815703163ba41e38bfb022230f20c5c06b022a06540c680af02ae313c62a8be503160ef46d38ba517f617fc0f88efb0e921dbc40882350aea3f820c5c11500d606540c68c4f015e055c5f28c0f0412070462a86c1097e2fec08881f1187a0f1c4e3818b12b5055e62a84bf000502be0c68c4f032a04541f6806b015e055c61783c517f62c9460787ab04d1055e08a80af0d5206340d58c0f04120ddc0ab41ab8416150c2f040af831a313c0ca8483022a0fb4035800b035630bc0578be51dd20f1c5fd8249187902be0e0821303f61d243a087450ede1edc3a78265187a110c1e380af174906ae005838f035506360ca8115031a07a40d68c2e83d3120c15783d11b4e14d415e8be5174a105407b8bcf03ca3154023800b0606303a0f2c3ed092608442ec82df041d018e335909d1e72018c7cb815a835b0634607818d072e04540ca84bf000631541c7806b035a06d45e741ad8d52002c0d5c0cb17f5063608a8195090606341e9856f07e2067c7d68bcb00522f320cfcebb178d06361e9803b1b4e14d42ec85dd0d0607b40c68fad1731065608a81950146313475d8bd2832b067c0ca810307e231320cfc06b01460fb46268c6104ca304c3dc87ad17a602246198f2d06022fa40cbc50d1c4106560518c40822b01ac0ca811518c50656628877518d2120c1f68195188a0924601419587e2314208ac00f17ad01ae629806b187202245ec406b98a6065c0cf8c6f18ca30640d583c5035a2f647d6806b18ba04546028c7301a22eb41f382fb185101ae6298bd9032e067c637839709f6005c0358c29180a07d40ca41ad87e2314a0d5c1ab18a5067e60c819f187201d45ec419f98a6067c0d5cc6b1d762f620cfcc530f162eb41e68bd90e3a0ac46398c5d04a230120cbc00f17b1065661c83e9175a41143a28785001e3194602819501c22f020cacc391f1a105478283f1188d030e09180c2824f07e428c8e1b204104860cb81b082071004051c991001f0fcc007409d974230ec1288bf6812331b46398aff1891003e2008c0f08020654081809d17723e0c09384e9001e313c04880a318a10246200809d1772003c62783f9187a06547c18ba501ee2fec81087410f6e0ffc1328c52801f100404e8bb9024e3e0c081819509d20484048800e824310041fc8c3d004a0e440ca809d17723e0c5d280f7024e0fb45fd8c5103f240843a4877b024207a45f241218252040a04ec103080206541f68bfb01e2121c0908ba500a60fe40cf8c3d189e0e4401283d11ef62f9477482cd02d6314462a8415013a40820cfc195090e10041f68bfb07f230f412481ac82430654243840101e2040c1f68bfb033e313c1fc8433187a09241958c5120421d243b7814902422f94804800a833f3da4081c40117f60654617807518a20cac274819f1772040c0058375023e10045fd8c2f00ea31441958195033e2ee4081800b06ea2e9459683c103f9067e200807518a20cac0ca8f8307f22e9461e8025054e00a20cac3f3080206b420081ef18a207940ca8c0f033e00bc61781ab00161c045d281a30e821edc13281fd87f230f20f7c401033e07940ca8f730f062d7c20a80e700162fec0f781f5185e0f14185419f83ca0654200819f07e63144607832b189e1e0c5af86a7052e04040058ab117f630bc5dc818917c9067e01581e5032a10041f98ae5181e313c03a8093185e1b1c0cf41e5880207920cac401032a07961f98c4a832b0fcc271840117f607940ca8c5116be002c0f78c2f03fa2ee47c18f8d07f22e9420a8c3d01ea0f0413641fd880207bc61783e917f62d7c00581f501de06240228be5181e1d043db8f2707f2313c1328c3c83df10045fd905b177210043808ba516be002c1fc8f71187a2f941c882e8832b10040f28c55181e01d40ca8c2e83cb10040d6c3ff18a50656200870108562e940d6831c828701a41458ca2825b0fb41f78de8816337d41fb8c6680d713d4811405783f22fca01dc4d900d600ec1fb83f507e204b4058848300ae0fb40ca8409022a31cc6248ebb180e09246364115877a06bc75d8089006204546238bf9183e30b41c780ca822b0fb424181d903ca301461481f501f6050c08a850d1c422fba0f2c3ed049209940b387b917ba1eb41038f37060107665fb8249187106561fb83f1181a0fdc1fa8c1907ee120c0ca8ebb182906561f680dd84922fca02bc0b1025a00ec1f883f507ee01ac02b8aad00d600ec1fb83f507e204b40588057182e0fb4058848300760fc41fb81d901ba065457f8c0c83b300ec1fa83f71831065601d83f7182903760b2803a80af015c6398c6f0e3a0f3403a8c3880af120c02b8c4918e23aec1f58aff18d9015e241871d077a0fb402b8ebb006203741e6813195fe30b206ec089186d00c61de83cd006102c6096803b07ee03740358c67032a1c741de80b100ae0f3461940b1825a00ec1fb80dd00d6319c0ca838107ea31941f683f118820e440d78bff114e16e40fa81711776) (ReplayFast.packedGroup 6 0x312c0178c0f002e2e943538bcf09ee41fc0348011082a10ac4118e0f04de30bc01a801880230054625802f179e13c40cd800b002e2e940c58010802f2f3c00a80171895004600a8c4b005e2f3c2788f8d1772066c005801118a631345fd8a0101c22f941f48081185d00be5e78c5100ca00446298c510b622f3c00a8c4b005e002c1008031009231542fe868b030a3a745d280ef007501260088c530402005462583ef0b622f3c62684f71f1a2ee407781e10e921d0474a8ae7187a0b4c0378c4f0a1a074a018c0150856312a017c01518962f3c08682730022314c6268c550d8231442fe801518962f3c0868ae115ca13c4126842b0362416c11686a30c4a15145f2892f06522fc2008cc0f005e2e940088c55006631440188be517f607e45e78f31002a312c5708ae500ea042c6178525086a38240a58c4f0a622ee430084bd0d06043c74e80ef001500c60178ba500622f3a01dc14b177100c600a81a5189500be0198c51189a00546258bfb0b6607e4607802f007630bc82d8bce805f00cc62883ef177207743a08ae7005d0046607801518962f3c27b803318a20fbc0088c4f189a2c846178e4700922e945fd800b0386038482d8bb8802300cc1318c51002a312c5708ae5179e13dc03a8c2f012619ac1e8842b0d9612041d38f89001a004406c4015979e303c5fd8015006631440fc8057185e003c6268031203e3bec02e4031802a00cc62885b307d600c43a04057802a00ee019822b005d00c6412802f87f630f2014c3f1005e0054035802917a2304461f8ebb1f5a316404483bd04ca30c43dc83e902ce1eb45f38197166100a62768087005e13b475e80a300d600c40148409104600ec5e58c2d1866307400b826517421ee43b580571c1e2fdc0888c3a80af30cc616850d0116015c09780ab209e30ea02bc20717c2073c5fb403b805e01ac05184ed1d7a00c44118409077a00a401d87b904ca2f3460f801701f203d405f82070bba2fe428681f501b500ee1f487430f5a2cc47f8850d082a17747ca84b68063304c60a8c0d181609941e187b90f5a2cc42868e0f17e60444556402f806213b475e803107e2028c035803b00ae00a40178077186d00a66218029186901de1f780a300d600bc5e58c2d186604c400b826504a612345d087b918762edc3a181c90346307202bcc15182e303457b8c0a80770f347f482b117b62f4c5eb8bcd04a62f52018c01507e2028c0358c5717a2316c6088c3f1d7609d462c8c3104a60f3438e8c5e803b003c5e74015807600c400a801d01462f4c02b8c330112313202bcb210135007601d8031003a31345f48c6118264184619807517a500760078bcf04be2f5200ac03b00d600c42d881ff002a1a242fe90950a76157c74e8801100a03c401580571c7e1db403b814914060adc00e800f02d20b945cc401d95d631345e98c6118262eec5d38075013e00746194015806207fc01d806b0b620fb400a85fb0a32173c402876d029201de0518bfe802b00c401d807700f6026c00a8079211501ee2df8c4d181e08ac0fe4077807601da03cc4e509f2319a03bc0a3189a319c5e98c6118660f3c38e4057914e003c5e4403b80d600c4057848307da015c03b807900f62f2c75d803b186a089c0988c1d07920f9c38e809c80f7120c1f6807b01ee40845e283cd1fd2120c25f85b11d7613ec01d83f101221a24360811280f71e2c5cc8ebb17520fc457f8ba280f330bc5e7807901ee017607d80f1174a002c02e8bb880f340845fd4077815e015c24185b107da1d243a087450e8e3a5446c9057064e1d3c71980dd187a30bc1e3811518aa01e400580fb0d2203ac2568c4f179e105416680a11daa2f945d280b500ed01e60578c2f187a120c62a837705ae2b7c5718393072a2f3c27e8443174a03dc05686830d1e1a140da8737189e1e1c3d1879306be217c24f807b00f20a5412b40ad89fa110c5d280f7078e2b8457285b107da12b420a81570bf6313c33581b508ee1a9434e84470c523bbc05641578b963a7428681ff1d262f9208ac6890bfa39445fd40dd87da120c3a088d9022a1e2c06e815707e2307c5d181851891055e1e683f10e3a2f3208ac74109060fb418783c9022a3fa461d41158e8e38cc3a087eb0e921fc424181a70bfa136c36082f10622057a06ec3ed09061d0446c878b01ba0fc45d140dd879a16c41f687410e8e38cc24188d90e923a5407b81a701ba10541d283a70a1a007c08a81ff0482174c341808917b60fc427c83770e4219ac621411587e20cb206ec0f709060fb401d84a880af120c1f68c0f1816015c3a088d907e2303202bcc0f0f162e7c02b8efa815f0fb41c78f490f5638ec0578c15033e303a057c3ed071e3d243d58e3b002a1704057807517aa2f3c0b28bda815f30541778c0e806304540358195031a02bc01883f109060fb406e8c0c822b06b41de806b022a06540c680af02ae00c424183ed079a0f240d9802504ca09240ec82a71e561ee45ce8bdd0f5a0b745e241b389060fb45fc8c2d0b720e3c59287c50f561eec4078bcd07ce03e20d6c0af00d606540c680311f5a2f1424183ed0492076a018c0311f5a2f520abc0af07e206340ab8c2500d606546218391019630020abc0af032a120c1f6806b02ae09240d680fb019607d41c780450e8e38cc14281b303d231241638bcc83d3)) (q (ReplayFast.packedGroup 6 0x1dc0048ae710021d0416980451ed2050a00fc077001e37cc6ec8391004a007c6b18077001e37c41f7828d1b8637cc0fc8023016217f40188d3b0a7a05ac1558619082a37940828ca4806307e41f78077001e002466b806d00160dd40148ca51c9a047c6f284d901e2121c016c689018900a60048290804701dc00786db09fa066200fc077001e376401283910012335c7938d631a76007c6e1800303120c34058401f80ee003c7938d3b1ac6002466b8f69060608dc65240138056081c00f8081055e18e41838422801b37f466d8d671be234fc5008ca8801301bc008801d001a0024011803100ba003c2e1801300220034018801d005201742e1827d014a00241fe81410246003c0058023005a00d46e28d5b1b9236e46e581111b8500b66568c8503ea00b201ac035208a07d46b08d6b01a2358a01ac7410e8a1edc3c2880f005e37aa018c05d0fee0042014c077138201dc82d801100ee00a420183fd001e0034011801d04fa00c40928dec8063004403b812308060ff4007801d001a002c0048019006200b41f68acf1ac237940888dd680630074006800b00ee003c17f81f5059201046b1402d803201143a087b7005e1a3400887471c661d243bd8eb7005a05146b1402f9bce09946eb402d8e8e38cc3a087b71d6203cc75b82f51bb2096c6f740199bd635a46f9868d03ea120c26d80188053004403b8403001e00740068009004600b4009c12d04fa002c00a80450e921d1c74a8e3300ce00a40178013030a00ec6b4402f9bda37ec0758e00805b416c03b400d80de0032014ccad194a069c651400d82060032013c1f11ac9008669d81f11ac50036008801d001a2df40a78d12801b01940064013894e37f42ff8df6801b004400e8009004600340a78056801b004418f8b9117062e340888b4a8013004400e8077001e048c201803d006e00240a78b4b063e2de45be8b8d167e16e40f8814507220fb42418dac801300440358037003a01dc201803d07fa003c011800b04fa009c05a80091bda02c46568d4307da120c03e81fb02f2105418982bd1bfd00260088027007a01ac00e807704fa002c01b80210806048c5b6800f00f23e2455e8013001a039415b82cb05fe3bb405280450e921dec0168009005100b66f58d3900fe3582013c011007a007403b800b08060ff40078023004e37b47008de101620e440658d6a804f004400e800b00d600dc03b8403007a048c0078023004e056c26c80291bca37ac6518095030a1b046f48003057a3c741e8825908ce02ec21886b5005a00e443840298022007403b800f007a00dc005806b04fa100c091868d00220fb400582ff003201141ee84830e921d040188d631be61dec0a240278022007403b800f007a00dc005807900d609f4010840302462db4011835906f60dac75a828f004e0184059804d01ca08c411782b71e860bfc2ef8029025a117c3578035005e025203ccb7916fa011c59f406b80221fdc03b4037802201dc3fb803680cf37fc6f4882d1be100ee1308e50806f00440e68077006e088c1b5823c806f00440e680770ac63c9c0918b6d003a0084201800f00461b5c01b8ab90472085401d828f0cba0c7c5c88b8716fa01e45c6403b8022085401e801d00ee09f4793840300c21ffc09482b7014a083400a80450e921dec0f385b30b7237f201bc011039a01dc201812316da0ff401b8027017a018402680b3045e0c540ad8459031d00de008801d039a01dc2b1800b007a3c9c01186b90042100c0918b6d001e00dc29e8191041a00ec1bd828f063e2de45be8b8d0722032a01dc181015100de0088077001e0074010840300461b5c01e8f27039a158c35c812316da0ff455a8037051e0f441bd866f00ce00ec6e5403d802201dc01e81cd0ac6170a01ec01100d601dc0d08223042a0ff40078faf00be01840278023158a396c15b812316da00740108403007a07b45cd8ab9170e0a3a035c01100ee208c2e1403d80d60e44012803d00f6021403c8d6303a234ea042cd6b03a2350a03dcd671a7e16e40b082c303cd01e636085fd07de0b844ab8a8d101a13240b1406b9bbe37846ec8d5f1bba34dc1708813168100f66fe8d691a8204fc0e8403b804600746f08af31bfd008e008802309de01dc0918101109d008e008840300460174008800f0246024c20182211cf204e2018cd3b1a82090c6954023802200740188023007600cc01e403b803a345a018c011004601ac00e802102460ff41c084fd02b200ec5b681411e1e056c07e8f89044608ec0f682071bd2371c5038ca880470044035801d004216fc03c812307fa0e0427e815916da0504787815b0186039c10680b51f12002c1118abd03ee08f401181bb006101e600e807b00f100ee008801d0042048c1c084fd16da00ec7878fea80f72c846844079803a371403a827080ef01bc02e406b802201ac201805c80df100c008406b802200740108123070213f45b68f0f02b63e24111803b047608f400f8187075a11b41d4406587fa004202ec011003a00f202bc29d002101261248d6680770044111836d160d00de0428176806b271401c886a8063407c39d803e805f1a343448a4c8053041c4b3803710d900761fb8010803303ec062401787de047200ac2a30015004600883f50052004600e8015189600bc626801118aa09145e74011802a) (ReplayFast.packedGroup 6 0x377401bc48d009100d60078009006a07ac01b8df119b61234124820c806f00245908aff0636333200ac077001e00541ea81bd006a07ac10682650f721d0c00485b9006e37c466d803b195100de0048b2103f2099c64b40359bba376c5908db8802b004403b802b081a0b3c2868531002a0c7c6ee8ddb193a06c42fd85b10e52002a00ac077001e002401a8df719b237bc5c185b115ce1d0400a403580ee003c00482650f721d0c00a8b0b16fa2e1c011c48d15fd005603b802b03623abc00a8f248033004c00f8077005600241ec83ef025a0fa46fb8cdb1bfa2e1c6ee8d3f09e2371c1328e47081a1ee46b38ca90a621d640348ea9036207ca009c01307da0fa400c8d411bd63dc46e4401980260fa41f683db003e01dc00780191a7634dc7d98d391a6a04dc6a186c10bfe093a00cc3ed003e01dc00780191bca375c6b08037159e04446f64019840e0fa403b800f1ee204bc6dc8dc31f96356c0888dca8027007c03b800f0056002401180350026335c5be8def1be637641248265090e1ee46f287430242002c077821a8027081c03b8009003216e401c8cd3091a004c00580ef03ea05c407080d71bae3274733810b10a1004e008801900720c7c00f82f500ee00ac09080131bae00dc6dc8b251bc203443d582dd1939006600f82f500ee003c0048b8d19ba00f46f580371c02006426d800b00263724068814705c632aa009c0130d4206aa01ec00919ba2e3400f807700563dc41ea80731956048400581f501c100ee029800900d21234012839115ce399c3a087610e5e38640ee4039804a0e44103801f00ee00242dc803b1ee204bc1ea803900e604446538cd900d2014c5a7848d03be41a409e403b8b72007c17a8077001200dc01c811119b2379c573817109b61f7c0058281082a02048048dc501a2329a01cc00919be06746fd40378022081c03b800f0056002427e83811e1e02347bb80c1038a072c7f640358022008c2df801f00ee003c0048d631aca357c6b48cc3168a2d241c88265091a1ee43de87430fc21f0c3e685b70b6a00d46b080f1008a00dc6b584fd1a66014201bc6c109b60a1475b84cd04061a1c21e82a8806b007c6b28d691abe09943df872d0f721eb42a98077001e358c17a8207001213c47b8826f07aa356c6b580731e0a1b042ff8c85082a1674034822d0902020c0a688fa8047007c03b800f001235046608d3b1a6e3ecc24682491a55007e0088077001e007c01a80231e4e34ac6a08d370b720e4401b8d350006350c7c584fd009634e201bcf27006e00246608f690606320c16c8b4e806f0fb41f48d3920ba34d2011c0350046007c03b800919b637f46ee8d3f091a0e440e685631ace002c00a85b901de032c06b8de905060aac1f48dc6806b008c01b80350072359c7b48303057a4174642800b082a358412a82a1053d00e60048cc2806b007c0118035072200dc01d8009007a336c181905d007100f600f8023006a0e4401b803b004a05b403b800f0056002401e8b871ed232a4006802900160a64096403d9ed20c0c82e800b1402032c651403b801233746fe8f69060600066b48cab0002002a01bc035004a0e440118077001e002401b8cdd1b9237f41f480031ad2380401484fd0702018c0608caa806f00d41c88023003e01dc0078009006e336c0018cc319be3e2c10880398266335201bc035004a0e440b68023003e01dc2468037001600e40368a01031202943988c96807301dc01180350722009400f848d006e002c1068077001e00240018d5b1ad60f047c584fd0702018c6b080c100e100de03b800f006e00e410880031ad500e61068076806f07c40b080371b8e0fa41418eb10efa1cbc02280c9140500de03b800f0422000c14d8dcb042a0fa453d40358046007c03b800f001237746698ddf1abe00d46dc800303120c346f040359abe00246698f6906063274500800a804701dc00483ef00ea008c1ef83911bbe36e401a8d3703fe00dc29282d3193a202475881dc806f008c1c88ddf006a34dc0ff807700ea36e40048cd3000e0f7c1f7800f1bae03c402287490e821d1474a8ec70e9e14ec08b8de1014213f41108381036a32740ac82f9064a08ea01ac07700ea36e41f7853d02d60aac1668d5f0c3210546eb8de103f2087c64e402380ee01d41f7801f0012008c01a803719ba3334660853d02d60aac1668cc30c32105466a8cdf03f2087c63c403780ee01d41f785bf091a00dc6e48d350b6208340fc8017169e03c40778c971b82178c005403787de01dc01583d1006e13c476d842b0a4a1fbc09d8d41190614a42d88b4f036208fa01bc48d07de01dc01b84330c3202840b5850d1a86350469c8b3b15e900de24680090286005c1f78d691a56358446c82cd04ed00d603b8075001234dc6698db90a7a0aac2468d5f0c320bf400b402380ee01d41f7801f001207fc0118cd31bbe36e42d88b4f07a23d2c64e8e9b0e823c2c6eb402383fe01dc03a83ef003e002401181dd0e921d0474a80310b622d3c7a48ccd05a63352018c009004a3374016c0291ad1008e0ff807700ea007c004802319ba3724655848d0a4a02846f58e0101e2136c016402383fe05b403b807507de00242d88023192e33343988ae71b821d0478540238b620fbc03b8009004631e430c85250142143466a8cdf104a200457a402387de))) (q (q (ReplayFast.packedGroup 6 0xc00e8017006a006c00c8001004e014c037802f00260e4401282650f721c947b8801d0012058400a401ba0ba000a00bc003003a00840078023091a01bc01783ef002e07fc004801b00262bfc155801880370154001401787de0074037802f0b62008400780230002009c00b8b4e801b0074000802701d200840078023091a003200bc39100230194009400d80ca004c1c880170029000e00e803080030194009802100060034000859900610006007804d002200340008029003600d2014c0110059006e0078689004600c424184db13820ae411280c480070e5c01d8003018200441cb803b014a0ebc1e0800d0036009427e81a9001600a4778822500820f5401b84788083004400681a9003603047788225001600947cf8037887601441d987b90e860112014c03b001a06a40058011072e02941d783c1082a0e743d587b7018e00a40738051061500a601d8551018200cc00d8539008213f4019800f0a6e19ac04c85a906fe071c014803702a9004608582cf006200ec008842f162d00461cb803b0007003c001803e801b1cc4012800d002200b401883e5007600cc02b4011801a00940078391005a0024011803107ca120c01d83c1006600bc0608049007e136c360804b0876004420a8f05008f1eac1218014802300ec0078023006600bc24183e500220f8c015c5b90029004601d800f0046011c0058033005e1f3417881170056005424183e514f60854008402b821200a401580cf050e3f0c02d404b837e0eca024c3c100760844005804b01f6084c1858741082a1edc78c400d875e3da40068049003200b400483c307da016401a803300823cd44e083b5201e007c3dc80f10e86226c02281090095016600c80090092270400f80f1024e0052000c0010641015e00082f680a300040eb404f80020b52026c001011d012e000869a80930004168404380022c42020c001037100465ad8010807f0004556403d958a004201dc01100020c2201ccfaf002100de74c8010806b00046c74031800235fa017c0011b2100b60008d88805300045aa40278002321a011c0011b1500860008cfa803f000466240198002363200ac0011a9d004e0008d86801b00040ea4009800234ba003c123002100162fe817b1e91000600883f70022100c00883fd0012001c0098cdd1bbe0e4401280011bd60fb4002802d19550016002800b00ee042400682090012004c66e80011bd603c41f68ddf004a0e44003816d003e35a409f8f7b05ce013c04b40058012004c66e80011bd603c41f6801f1bf2377c1e18025072201dc0078df3091a001c0b682db171207ec109804700621d243a087451c0232ac3b78e1f0e7a13f41c080c1007e056c08b80048003004c6ef83910012337403b800f1be60034003816d09e21cc4053800080270034003801f00ee003c00480130382005466b8cd3004a05441328739199a1ee405a87430032008408d81370016337c80986c10bfe064a010c009002a001c00f800d0026334c03b800f007633541f68249198500660048cd304ca1efc3968553078601dc0738069055a31e466f8f350bfe3e6a00ac01f000e0034009816d00ee003c004801501ce01a407880ef00160dd4104817f026a006413287390f7a02d43e6815d02a613642788117007637947db8dec803332743988dd6802b001c00f800d002605b403b800f002a376400c83ed07d2375c6dc8731023632740058a011abd006603b800f1bb212345b881c11abe07c40b085b900da011400587490e820dd4104876f0ef6387c3c7823502e63c445018319072a0e4c42b851d042e046414982c0802b001c00f800d002607040b6802502a20f0c13285530f721efc3a1872d002a2bb4022800b03e21d0c02281ed00ee003c0108d5b023635840d78d6b0bfe136c2cd850d036d00560128391003e001c006801304ca1f0412387b90eee1dac3ac873902a20f641f68043000a00540b08a03019a1cba00ac077001e356c6b08d63026e13c40208d6a800b40640e08e8301a60354002805902e605d431e82950a2202e43a987330f123b4415d82bf16921f2a009c16d00ee003c0048cd91bde376c1c8802500262b3c7e587310236329c0058a011ac9004e0048cd90026329c0148d64802705b40098077001e37bc3988de7002a1d040138044802b090c6b240138012336403b806901e2329c3988de6801b001c0b6801f00ee003c0048013001a37dc66c8def1bb60fbc2d881ff091a0e440b1812b169e1ee40788ca70e6200ba006c013000e05b403b800f001200546ee8739016a006409684f10e62402c006800a8033002466d8077001e00dc6f84015838200241f78af10bf616c40ff85191bb2334c2e78233091a3d92009c011000e05b400f8077001e002466e8df31bbe37f46fc848d07220fbc0ff8519006232ac3988deb01e205f470084fd016d001e00f8077001e0024009800719ba37cc6ef8dfd1bf212341c88b211ad2005c6e4806901e232ac1678dea800f0064009801f00ee003c00480071a7e330469d8d3700463eca003c0190026007c03b800f0012005401d8007062e37dc66c8de70e8203c48108d64800f00440048077001e005401d8035007216c457f8dd919a6375c07880eb1abe005c00581f9000e0dd410282b901be05bc13d403b83c637942468cd48073003c0048df119b6) (ReplayFast.packedGroup 4 0x2a004c01f0026000c01d83e9006600bc0158ae6800f001400f800300760fa403280130042003c011848d006600bc758813d002900160328003007600cc00080270042003c003803d007204040118e7900be13c43d0818310fd000e001801d0042003400f800520b600b2002c01d000a00d4010806f005e003c011848307da002401f80170422005400c82490021005e00e80210002009c07b83ed001e008c241806f005e005c0228eb1002a04f40084017803a002e028800a801300740108001004e03dc00780230906136c004800b0d1a0144062400980060074010800f0046136c037802f0d821b6c006801f0002009c07b83ed000a00d400380ff056a0054368891b10a60b2412180090e82038a002c01d0042003400f806f005e003c0118001004e16c41f78017005a03dc00d86db0bfa06140d3909500161f7c0f680ff134e001200dc01d004216fc007804c802f000c00e8021001a416c00f400d803a005c0068034802f000c00e8001004e005c01680ed0042003c011848d0b7e006c29a804f057a10540f2803f09b60094179401b803a005c01683ed0042003c011848d00de00bc00c801b0026092400a401b8036000c00e83c71dd20024012c1f10029006e00e8019002e00b4037802f0002009c77d87410f6e0994008401780ca)) (q (ReplayFast.packedGroup 1 0xcc01783e9000a00b4010800f004601940218047101d0016001803b07d20004013800500ca004c010800f09e2008c00381dd00121eac78284150336) (ReplayFast.packedGroup 0 0x1d00060e3c000803b004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27626 : (runProg 6 (evenMask 217) (s27626,get4 s27626 0) p27626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h103 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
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
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s27626 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u6 Z1115 6),Z5587,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7103 u7 7) u85 85),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2870,(R Z7817 u40 40),Z2870,Z2870⟩⟩,⟨⟨Z491,Z5066,Z491,Z491⟩,⟨(R u91 Z1384 91),Z5787,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),(R Z7196 u16 16),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z701,(R Z5161 u120 120),Z701,Z701⟩,⟨Z1524,(R Z6202 u40 40),Z1524,Z1524⟩,⟨Z2485,(R (R Z7436 u16 16) u40 40),Z2485,Z2485⟩,Z3284⟩,⟨⟨Z914,Z5383,Z914,Z914⟩,⟨Z1652,(R Z6614 u40 40),Z1652,Z1652⟩,⟨Z2656,(R Z7646 u24 24),Z2656,Z2656⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3840,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1181,Z5669,Z1181,Z1181⟩,⟨(R u108 Z2144 108),(R (R Z7120 u7 7) u40 40),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z531 27),Z5086,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z5854,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z7260,Z2342,Z2342⟩,Z3193⟩,⟨⟨Z751,Z5180,Z751,Z751⟩,⟨Z1544,(R (R Z6317 u16 16) u40 40),Z1544,Z1544⟩,⟨Z2558,(R Z7479 u16 16),Z2558,Z2558⟩,(R Z3316 u120 120)⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨(R Z1737 u2 2),(R Z7043 u7 7),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2675,Z7693,Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3878,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1254,(R Z5734 u120 120),Z1254,Z1254⟩,⟨(R Z2193 u44 44),(R Z7140 u7 7),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z604 108),Z5106,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1461,Z5950,Z1461,Z1461⟩,⟨Z2383,(R Z7312 u40 40),Z2383,Z2383⟩,Z3219⟩,⟨⟨Z775,Z5220,Z775,Z775⟩,⟨(R u27 Z1571 27),Z6393,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,(R Z7544 u40 40),Z2585,Z2585⟩,Z3372⟩,⟨⟨(R u4 Z1005 4),(R Z5469 u120 120),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1822 4),(R Z7066 u7 7),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2760,(R Z7742 u40 40),Z2760,Z2760⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4667,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,Z5762,Z1350,Z1350⟩,⟨(R u108 Z2258 108),(R Z7163 u7 7),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3073 u44 44)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5132,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1505,(R (R Z6138 u7 7) u40 40),Z1505,Z1505⟩,⟨Z2464,Z7383,Z2464,Z2464⟩,Z3267⟩,⟨⟨(R u1 Z836 1),Z5322,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6517,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2627,(R (R Z7606 u40 40) u85 85),Z2627,Z2627⟩,Z3449⟩,⟨⟨Z1051,Z5493,Z1051,Z1051⟩,⟨(R u37 Z1885 37),(R Z7085 u7 7),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7775 u40 40),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1136,Z5597,Z1136,Z1136⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7107 u7 7) u24 24),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u57 Z2916 57)⟩,⟨⟨Z501,Z5071,Z501,Z501⟩,⟨(R u91 Z1389 91),(R Z5812 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2287 37),(R Z7232 u24 24),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3172⟩,⟨⟨Z709,Z5165,Z709,Z709⟩,⟨Z1530,(R Z6262 u40 40),Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R (R Z7445 u16 16) u40 40),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3294⟩,⟨⟨Z923,(R Z5399 u120 120),Z923,Z923⟩,⟨Z1656,(R Z6621 u40 40),Z1656,Z1656⟩,⟨Z2660,(R (R Z7661 u24 24) u40 40),Z2660,Z2660⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5692,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2152,(R Z7126 u7 7),Z2152,Z2152⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z548 91),Z5090,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z5863 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2351,(R Z7269 u40 40),Z2351,Z2351⟩,Z3199⟩,⟨⟨Z755,Z5184,Z755,Z755⟩,⟨Z1548,(R Z6328 u16 16),Z1548,Z1548⟩,⟨Z2570,(R Z7490 u85 85),Z2570,Z2570⟩,Z3323⟩,⟨⟨(R u91 Z967 91),Z5443,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z7049 u7 7),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2695 u120 120),(R Z7707 u40 40),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u103 Z344 103),Z3883,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5739 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2200 108),(R Z7144 u7 7),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z624,(R Z5111 u120 120),Z624,Z624⟩,⟨Z1483,(R (R Z6110 u7 7) u16 16),Z1483,Z1483⟩,⟨Z2395,(R Z7345 u40 40),Z2395,Z2395⟩,Z3241⟩,⟨⟨Z809,Z5271,Z809,Z809⟩,⟨(R u91 Z1585 91),(R (R Z6419 u40 40) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2590,(R (R Z7567 u24 24) u85 85),Z2590,Z2590⟩,Z3378⟩,⟨⟨Z1022,Z5474,Z1022,Z1022⟩,⟨(R u108 Z1849 108),(R (R Z7071 u7 7) u16 16),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2771,(R Z7746 u40 40),Z2771,Z2771⟩,Z3666⟩⟩,⟨⟨⟨Z459,Z4939,Z459,Z459⟩,⟨Z1356,Z5771,Z1356,Z1356⟩,⟨(R u108 Z2262 108),(R Z7167 u7 7),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u6 Z676 6),Z5137,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1509,(R Z6150 u7 7),Z1509,Z1509⟩,⟨(R u108 Z2468 108),(R Z7401 u16 16),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3271⟩,⟨⟨(R u65 Z866 65),Z5332,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,Z6548,Z1636,Z1636⟩,⟨Z2644,(R (R Z7610 u40 40) u85 85),Z2644,Z2644⟩,Z3488⟩,⟨⟨(R Z1067 u5 5),Z5497,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z7090 u7 7),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2808,(R Z7805 u40 40),Z2808,Z2808⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5616,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z7112 u7 7) u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z507,Z5076,Z507,Z507⟩,⟨Z1394,Z5842,Z1394,Z1394⟩,⟨(R u37 Z2296 37),Z7242,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3178⟩,⟨⟨(R Z718 u70 70),Z5172,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1535,(R Z6293 u16 16),Z1535,Z1535⟩,⟨Z2545,(R (R Z7462 u16 16) u40 40),Z2545,Z2545⟩,Z3303⟩,⟨⟨Z927,Z5403,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6628 u40 40),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2664,(R (R Z7665 u24 24) u40 40),Z2664,Z2664⟩,Z3575⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3863,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1232,Z5700,Z1232,Z1232⟩,⟨(R u108 Z2157 108),(R Z7131 u7 7),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z558 91),Z5094,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R Z5871 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z7285,Z2367,Z2367⟩,Z3203⟩,⟨⟨Z760,Z5190,Z760,Z760⟩,⟨Z1553,(R Z6338 u16 16),Z1553,Z1553⟩,⟨Z2577,(R Z7509 u24 24),Z2577,Z2577⟩,Z3328⟩,⟨⟨(R u91 Z977 91),Z5448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,(R (R Z7053 u7 7) u16 16),Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z7711 u40 40),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5750,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R (R Z7149 u7 7) u40 40),Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z639 u5 5),Z5115,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1496,(R (R Z6118 u7 7) u85 85),Z1496,Z1496⟩,⟨(R u103 Z2416 103),Z7358,(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3258⟩,⟨⟨Z822,Z5290,Z822,Z822⟩,⟨(R u91 Z1592 91),(R (R Z6462 u24 24) u40 40),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R Z7572 u24 24) u85 85),Z2594,Z2594⟩,Z3417⟩,⟨⟨Z1033,Z5481,Z1033,Z1033⟩,⟨(R u108 Z1858 108),(R (R Z7076 u7 7) u16 16),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2777,Z7758,Z2777,Z2777⟩,Z3708⟩⟩,⟨⟨⟨Z472,Z4990,Z472,Z472⟩,⟨(R u27 Z1371 27),Z5776,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2267 108),(R Z7171 u7 7),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3100⟩,⟨⟨(R u6 Z680 6),Z5151,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1513,(R Z6156 u7 7),Z1513,Z1513⟩,⟨(R u108 Z2474 108),(R (R (R Z7411 u16 16) u24 24) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3275⟩,⟨⟨Z898,Z5361,Z898,Z898⟩,⟨Z1643,(R Z6571 u40 40),Z1643,Z1643⟩,⟨Z2648,(R Z7623 u85 85),Z2648,Z2648⟩,Z3496⟩,⟨⟨(R u6 Z1101 6),(R Z5504 u120 120),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R Z7094 u7 7),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R Z2827 u39 39),(R Z7809 u40 40),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3833,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1163,(R Z5649 u120 120),Z1163,Z1163⟩,⟨Z2126,(R (R Z7116 u7 7) u24 24),Z2126,Z2126⟩,(R u121 Z2935 121)⟩,⟨⟨Z511,Z5082,Z511,Z511⟩,⟨(R u27 Z1400 27),Z5850,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2333,Z7252,Z2333,Z2333⟩,Z3186⟩,⟨⟨Z737,Z5176,Z737,Z737⟩,⟨Z1539,(R (R Z6304 u16 16) u24 24),Z1539,Z1539⟩,⟨Z2554,(R (R Z7466 u16 16) u40 40),Z2554,Z2554⟩,(R Z3312 u120 120)⟩,⟨⟨Z932,Z5409,Z932,Z932⟩,⟨Z1726,(R (R Z7038 u7 7) u16 16),Z1726,Z1726⟩,⟨Z2668,(R Z7675 u24 24),Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3873,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5708,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2168,(R Z7135 u7 7),Z2168,Z2168⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5099,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1449,Z5910,Z1449,Z1449⟩,⟨(R Z2378 u109 109),(R (R Z7299 u16 16) u40 40),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3208⟩,⟨⟨Z768,Z5212,Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z6349 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2581,(R Z7540 u40 40),Z2581,Z2581⟩,Z3351⟩,⟨⟨Z985,Z5465,Z985,Z985⟩,⟨(R u103 Z1808 103),(R (R Z7060 u7 7) u40 40),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u37 Z2716 37),(R Z7733 u40 40),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4343,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1330,Z5756,Z1330,Z1330⟩,⟨(R u108 Z2254 108),(R Z7159 u7 7),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z647,Z5127,Z647,Z647⟩,⟨Z1501,(R Z6130 u7 7),Z1501,Z1501⟩,⟨Z2435,(R Z7373 u40 40),Z2435,Z2435⟩,Z3263⟩,⟨⟨(R Z827 u72 72),Z5310,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,(R Z6502 u40 40),Z1606,Z1606⟩,⟨Z2618,(R Z7584 u85 85),Z2618,Z2618⟩,Z3443⟩,⟨⟨(R Z1040 u68 68),Z5488,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1875 37),(R (R Z7080 u7 7) u16 16),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z7771 u40 40),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R Z481 u2 2),Z5056,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1380 91),Z5782,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),(R Z7180 u40 40),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z690,Z5155,Z690,Z690⟩,⟨Z1517,(R Z6162 u7 7),Z1517,Z1517⟩,⟨(R u108 Z2478 108),(R (R Z7419 u16 16) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3279⟩,⟨⟨(R Z908 u2 2),Z5377,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1648,(R Z6608 u40 40),Z1648,Z1648⟩,⟨Z2652,(R (R Z7635 u24 24) u40 40),Z2652,Z2652⟩,Z3521⟩,⟨⟨(R u6 Z1105 6),Z5530,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7098 u7 7) u85 85),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u103 Z2852 103),(R Z7813 u40 40),(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1117 u24 24),Z5593,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7104 u7 7) u85 85),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R Z2881 u24 24),Z7839,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z495,Z5067,Z495,Z495⟩,⟨(R u91 Z1385 91),Z5788,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),(R Z7207 u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3158⟩,⟨⟨Z703,Z5162,Z703,Z703⟩,⟨Z1525,(R Z6204 u40 40),Z1525,Z1525⟩,⟨(R u57 Z2490 57),(R Z7438 u16 16),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3285⟩,⟨⟨Z918,Z5388,Z918,Z918⟩,⟨Z1653,(R Z6616 u40 40),Z1653,Z1653⟩,⟨Z2657,(R Z7648 u24 24),Z2657,Z2657⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨Z1182,Z5670,Z1182,Z1182⟩,⟨(R u108 Z2145 108),(R Z7123 u7 7),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z541 91),Z5087,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),(R Z5857 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z7266 u40 40),Z2345,Z2345⟩,Z3194⟩,⟨⟨Z752,Z5181,Z752,Z752⟩,⟨Z1545,(R (R Z6318 u16 16) u40 40),Z1545,Z1545⟩,⟨Z2560,(R Z7482 u16 16),Z2560,Z2560⟩,Z3317⟩,⟨⟨(R u27 Z941 27),Z5424,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1758,(R Z7044 u7 7),Z1758,Z1758⟩,⟨Z2676,Z7696,Z2676,Z2676⟩,Z3614⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z3880,(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5735,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2195 u44 44),(R Z7141 u7 7),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z610 108),Z5107,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1467,(R Z6101 u7 7),Z1467,Z1467⟩,⟨Z2388,(R (R Z7324 u40 40) u85 85),Z2388,Z2388⟩,Z3233⟩,⟨⟨Z776,Z5221,Z776,Z776⟩,⟨(R u27 Z1572 27),(R Z6406 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2586,(R Z7545 u40 40),Z2586,Z2586⟩,Z3373⟩,⟨⟨(R Z1011 u24 24),Z5470,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u4 Z1828 4),(R (R Z7068 u7 7) u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2762,(R Z7743 u40 40),Z2762,Z2762⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4671,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5767,Z1353,Z1353⟩,⟨(R u108 Z2259 108),(R Z7164 u7 7),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3074⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5134 u120 120),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1506,(R (R Z6139 u7 7) u40 40),Z1506,Z1506⟩,⟨Z2465,Z7385,Z2465,Z2465⟩,Z3268⟩,⟨⟨(R u1 Z842 1),(R Z5323 u120 120),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6520,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2630,(R (R Z7607 u40 40) u85 85),Z2630,Z2630⟩,Z3462⟩,⟨⟨(R Z1063 u5 5),Z5494,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u39 39),(R Z7086 u7 7),(R (R u37 (R Z1888 u5 5) 37) u39 39),(R (R u37 (R Z1888 u5 5) 37) u39 39)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7793,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3818,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1139,(R Z5604 u120 120),Z1139,Z1139⟩,⟨(R u57 Z2067 57),(R (R Z7108 u7 7) u24 24),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2924 57)⟩,⟨⟨Z504,Z5072,Z504,Z504⟩,⟨(R u91 Z1391 91),(R Z5832 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),(R Z7234 u24 24),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3173⟩,⟨⟨Z710,Z5169,Z710,Z710⟩,⟨Z1531,(R Z6264 u40 40),Z1531,Z1531⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7449 u16 16),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3297⟩,⟨⟨Z924,Z5400,Z924,Z924⟩,⟨Z1657,(R Z6622 u40 40),Z1657,Z1657⟩,⟨Z2661,(R (R Z7662 u24 24) u40 40),Z2661,Z2661⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),Z5695,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2154 108),(R Z7127 u7 7),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2946⟩,⟨⟨(R u91 Z550 91),Z5091,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5865 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2353,(R Z7270 u40 40),Z2353,Z2353⟩,Z3200⟩,⟨⟨Z757,(R Z5187 u120 120),Z757,Z757⟩,⟨Z1550,(R Z6332 u16 16),Z1550,Z1550⟩,⟨Z2571,(R (R Z7493 u40 40) u85 85),Z2571,Z2571⟩,Z3325⟩,⟨⟨(R u91 Z970 91),Z5444,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1762 u97 97),(R Z7050 u7 7),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2696 u120 120),(R Z7708 u40 40),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u103 Z346 103),Z3884,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5747 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R (R Z7146 u7 7) u40 40),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z628,Z5112,Z628,Z628⟩,⟨Z1489,(R Z6113 u7 7),Z1489,Z1489⟩,⟨Z2401,Z7347,Z2401,Z2401⟩,Z3246⟩,⟨⟨Z810,(R Z5273 u120 120),Z810,Z810⟩,⟨(R u91 Z1586 91),(R (R Z6420 u40 40) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2591,(R (R Z7568 u24 24) u85 85),Z2591,Z2591⟩,Z3380⟩,⟨⟨Z1026,Z5475,Z1026,Z1026⟩,⟨(R u108 Z1852 108),(R (R Z7072 u7 7) u16 16),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2774,(R Z7747 u40 40),Z2774,Z2774⟩,Z3668⟩⟩,⟨⟨⟨Z463,Z4964,Z463,Z463⟩,⟨Z1357,Z5773,Z1357,Z1357⟩,⟨(R u108 Z2263 108),(R Z7168 u7 7),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u108 Z3095 108)⟩,⟨⟨Z677,Z5148,Z677,Z677⟩,⟨Z1510,(R Z6152 u7 7),Z1510,Z1510⟩,⟨Z2471,(R (R Z7403 u16 16) u40 40),Z2471,Z2471⟩,Z3272⟩,⟨⟨(R Z878 u85 85),Z5333,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1640,Z6560,Z1640,Z1640⟩,⟨Z2645,(R (R Z7611 u40 40) u85 85),Z2645,Z2645⟩,Z3489⟩,⟨⟨(R Z1068 u5 5),(R Z5499 u120 120),(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u37 Z1913 37),(R Z7091 u7 7),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2811,(R Z7806 u40 40),Z2811,Z2811⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u70 70),(R Z5634 u120 120),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7113 u7 7) u24 24),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 Z2932 121)⟩,⟨⟨Z508,Z5078,Z508,Z508⟩,⟨(R u27 Z1395 27),(R Z5847 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7245,Z2329,Z2329⟩,Z3180⟩,⟨⟨(R Z722 u70 70),Z5173,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1536,(R Z6296 u16 16),Z1536,Z1536⟩,⟨Z2547,(R (R Z7463 u16 16) u40 40),Z2547,Z2547⟩,Z3306⟩,⟨⟨Z929,(R Z5404 u120 120),Z929,Z929⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6660,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2665,(R (R Z7666 u24 24) u40 40),Z2665,Z2665⟩,Z3579⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3864,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1238,(R Z5704 u120 120),Z1238,Z1238⟩,⟨(R u108 Z2158 108),(R Z7132 u7 7),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z560,Z5095,Z560,Z560⟩,⟨(R u91 Z1430 91),Z5872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z7289,Z2371,Z2371⟩,Z3204⟩,⟨⟨Z761,Z5191,Z761,Z761⟩,⟨(R u27 Z1554 27),(R Z6340 u16 16),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,(R Z7514 u40 40),Z2578,Z2578⟩,Z3337⟩,⟨⟨(R u91 Z979 91),(R Z5450 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u39 39),(R (R Z7056 u7 7) u24 24),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u37 Z2710 37),Z7719,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4187,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z5751,Z1307,Z1307⟩,⟨(R u108 Z2250 108),(R (R Z7150 u7 7) u40 40),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z640 u5 5),Z5116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),(R (R Z6121 u7 7) u24 24),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u103 Z2417 103),(R Z7362 u40 40),(R u103 Z2417 103),(R u103 Z2417 103)⟩,Z3259⟩,⟨⟨(R Z824 u72 72),Z5301,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6463 u24 24) u40 40),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R (R Z7573 u24 24) u85 85),Z2600,Z2600⟩,Z3433⟩,⟨⟨(R Z1036 u68 68),Z5485,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1861 108),(R (R Z7077 u7 7) u16 16),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2778,Z7763,Z2778,Z2778⟩,Z3713⟩⟩,⟨⟨⟨Z475,Z5014,Z475,Z475⟩,⟨(R u27 Z1377 27),Z5778,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),(R Z7172 u7 7),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z681,Z5152,Z681,Z681⟩,⟨Z1514,(R Z6158 u7 7),Z1514,Z1514⟩,⟨Z2475,(R (R Z7412 u16 16) u85 85),Z2475,Z2475⟩,Z3276⟩,⟨⟨(R Z904 u2 2),Z5373,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1644,(R Z6572 u40 40),Z1644,Z1644⟩,⟨Z2649,(R Z7624 u85 85),Z2649,Z2649⟩,Z3512⟩,⟨⟨Z1102,(R Z5505 u120 120),Z1102,Z1102⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R (R Z7095 u7 7) u24 24) u85 85),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R Z2829 u39 39),(R Z7810 u40 40),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1169 u7 7) u24 24),(R Z5659 u120 120),(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨Z2134,(R (R Z7117 u7 7) u24 24),Z2134,Z2134⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z518 27),Z5083,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z5851,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2336,Z7255,Z2336,Z2336⟩,Z3187⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z5177,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1541,(R Z6312 u16 16),Z1541,Z1541⟩,⟨Z2555,(R (R Z7467 u16 16) u40 40),Z2555,Z2555⟩,Z3313⟩,⟨⟨Z933,(R Z5412 u120 120),Z933,Z933⟩,⟨Z1733,(R Z7039 u7 7),Z1733,Z1733⟩,⟨Z2670,(R Z7679 u24 24),Z2670,Z2670⟩,Z3595⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3874,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5710,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2170,(R Z7136 u7 7),Z2170,Z2170⟩,(R u57 Z2954 57)⟩,⟨⟨Z592,Z5100,Z592,Z592⟩,⟨Z1455,(R Z5922 u40 40),Z1455,Z1455⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7301 u16 16),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3209⟩,⟨⟨Z770,Z5214,Z770,Z770⟩,⟨(R u27 Z1565 27),(R Z6369 u40 40),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2582,(R Z7541 u40 40),Z2582,Z2582⟩,Z3352⟩,⟨⟨Z989,Z5466,Z989,Z989⟩,⟨(R Z1815 u97 97),(R Z7063 u7 7),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2720 37),Z7736,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4423,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R Z5757 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2255 108),(R Z7160 u7 7),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z656,Z5128,Z656,Z656⟩,⟨Z1502,(R Z6133 u7 7),Z1502,Z1502⟩,⟨Z2438,(R Z7374 u40 40),Z2438,Z2438⟩,Z3264⟩,⟨⟨(R Z828 u72 72),Z5317,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1628 u24 24),(R Z6504 u40 40),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2621,(R (R Z7589 u40 40) u85 85),Z2621,Z2621⟩,Z3445⟩,⟨⟨(R Z1041 u68 68),(R Z5490 u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1876 37),(R (R Z7081 u7 7) u16 16),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z7772 u40 40),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3722⟩⟩,⟨⟨⟨(R Z484 u2 2),Z5058,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1381 91),(R Z5783 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),Z7182,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u6 Z691 6),Z5156,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1519,(R Z6166 u7 7),Z1519,Z1519⟩,⟨(R u108 Z2479 108),(R (R (R Z7426 u16 16) u24 24) u40 40),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3281⟩,⟨⟨(R Z909 u2 2),(R Z5378 u120 120),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1649,(R Z6610 u40 40),Z1649,Z1649⟩,⟨Z2653,(R Z7639 u24 24),Z2653,Z2653⟩,Z3524⟩,⟨⟨(R u6 Z1112 6),Z5545,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R (R Z7099 u7 7) u40 40) u85 85),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2860,(R Z7814 u40 40),Z2860,Z2860⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,(R Z5594 u120 120),Z1132,Z1132⟩,⟨(R u103 Z2009 103),(R (R Z7105 u7 7) u85 85),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7841,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z497,(R Z5069 u120 120),Z497,Z497⟩,⟨(R u91 Z1387 91),Z5796,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2284 37),(R (R Z7219 u40 40) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3166⟩,⟨⟨Z704,Z5163,Z704,Z704⟩,⟨Z1526,(R Z6241 u85 85),Z1526,Z1526⟩,⟨(R u121 Z2516 121),(R Z7439 u16 16),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3291⟩,⟨⟨Z920,(R Z5393 u120 120),Z920,Z920⟩,⟨Z1654,(R Z6618 u40 40),Z1654,Z1654⟩,⟨Z2658,(R Z7649 u24 24),Z2658,Z2658⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1183,Z5671,Z1183,Z1183⟩,⟨(R u108 Z2147 108),(R Z7124 u7 7),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z544 91),Z5088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R Z5859 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R Z7267 u40 40),Z2348,Z2348⟩,Z3197⟩,⟨⟨Z753,Z5182,Z753,Z753⟩,⟨Z1546,(R (R Z6319 u16 16) u40 40),Z1546,Z1546⟩,⟨Z2561,(R Z7485 u16 16),Z2561,Z2561⟩,Z3319⟩,⟨⟨(R u27 Z945 27),Z5431,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7045 u7 7) u40 40),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2688,(R Z7697 u40 40),Z2688,Z2688⟩,Z3616⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3881,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5736,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),(R Z7142 u7 7),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z612 u68 68),Z5108,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1470,(R Z6105 u7 7),Z1470,Z1470⟩,⟨Z2389,(R (R Z7335 u24 24) u40 40),Z2389,Z2389⟩,Z3234⟩,⟨⟨Z806,Z5233,Z806,Z806⟩,⟨(R u91 Z1580 91),(R (R Z6417 u40 40) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2587,Z7554,Z2587,Z2587⟩,Z3375⟩,⟨⟨Z1016,Z5471,Z1016,Z1016⟩,⟨(R u4 Z1834 4),(R (R (R Z7069 u7 7) u16 16) u85 85),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2764,(R Z7744 u40 40),Z2764,Z2764⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4719 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,Z5768,Z1354,Z1354⟩,⟨(R u108 Z2260 108),(R Z7165 u7 7),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5135,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1507,(R (R Z6140 u7 7) u40 40),Z1507,Z1507⟩,⟨(R u108 Z2466 108),Z7394,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3269⟩,⟨⟨(R u1 Z849 1),Z5324,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1634,(R Z6538 u40 40),Z1634,Z1634⟩,⟨Z2641,(R (R Z7608 u40 40) u85 85),Z2641,Z2641⟩,Z3463⟩,⟨⟨(R Z1065 u5 5),(R Z5495 u120 120),(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u37 Z1910 37),(R (R Z7087 u7 7) u40 40),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2806,(R Z7803 u40 40),Z2806,Z2806⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5608,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z7109 u7 7) u24 24),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2929 57)⟩,⟨⟨Z505,Z5073,Z505,Z505⟩,⟨(R u91 Z1392 91),(R Z5834 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z7235 u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨Z713,Z5170,Z713,Z713⟩,⟨Z1533,Z6280,Z1533,Z1533⟩,⟨Z2541,(R Z7450 u16 16),Z2541,Z2541⟩,Z3300⟩,⟨⟨Z925,Z5401,Z925,Z925⟩,⟨Z1658,(R Z6624 u40 40),Z1658,Z1658⟩,⟨Z2662,(R (R Z7663 u24 24) u40 40),Z2662,Z2662⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u85 85),Z5696,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2155 108),(R Z7128 u7 7),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z554 91),Z5092,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5869 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2354,(R Z7271 u40 40),Z2354,Z2354⟩,Z3201⟩,⟨⟨Z758,(R Z5188 u120 120),Z758,Z758⟩,⟨Z1551,(R Z6333 u16 16),Z1551,Z1551⟩,⟨Z2573,(R Z7495 u85 85),Z2573,Z2573⟩,Z3326⟩,⟨⟨(R u91 Z971 91),Z5445,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7051 u7 7),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2698 u120 120),(R Z7709 u40 40),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3885,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5748 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z7147 u7 7) u40 40),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z630,Z5113,Z630,Z630⟩,⟨(R Z1494 u85 85),(R Z6114 u7 7),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2403 u39 39),(R Z7354 u40 40),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3247⟩,⟨⟨Z815,Z5275,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z6441 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R (R Z7569 u24 24) u85 85),Z2592,Z2592⟩,Z3412⟩,⟨⟨Z1028,Z5478,Z1028,Z1028⟩,⟨(R u108 Z1855 108),(R (R Z7073 u7 7) u16 16),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2775,Z7755,Z2775,Z2775⟩,Z3670⟩⟩,⟨⟨⟨Z465,Z4965,Z465,Z465⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨(R u108 Z2264 108),(R Z7169 u7 7),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3096⟩,⟨⟨Z678,Z5149,Z678,Z678⟩,⟨Z1511,(R Z6153 u7 7),Z1511,Z1511⟩,⟨(R u108 Z2472 108),(R Z7405 u16 16),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3273⟩,⟨⟨Z883,Z5356,Z883,Z883⟩,⟨Z1641,(R Z6569 u40 40),Z1641,Z1641⟩,⟨Z2646,(R Z7619 u85 85),Z2646,Z2646⟩,Z3491⟩,⟨⟨Z1095,Z5500,Z1095,Z1095⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z7092 u7 7),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2813,(R Z7807 u40 40),Z2813,Z2813⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5637,Z1148,Z1148⟩,⟨Z2117,(R (R Z7114 u7 7) u24 24),Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨Z509,Z5079,Z509,Z509⟩,⟨(R u27 Z1397 27),(R Z5848 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2330,Z7248,Z2330,Z2330⟩,Z3181⟩,⟨⟨(R Z723 u70 70),(R Z5174 u120 120),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1537,(R (R Z6297 u16 16) u85 85),Z1537,Z1537⟩,⟨Z2551,(R (R Z7464 u16 16) u40 40),Z2551,Z2551⟩,Z3309⟩,⟨⟨Z930,Z5405,Z930,Z930⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6676,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2666,(R Z7673 u24 24),Z2666,Z2666⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1248 u72 72),Z5705,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2161,(R Z7133 u7 7),Z2161,Z2161⟩,(R u57 Z2951 57)⟩,⟨⟨Z565,Z5096,Z565,Z565⟩,⟨Z1446,Z5898,Z1446,Z1446⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7295 u16 16) u24 24),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3205⟩,⟨⟨Z764,Z5192,Z764,Z764⟩,⟨(R u27 Z1558 27),(R Z6341 u16 16),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2579,(R Z7523 u40 40),Z2579,Z2579⟩,Z3339⟩,⟨⟨(R u91 Z980 91),Z5454,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u39 39),(R Z7057 u7 7),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u37 Z2712 37),Z7720,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4319,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,Z5752,Z1324,Z1324⟩,⟨(R u108 Z2251 108),(R (R Z7151 u7 7) u40 40),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z642 u5 5),Z5117,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),(R (R Z6122 u7 7) u24 24),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u103 Z2425 103),(R Z7371 u40 40),(R u103 Z2425 103),(R u103 Z2425 103)⟩,Z3260⟩,⟨⟨(R Z825 u72 72),Z5305,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z6464 u24 24) u40 40),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,(R (R Z7575 u24 24) u85 85),Z2606,Z2606⟩,Z3437⟩,⟨⟨(R Z1038 u68 68),Z5486,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1867 u68 68),(R (R Z7078 u7 7) u16 16),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2779,Z7767,Z2779,Z2779⟩,Z3716⟩⟩,⟨⟨⟨Z478,Z5020,Z478,Z478⟩,⟨(R u91 Z1378 91),(R Z5779 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),Z7177,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z688 6),(R Z5153 u120 120),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1515,(R Z6160 u7 7),Z1515,Z1515⟩,⟨Z2476,(R (R (R Z7415 u16 16) u40 40) u85 85),Z2476,Z2476⟩,Z3277⟩,⟨⟨(R Z906 u2 2),Z5375,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1646,(R Z6605 u40 40),Z1646,Z1646⟩,⟨Z2650,(R Z7627 u85 85),Z2650,Z2650⟩,Z3517⟩,⟨⟨(R u6 Z1103 6),Z5506,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7096 u7 7) u85 85),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R Z2830 u39 39),(R Z7811 u40 40),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1173 u7 7) u24 24),Z5665,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z2135,(R Z7118 u7 7),Z2135,Z2135⟩,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),(R Z5084 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z5852,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,(R Z7257 u40 40),Z2339,Z2339⟩,Z3188⟩,⟨⟨(R Z747 u16 16),Z5178,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1542,(R Z6314 u16 16),Z1542,Z1542⟩,⟨Z2556,(R Z7474 u16 16),Z2556,Z2556⟩,(R Z3314 u120 120)⟩,⟨⟨Z934,(R Z5414 u120 120),Z934,Z934⟩,⟨(R Z1734 u2 2),(R (R Z7040 u7 7) u85 85),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2672,(R Z7689 u40 40),Z2672,Z2672⟩,Z3602⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3875,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5713 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2181,(R (R Z7137 u7 7) u40 40),Z2181,Z2181⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z598 108),Z5101,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1456,Z5938,Z1456,Z1456⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7302 u16 16),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3210⟩,⟨⟨Z771,Z5215,Z771,Z771⟩,⟨(R u27 Z1566 27),(R Z6370 u40 40),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2583,(R Z7542 u40 40),Z2583,Z2583⟩,Z3353⟩,⟨⟨(R u4 Z999 4),Z5467,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1818,(R Z7064 u7 7),Z1818,Z1818⟩,⟨Z2722,Z7739,Z2722,Z2722⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4467,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z5758,Z1345,Z1345⟩,⟨(R u108 Z2256 108),(R Z7161 u7 7),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z665 u69 69),Z5129,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1503,(R Z6134 u7 7),Z1503,Z1503⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z7375 u40 40),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3265⟩,⟨⟨(R Z829 u72 72),Z5319,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1629 u16 16),Z6509,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2623,(R Z7593 u85 85),Z2623,Z2623⟩,Z3446⟩,⟨⟨Z1044,Z5491,Z1044,Z1044⟩,⟨(R u37 Z1882 37),(R (R Z7082 u7 7) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z7773 u40 40),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3724⟩⟩,⟨⟨⟨(R Z485 u2 2),Z5059,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1382 91),(R Z5784 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),(R Z7191 u16 16),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z698,Z5158,Z698,Z698⟩,⟨Z1520,(R Z6181 u85 85),Z1520,Z1520⟩,⟨(R u108 Z2480 108),(R (R Z7428 u16 16) u24 24),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3282⟩,⟨⟨Z911,Z5379,Z911,Z911⟩,⟨Z1650,(R Z6612 u40 40),Z1650,Z1650⟩,⟨Z2654,(R Z7640 u24 24),Z2654,Z2654⟩,Z3525⟩,⟨⟨Z1113,Z5548,Z1113,Z1113⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7101 u7 7) u85 85),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2861,(R Z7815 u40 40),Z2861,Z2861⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z5595,Z1134,Z1134⟩,⟨(R u103 Z2042 103),(R (R Z7106 u7 7) u85 85),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7850,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z499,Z5070,Z499,Z499⟩,⟨(R u91 Z1388 91),Z5805,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),(R (R Z7230 u24 24) u40 40),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3170⟩,⟨⟨Z707,Z5164,Z707,Z707⟩,⟨Z1527,(R Z6261 u40 40),Z1527,Z1527⟩,⟨(R u121 Z2523 121),(R Z7440 u16 16),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3293⟩,⟨⟨Z922,Z5394,Z922,Z922⟩,⟨Z1655,(R Z6620 u40 40),Z1655,Z1655⟩,⟨Z2659,(R (R Z7652 u24 24) u40 40),Z2659,Z2659⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,Z5685,Z1184,Z1184⟩,⟨Z2150,(R Z7125 u7 7),Z2150,Z2150⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z546 91),Z5089,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z5860,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2350,(R Z7268 u40 40),Z2350,Z2350⟩,Z3198⟩,⟨⟨Z754,(R Z5183 u120 120),Z754,Z754⟩,⟨Z1547,(R (R Z6320 u16 16) u40 40),Z1547,Z1547⟩,⟨Z2568,(R (R Z7489 u24 24) u85 85),Z2568,Z2568⟩,Z3321⟩,⟨⟨(R u91 Z964 91),Z5432,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7048 u7 7),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2694 u120 120),(R Z7706 u40 40),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3619⟩⟩,⟨⟨⟨Z343,Z3882,Z343,Z343⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5737,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2198 108),(R Z7143 u7 7),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z621,Z5109,Z621,Z621⟩,⟨Z1476,(R (R Z6109 u7 7) u16 16),Z1476,Z1476⟩,⟨Z2392,(R Z7337 u24 24),Z2392,Z2392⟩,Z3240⟩,⟨⟨Z807,Z5256,Z807,Z807⟩,⟨(R u91 Z1584 91),(R (R Z6418 u40 40) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,Z7563,Z2589,Z2589⟩,Z3376⟩,⟨⟨Z1019,Z5472,Z1019,Z1019⟩,⟨(R u108 Z1846 108),(R (R (R Z7070 u7 7) u16 16) u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2766,(R Z7745 u40 40),Z2766,Z2766⟩,Z3665⟩⟩,⟨⟨⟨Z455,Z4911,Z455,Z455⟩,⟨Z1355,(R Z5770 u120 120),Z1355,Z1355⟩,⟨(R u108 Z2261 108),(R Z7166 u7 7),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨Z1508,(R Z6145 u7 7),Z1508,Z1508⟩,⟨(R u108 Z2467 108),(R (R Z7399 u16 16) u24 24),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3270⟩,⟨⟨(R u65 Z859 65),Z5326,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,(R Z6540 u40 40),Z1635,Z1635⟩,⟨Z2642,(R (R Z7609 u40 40) u85 85),Z2642,Z2642⟩,Z3465⟩,⟨⟨(R Z1066 u5 5),Z5496,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1911 37),(R Z7089 u7 7),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2807,(R Z7804 u40 40),Z2807,Z2807⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5610,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u121 Z2093 121),(R (R (R Z7110 u7 7) u24 24) u40 40),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z506,Z5074,Z506,Z506⟩,⟨(R u91 Z1393 91),Z5841,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),(R Z7240 u40 40),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3175⟩,⟨⟨Z716,Z5171,Z716,Z716⟩,⟨Z1534,Z6285,Z1534,Z1534⟩,⟨Z2544,(R (R Z7453 u16 16) u40 40),Z2544,Z2544⟩,Z3302⟩,⟨⟨Z926,Z5402,Z926,Z926⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6626 u40 40),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2663,(R (R Z7664 u24 24) u40 40),Z2663,Z2663⟩,Z3574⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3862,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1229,Z5699,Z1229,Z1229⟩,⟨(R u108 Z2156 108),(R (R Z7129 u7 7) u40 40),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z555 91),Z5093,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z5870 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2355,Z7280,Z2355,Z2355⟩,Z3202⟩,⟨⟨Z759,(R Z5189 u120 120),Z759,Z759⟩,⟨Z1552,(R Z6336 u16 16),Z1552,Z1552⟩,⟨Z2574,(R (R Z7504 u24 24) u40 40),Z2574,Z2574⟩,Z3327⟩,⟨⟨(R u91 Z973 91),Z5447,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,(R Z7052 u7 7),Z1765,Z1765⟩,⟨(R Z2699 u120 120),(R Z7710 u40 40),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3635⟩⟩,⟨⟨⟨Z406,Z3891,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5749 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,(R (R Z7148 u7 7) u40 40),Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z637,Z5114,Z637,Z637⟩,⟨(R Z1495 u85 85),(R (R Z6117 u7 7) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2406 u39 39),Z7356,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3257⟩,⟨⟨Z816,Z5276,Z816,Z816⟩,⟨(R u91 Z1591 91),(R (R Z6461 u24 24) u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2593,(R (R (R Z7570 u24 24) u40 40) u85 85),Z2593,Z2593⟩,Z3415⟩,⟨⟨Z1030,Z5479,Z1030,Z1030⟩,⟨Z1856,(R (R (R Z7074 u7 7) u16 16) u40 40),Z1856,Z1856⟩,⟨Z2776,Z7756,Z2776,Z2776⟩,Z3707⟩⟩,⟨⟨⟨Z471,Z4981,Z471,Z471⟩,⟨(R u27 Z1363 27),(R Z5775 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2265 108),(R Z7170 u7 7),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u6 Z679 6),Z5150,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1512,(R Z6154 u7 7),Z1512,Z1512⟩,⟨(R u108 Z2473 108),(R Z7408 u16 16),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3274⟩,⟨⟨Z887,Z5360,Z887,Z887⟩,⟨Z1642,(R Z6570 u40 40),Z1642,Z1642⟩,⟨Z2647,(R Z7620 u85 85),Z2647,Z2647⟩,Z3495⟩,⟨⟨Z1100,(R Z5503 u120 120),Z1100,Z1100⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z7093 u7 7),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2815,(R Z7808 u40 40),Z2815,Z2815⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5647 u120 120),Z1161,Z1161⟩,⟨Z2122,(R (R Z7115 u7 7) u24 24),Z2122,Z2122⟩,(R u121 Z2934 121)⟩,⟨⟨Z510,Z5081,Z510,Z510⟩,⟨(R u27 Z1398 27),(R Z5849 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,(R Z7249 u40 40),Z2332,Z2332⟩,Z3183⟩,⟨⟨Z724,Z5175,Z724,Z724⟩,⟨Z1538,(R (R Z6300 u16 16) u85 85),Z1538,Z1538⟩,⟨Z2553,(R (R Z7465 u16 16) u40 40),Z2553,Z2553⟩,(R Z3311 u120 120)⟩,⟨⟨Z931,(R Z5408 u120 120),Z931,Z931⟩,⟨Z1712,Z6700,Z1712,Z1712⟩,⟨Z2667,(R Z7674 u24 24),Z2667,Z2667⟩,Z3591⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3868,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z1249 u120 120),Z5707,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2163,(R Z7134 u7 7),Z2163,Z2163⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z567 4),(R Z5098 u120 120),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1447,(R Z5902 u85 85),Z1447,Z1447⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z7296 u16 16),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3207⟩,⟨⟨Z765,Z5193,Z765,Z765⟩,⟨(R u27 Z1559 27),(R Z6348 u16 16),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,(R Z7531 u40 40),Z2580,Z2580⟩,Z3341⟩,⟨⟨(R u91 Z982 91),Z5464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,(R Z7058 u7 7),Z1801,Z1801⟩,⟨(R u37 Z2714 37),Z7727,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4327,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1329,Z5755,Z1329,Z1329⟩,⟨(R u108 Z2253 108),(R Z7158 u7 7),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z643 u5 5),Z5126,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1500,(R Z6125 u7 7),Z1500,Z1500⟩,⟨(R Z2431 u109 109),(R Z7372 u40 40),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3262⟩,⟨⟨Z826,(R Z5309 u120 120),Z826,Z826⟩,⟨(R u91 Z1598 91),Z6497,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,(R (R Z7580 u40 40) u85 85),Z2616,Z2616⟩,Z3441⟩,⟨⟨(R Z1039 u68 68),Z5487,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1874 37),(R (R Z7079 u7 7) u16 16),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2797,(R Z7770 u40 40),Z2797,Z2797⟩,Z3718⟩⟩,⟨⟨⟨(R Z480 u2 2),(R Z5053 u120 120),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1379 91),Z5780,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),Z7179,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z689 6),Z5154,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1516,(R Z6161 u7 7),Z1516,Z1516⟩,⟨Z2477,(R (R Z7418 u16 16) u85 85),Z2477,Z2477⟩,Z3278⟩,⟨⟨(R Z907 u2 2),Z5376,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1647,(R Z6606 u40 40),Z1647,Z1647⟩,⟨Z2651,(R Z7629 u85 85),Z2651,Z2651⟩,Z3519⟩,⟨⟨Z1104,Z5507,Z1104,Z1104⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7097 u7 7) u85 85),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R Z2832 u39 39),(R Z7812 u40 40),(R Z2832 u39 39),(R Z2832 u39 39)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R Z5668 u120 120),Z1180,Z1180⟩,⟨(R Z2140 u44 44),(R Z7119 u7 7),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z528 27),Z5085,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1404 27),(R Z5853 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z7259,Z2341,Z2341⟩,Z3192⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z5179 u120 120),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1543,(R Z6316 u16 16),Z1543,Z1543⟩,⟨Z2557,(R Z7475 u16 16),Z2557,Z2557⟩,(R Z3315 u120 120)⟩,⟨⟨Z935,Z5416,Z935,Z935⟩,⟨(R Z1735 u2 2),(R (R Z7041 u7 7) u24 24),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2673,Z7691,Z2673,Z2673⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3876,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5716,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2188,(R Z7139 u7 7),Z2188,Z2188⟩,(R u121 Z2973 121)⟩,⟨⟨Z603,Z5103,Z603,Z603⟩,⟨Z1457,Z5946,Z1457,Z1457⟩,⟨Z2382,(R Z7303 u16 16),Z2382,Z2382⟩,Z3211⟩,⟨⟨Z773,Z5219,Z773,Z773⟩,⟨(R u27 Z1570 27),(R Z6372 u40 40),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,(R Z7543 u40 40),Z2584,Z2584⟩,Z3359⟩,⟨⟨(R u4 Z1003 4),Z5468,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1821,(R Z7065 u7 7),Z1821,Z1821⟩,⟨Z2753,Z7740,Z2753,Z2753⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4527,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5760,Z1347,Z1347⟩,⟨(R u108 Z2257 108),(R Z7162 u7 7),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3052⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5131,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1504,(R (R Z6137 u7 7) u40 40),Z1504,Z1504⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z7376 u40 40),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3266⟩,⟨⟨Z830,Z5320,Z830,Z830⟩,⟨(R (R Z1630 u16 16) u24 24),Z6513,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2626,(R (R Z7597 u40 40) u85 85),Z2626,Z2626⟩,Z3447⟩,⟨⟨Z1047,Z5492,Z1047,Z1047⟩,⟨(R u37 Z1883 37),(R Z7084 u7 7),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z7774 u40 40),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨Z488,Z5065,Z488,Z488⟩,⟨(R u91 Z1383 91),(R Z5785 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),(R (R Z7194 u16 16) u40 40),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z700,Z5159,Z700,Z700⟩,⟨Z1521,(R Z6201 u40 40),Z1521,Z1521⟩,⟨Z2481,(R (R Z7430 u16 16) u24 24),Z2481,Z2481⟩,Z3283⟩,⟨⟨Z913,Z5381,Z913,Z913⟩,⟨Z1651,(R Z6613 u40 40),Z1651,Z1651⟩,⟨Z2655,(R (R Z7644 u24 24) u40 40),Z2655,Z2655⟩,Z3530⟩,⟨⟨(R u6 Z1114 6),Z5550,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7102 u7 7) u85 85),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2864,(R Z7816 u40 40),Z2864,Z2864⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27626 ok27626)
