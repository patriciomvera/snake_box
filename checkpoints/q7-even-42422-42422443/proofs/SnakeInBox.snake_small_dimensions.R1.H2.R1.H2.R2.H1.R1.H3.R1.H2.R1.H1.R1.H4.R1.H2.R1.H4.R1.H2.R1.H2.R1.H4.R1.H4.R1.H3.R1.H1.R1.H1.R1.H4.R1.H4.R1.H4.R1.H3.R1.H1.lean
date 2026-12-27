import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s40475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 86441664369572614550765582) (lf 878307491057238046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023615) (lf 8264898035527627112476) (lf 2023615) (lf 2023615)) (node (lf 117661972889752) (lf 1112503470458011718) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 15235063971) (lf 900827139937992756) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 1144000075715772444) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 6936696424625011425292) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7674638256168252850312) (lf 3506535) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6789194545579406164104) (lf 1135032463510175844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 103364428267546) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 109960827043851) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 1080962876280012852) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966972615) (lf 1112492471583473678) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 114362497499206) (lf 991351) (lf 991351)))) (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 122608365592719) (lf 864783491928686632) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526453) (lf 9371720694350722990108) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 8190984947447971807240) (lf 14967070931) (lf 14967070931))) (node (node (lf 1206988891270258698) (lf 3375433) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 99517413531813) (lf 102262634995770) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 900806794946347038) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 7305757406889440149516) (lf 15101321425) (lf 15101321425))) (node (node (lf 14295474329) (lf 3473779) (lf 14295474329) (lf 14295474329)) (node (lf 3288703013) (lf 1080947483117223960) (lf 3288703013) (lf 3288703013)) (node (lf 8486466157489704943750) (lf 8486511185782886891584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1648386740367179822) (lf 7674584212968361459744) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 18143888236557) (lf 138551552508028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751766673) (lf 7084252369413516525592) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966728) (lf 10737836064) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114833147))) (node (node (node (lf 1351813) (lf 3522847) (lf 1351813) (lf 1351813)) (node (lf 53330676293661) (lf 878297596391964716) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325083) (lf 8855274910680699322396) (lf 12819325083) (lf 12819325083)) (node (lf 12839492372788973043740) (lf 6936714436824497684488) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 96217938927759) (lf 3375445) (lf 96217938927759) (lf 96217938927759)) (node (lf 11342766243) (lf 954873085252239432) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 810740299956912168) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 7674566188674247294990) (lf 1876069) (lf 1876069))) (node (node (lf 10268893319) (lf 3441021) (lf 10268893319) (lf 10268893319)) (node (lf 103915728511117) (lf 783713206245113886) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 9127780360) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 8191291205416773091360) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684861595) (lf 954870333587488792) (lf 12684861595) (lf 12684861595)) (node (lf 417811) (lf 8264916047727113371672) (lf 417811) (lf 417811)) (node (lf 186924762046546) (lf 12013928496) (lf 186924762046546) (lf 186924762046546)) (lf 139105067049149))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 123705863938201) (lf 1144021519279570988) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221912093) (lf 8412724189696705167388) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701903) (lf 8117459179931387346952) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 114909770817679) (lf 3293535) (lf 114909770817679) (lf 114909770817679)) (node (lf 10920724715757726105608) (lf 1080981571400237142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575613) (lf 9298167911833444024360) (lf 12953575613) (lf 12953575613)) (node (lf 15504023753) (lf 8117459183229922230286) (lf 15504023753) (lf 15504023753))) (node (node (lf 10805780631) (lf 13087211531) (lf 10805780631) (lf 10805780631)) (node (lf 11745419407) (lf 864785696119324716) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 9395658764) (lf 14832738445) (lf 14832738445)) (node (lf 8121131109) (lf 7305757426680649449520) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1302559) (lf 1302559)) (node (lf 9002857885867424759972) (lf 6862900449926877265948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 13288529990) (lf 14430036119) (lf 14430036119)) (lf 17114734817)))) (node (node (node (node (lf 90119) (lf 3178761) (lf 90119) (lf 90119)) (node (lf 122606352326811) (lf 1008913529518686238) (lf 122606352326811) (lf 122606352326811)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1112511167039520838) (lf 6376104027) (lf 6376104027))) (node (node (lf 6198790635083801870468) (lf 3309885) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351717) (lf 1035935128759353396) (lf 1351717) (lf 1351717)) (node (lf 106115557138589) (lf 9297915704756752678942) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332689952801) (lf 6936714439023520940044) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5570256915) (lf 3260781) (lf 5570256915) (lf 5570256915)) (node (lf 15772000419) (lf 1135033563021803622) (lf 15772000419) (lf 15772000419)) (node (lf 1859779) (lf 9371909854331165917228) (lf 1859779) (lf 1859779)) (node (lf 8389435437) (lf 114359544709146) (lf 8389435437) (lf 8389435437))) (node (node (lf 85232590957988797898440714) (lf 117657408552971) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318524526761) (lf 1080969473349779520) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412361) (lf 16577052686) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089207) (lf 122059750096976) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 1008898681950502923) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 7822203199355556839452) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8190993954647226564616) (lf 16846119067) (lf 16846119067))) (node (node (lf 112710479126669) (lf 3490121) (lf 112710479126669) (lf 112710479126669)) (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1026907584512950302) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 120955675049996) (lf 1843421) (lf 1843421))) (node (node (lf 810733705035399300) (lf 3375481) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 33538124849165) (lf 774704907478728732) (lf 33538124849165) (lf 33538124849165)) (node (lf 180324806475784) (lf 9298185950421209350228) (lf 180324806475784) (lf 180324806475784)) (node (lf 925777) (lf 7674638256163890004000) (lf 925777) (lf 925777))) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 51129237069837) (lf 51129237069837)) (node (lf 132503030800529) (lf 6198817661073102192664) (lf 132503030800529) (lf 132503030800529)) (node (lf 8855446076609906933904) (lf 936847139521822752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17114816699))) (node (node (node (lf 4764803079) (lf 3293473) (lf 4764803079) (lf 4764803079)) (node (lf 10625756967207516225564) (lf 900827139401121836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026805) (lf 8265006121918684200988) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 6936768480020026228744) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 927828394321764486) (lf 3408215) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745419427) (lf 1035937878545055816) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 8264979106917989695528) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 90169483231246) (lf 15369789605) (lf 15369789605))) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (node (lf 26941189316623) (lf 1008893187614048286) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 936823497270362120) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 7674638258362913259556) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730843) (lf 1035935126880305176) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466515) (lf 8855220865286147522584) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 990890336124108848) (lf 14832804051) (lf 14832804051)) (lf 139104664395965))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 900827139535339566) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570810909) (lf 9298167905236374257692) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451359) (lf 5682236762817187397644) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 114908697043081) (lf 3440993) (lf 114908697043081) (lf 114908697043081)) (node (lf 11342766245) (lf 1026943873429831776) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171361) (lf 6641611587432091074604) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503794345) (lf 6936696432321592819738) (lf 15503794345) (lf 15503794345))) (node (node (lf 10805780631) (lf 85771571191836) (lf 10805780631) (lf 10805780631)) (node (lf 26941189365801) (lf 1026915282704957484) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376005711) (lf 891811141905858572) (lf 6376005711) (lf 6376005711)) (node (lf 8389566549) (lf 122057602613296) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165851) (lf 954870333855924252) (lf 52229017165851) (lf 52229017165851)) (node (lf 516119) (lf 8264852999531353325596) (lf 516119) (lf 516119)) (node (lf 15101255893) (lf 13959618640) (lf 15101255893) (lf 15101255893)) (lf 16980517057)))) (node (node (node (node (lf 286731) (lf 3326217) (lf 286731) (lf 286731)) (node (lf 122606352326799) (lf 107212987891742) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 999920075568562268) (lf 8255168603) (lf 8255168603))) (node (node (lf 7379454317793767399558) (lf 3440961) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528894308389) (lf 1144021519816441908) (lf 55528894308389) (lf 55528894308389)) (node (lf 103915996946589) (lf 9371720695450234617886) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585320401457250336) (lf 8117306059743079727116) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 102266259734690) (lf 1135039060579942512) (lf 102266259734690) (lf 102266259734690)) (node (lf 98530627489893313900199942) (lf 1080958476622889004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 200119438573612) (lf 8117459189826991996954) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 102815008776339) (lf 123158389719136) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318524493969) (lf 1080987065535823968) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271052884099144) (lf 806241100657721370) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1693419988264583224) (lf 8191345269503022563398) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 18144022470681) (lf 1035935127954047016) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751533025091634) (lf 8855220867485170778140) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718605853) (lf 8117261021547782684680) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 918828892453732493) (lf 3293515) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412490009117514285188) (lf 1026927930309902400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 6862963506918730334248) (lf 4228243487) (lf 4228243487)) (node (lf 1843409) (lf 8191246158425383026700) (lf 1843409) (lf 1843409))) (node (node (lf 954862087519223940) (lf 3473785) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11879686309) (lf 954848892573876252) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 806222407751811080) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974481) (lf 108862389141536) (lf 1974481) (lf 1974481))) (node (node (lf 51131384602653) (lf 878296495538143256) (lf 51131384602653) (lf 51131384602653)) (node (lf 8855234388183685070992) (lf 8412426949922274918424) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 846775147242684452) (lf 6107619411) (lf 6107619411)) (lf 8389615709))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 123705863954589) (lf 1008913530458210348) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504365) (lf 8412670146501176623132) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 103363220307976) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 79724190736521) (lf 3178845) (lf 79724190736521) (lf 79724190736521)) (node (lf 15503515783) (lf 1144024269602144328) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 8265006128515753967656) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913024071) (lf 7674638246268285353998) (lf 6913024071) (lf 6913024071))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 3288719375) (lf 783718703803252776) (lf 3288719375) (lf 3288719375)) (node (lf 1794255) (lf 806222408020246540) (lf 1794255) (lf 1794255)) (node (lf 2056419) (lf 114360215797796) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 1135014318682636312) (lf 103914654638221) (lf 103914654638221)) (node (lf 11363716797751741530148) (lf 8265006119719660945432) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 12617932860) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014))) (node (node (node (lf 9740205143286557491204) (lf 3522869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8264866511433774596240) (lf 1008913530592428078) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95509714830349899919622172) (lf 1026906485001322524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 8190993956846249820172) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 97317584773257) (lf 3375461) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318121808009) (lf 1080987068958376032) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559201) (lf 783720901215895596) (lf 12953559201) (lf 12953559201)) (node (lf 16174882985) (lf 90170288537626) (lf 16174882985) (lf 16174882985))) (node (node (lf 1319065) (lf 107213659177000) (lf 1319065) (lf 1319065)) (node (lf 62125695688745) (lf 1144008873016803372) (lf 62125695688745) (lf 62125695688745)) (node (lf 647239) (lf 999897532962947084) (lf 647239) (lf 647239)) (node (lf 7852433461) (lf 8191291214212866113584) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165839) (lf 1035935127148740636) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515687) (lf 9297870667660967264284) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 14764925020) (lf 15101255833) (lf 15101255833)) (lf 139654890127552)))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 1106053) (lf 1106053)) (node (lf 105014032031887) (lf 878296496611885096) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120705081) (lf 8486276978811053899804) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 76974940848136) (lf 14967087323) (lf 14967087323))) (node (node (lf 221195) (lf 3162439) (lf 221195) (lf 221195)) (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 837756400163045406) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 7674638245168773726220) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 12147990675) (lf 3342703) (lf 12147990675) (lf 12147990675)) (node (lf 128655344124066) (lf 756688309945958424) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489772093634) (lf 1008901982096457774) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523751471) (lf 8191345245313766752282) (lf 8523751471) (lf 8523751471))) (node (node (lf 981886983952629915) (lf 131951059927107) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132503030849681) (lf 1135032460087623780) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085556881) (lf 936847139119169562) (lf 123709085556881) (lf 123709085556881)) (lf 8389615707))) (node (node (node (lf 1122437) (lf 3326235) (lf 1122437) (lf 1122437)) (node (lf 53328528793625) (lf 92367030345768) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 8855247889082935050268) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 7305631303900850290696) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 9961593105863866925062) (lf 3244369) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1368103) (lf 107215269593152) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8855220874082240544808) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 6936669404126758780942) (lf 6913040483) (lf 6913040483))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 11611185293) (lf 85771571626012) (lf 11611185293) (lf 11611185293)) (node (lf 1712329) (lf 806241099449761800) (lf 1712329) (lf 1712329)) (node (lf 1007733) (lf 7674737335355692335136) (lf 1007733) (lf 1007733))) (node (node (lf 88521223397517) (lf 864774695634010123) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466419) (lf 6346436649659320827928) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 16577232932) (lf 1744981) (lf 1744981)) (lf 8389369917))) (node (node (node (lf 11208302727) (lf 3424553) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910161) (lf 1080958476085649452) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860061) (lf 9371900838335818137628) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 114358336749576) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 88520417992841) (lf 3342685) (lf 88520417992841) (lf 88520417992841)) (node (lf 26940786647049) (lf 1080980471888609364) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779502624) (lf 8265096200508301541416) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007335) (lf 108861181181966) (lf 15504007335) (lf 15504007335))) (node (node (lf 1261038684137005078) (lf 107215269134347) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12819243183) (lf 1008898685172187176) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 1112477078286237708) (lf 1925339) (lf 1925339)) (node (lf 1859763) (lf 8117459195324550135844) (lf 1859763) (lf 1859763))) (node (node (lf 14832345229) (lf 878294296783290396) (lf 14832345229) (lf 14832345229)) (node (lf 134702591025317) (lf 1080947481506611224) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038163) (lf 990895284127760444) (lf 14967038163) (lf 14967038163)) (lf 1148555360443547838))) (node (node (node (lf 84122371432583) (lf 3473719) (lf 84122371432583) (lf 84122371432583)) (node (lf 8265006124671490523280) (lf 1135014320159031342) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187757) (lf 1080949680529866780) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 7305604284502109274124) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 6493974569610265067656) (lf 3539301) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11342749833) (lf 1144037463741677664) (lf 11342749833) (lf 11342749833)) (node (lf 12953460897) (lf 9297969755648862617644) (lf 12953460897) (lf 12953460897)) (node (lf 126459139653800) (lf 96767358402586) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 101715631349897) (lf 107214061830190) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446957) (lf 1080959577745129518) (lf 62126769446957) (lf 62126769446957)) (node (lf 647183) (lf 806234502782550030) (lf 647183) (lf 647183)) (node (lf 16443547861) (lf 122058407919676) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431771) (lf 1135014318951071772) (lf 52231030431771) (lf 52231030431771)) (node (lf 1466535) (lf 6641584557038233780252) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 14899142750) (lf 14295834777) (lf 14295834777)) (lf 138554573062336))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 88521357615255) (lf 900827138461597726) (lf 88521357615255) (lf 88521357615255)) (node (lf 1368215) (lf 8412471988117571960860) (lf 1368215) (lf 1368215)) (node (lf 123159665246360) (lf 990900775847247923) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 110511187435657) (lf 3440955) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368227) (lf 954870335466537012) (lf 1368227) (lf 1368227)) (node (lf 103916399599773) (lf 9372080982320913285148) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297))) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550791341) (lf 1144039662764933220) (lf 12550791341) (lf 12550791341)) (node (lf 811075) (lf 8265096202707324796972) (lf 811075) (lf 811075)) (node (lf 8389533797) (lf 7305757414586021543962) (lf 8389533797) (lf 8389533797))) (node (node (lf 85231410240267290920763402) (lf 109964250185800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11216124835161333678124) (lf 1080966174814896186) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13893165199) (lf 9529876494) (lf 13893165199) (lf 13893165199)) (node (lf 1040503) (lf 120959567364166) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 7010483411371519295630) (lf 878307491728326696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622761) (lf 6641611578635998052380) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 6936615357632695353352) (lf 16846151899) (lf 16846151899))) (node (node (lf 9887652997285959254020) (lf 3408201) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 125905692598437) (lf 107214866939962) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 8412724190796216795166) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 8117414146134136815628) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12147957893) (lf 3506547) (lf 12147957893) (lf 12147957893)) (node (lf 33538393350157) (lf 83572548370456) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 8855446067257749012544) (lf 1646665) (lf 1646665)) (node (lf 1648379043114500142) (lf 8191093047033168429088) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 33537319477275) (lf 139647641436171) (lf 33537319477275) (lf 33537319477275)) (node (lf 132504104607917) (lf 8264843990133075312664) (lf 132504104607917) (lf 132504104607917)) (node (lf 8265082710607389065360) (lf 12013797408) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980599019))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 53330676293657) (lf 878300894926897196) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845856923) (lf 837755300651417628) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441811996) (lf 90169080578056) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 113810124972175) (lf 3391829) (lf 113810124972175) (lf 113810124972175)) (node (lf 11745435815) (lf 963880284506996808) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 9297969753449839362088) (lf 17114325179) (lf 17114325179)) (node (lf 6778806309) (lf 8117288046444081840142) (lf 6778806309) (lf 6778806309))) (node (node (lf 14429659287) (lf 3506557) (lf 14429659287) (lf 14429659287)) (node (lf 103915460010125) (lf 810734804009386014) (lf 103915460010125) (lf 103915460010125)) (node (lf 647179) (lf 16577003528) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 8191345248612301635616) (lf 2023669) (lf 2023669))) (node (node (lf 14832345243) (lf 963877532842246168) (lf 14832345243) (lf 14832345243)) (node (lf 1482931) (lf 8855211858086892765208) (lf 1482931) (lf 1482931)) (node (lf 186924762103893) (lf 11812134960) (lf 186924762103893) (lf 186924762103893)) (lf 16980549853))) (node (node (node (lf 13355901063) (lf 3244337) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893777) (lf 878300895061114926) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311917) (lf 8486511165991677591580) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 8191246156226359771144) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 114910844559503) (lf 3318163) (lf 114910844559503) (lf 114910844559503)) (node (lf 10920724719606218145800) (lf 117660831383638) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691323553) (lf 1134999473396580392) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023721) (lf 8191246159524894654478) (lf 15504023721) (lf 15504023721))) (node (node (lf 10268893321) (lf 138551552344075) (lf 10268893321) (lf 10268893321)) (node (lf 12819226767) (lf 954857688666898476) (lf 12819226767) (lf 12819226767)) (node (lf 120960239378572) (lf 12013633548) (lf 120960239378572) (lf 120960239378572)) (node (lf 8121131093) (lf 108863462883376) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454295) (lf 878304192388087836) (lf 18144022454295) (lf 18144022454295)) (node (lf 516153) (lf 7084261378811794538524) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 16577511494) (lf 122609976631495) (lf 122609976631495)) (lf 17114734785)))) (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 1035935127282958366) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515577) (lf 9371702679952213475356) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 990906279244038224) (lf 6241869907) (lf 6241869907))) (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528088969251) (lf 1080971125033140276) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472885) (lf 7895981169550786134046) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 90169349013516) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1237139) (lf 3309933) (lf 1237139) (lf 1237139)) (node (lf 15772115117) (lf 1144040762276560998) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 200119438671972) (lf 120956614574106) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 85232590957989897410068490) (lf 117660831580246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751783085) (lf 1008922874427998292) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 990890333842407438) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023655) (lf 122060555403356) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843072142) (lf 1008898681950724136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 5903651732698609958920) (lf 1810525) (lf 1810525))) (node (node (lf 774704907479523460) (lf 3162443) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229436549) (lf 954870336271843392) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 1134993975838441502) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 122055186694156) (lf 15101304993) (lf 15101304993))) (node (node (lf 954848893111255172) (lf 3408249) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4094009381) (lf 783712106733486108) (lf 4094009381) (lf 4094009381)) (node (lf 180325276262408) (lf 9298185957018279116896) (lf 180325276262408) (lf 180325276262408)) (node (lf 925745) (lf 103364830920736) (lf 925745) (lf 925745))) (node (node (lf 51131384569883) (lf 878288798956634136) (lf 51131384569883) (lf 51131384569883)) (node (lf 132504104607889) (lf 6641539518842936737816) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609772716176) (lf 936836691409895456) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16846119099))) (node (node (node (lf 1543626759) (lf 3326241) (lf 1543626759) (lf 1543626759)) (node (lf 10625756967207516209176) (lf 954870334929666092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026797) (lf 8855301932278463594524) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 96766150443016) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 927837190414786694) (lf 3424599) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15503515811) (lf 1080973874818842696) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 837761897721184296) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8191093037137563779086) (lf 16443547813) (lf 16443547813))) (node (node (lf 14429708439) (lf 3408255) (lf 14429708439) (lf 14429708439)) (node (lf 3288719399) (lf 1080950781652107294) (lf 3288719399) (lf 3288719399)) (node (lf 1794253) (lf 990890333439754248) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 8117360116132747804708) (lf 2007219) (lf 2007219))) (node (node (lf 10805813389) (lf 1080947480969371672) (lf 10805813389) (lf 10805813389)) (node (lf 1482805) (lf 783709906099617816) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 1112510066051481648) (lf 16443482325) (lf 16443482325)) (lf 1139548161054572732))) (node (node (node (lf 40134925950983) (lf 3391797) (lf 40134925950983) (lf 40134925950983)) (node (lf 123708011454617) (lf 954870335063883822) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570745373) (lf 9371954881531346681884) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 78074720927756) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 97317584773261) (lf 3490145) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879653543) (lf 1035951072684589152) (lf 11879653543) (lf 11879653543)) (node (lf 12953559225) (lf 7084333445201925619756) (lf 12953559225) (lf 12953559225)) (node (lf 16175112393) (lf 87971265249306) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268893321) (lf 107212853870620) (lf 10268893321) (lf 10268893321)) (node (lf 35737416622125) (lf 1080958478233501740) (lf 35737416622125) (lf 35737416622125)) (node (lf 663631) (lf 936847138179645452) (lf 663631) (lf 663631)) (node (lf 8389566517) (lf 7674737344151785357360) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 1008892084880957468) (lf 18144022421519) (lf 18144022421519)) (node (lf 93696104730989123072213014) (lf 8412426952121298173980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 16577593424) (lf 14430150857) (lf 14430150857)) (lf 16980385985)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 122608365609119) (lf 1135014319085289502) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639541) (lf 7822194192156302082076) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 1112511168515915868) (lf 6376087579) (lf 6376087579))) (node (node (lf 7379454317793767399556) (lf 3506497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528088969221) (lf 878307492936286266) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971885) (lf 8264952079822667284510) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 8191093036038052151308) (lf 15101321437) (lf 15101321437))) (node (node (lf 14161240211) (lf 3260783) (lf 14161240211) (lf 14161240211)) (node (lf 128654538801314) (lf 1144046259834699888) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217785703672605851654) (lf 8264952088618760306734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600794668) (lf 8191246166121964421146) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 120409073901723) (lf 125357412974692) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030849705) (lf 123154966970464) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271053890756686) (lf 846775146571595802) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 206716307161144) (lf 8191345275000580702288) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749213) (lf 1080956277062393896) (lf 35736342749213) (lf 35736342749213)) (node (lf 94905178124558541550665754) (lf 783712105122873372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 8191047997842755108872) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412526037914533249156) (lf 1035935129564659776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 7084324435803647606824) (lf 8523341871) (lf 8523341871)) (node (lf 15101206689) (lf 8117504218126684389388) (lf 15101206689) (lf 15101206689))) (node (node (lf 954862087519273092) (lf 3506553) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12685025453) (lf 1008892088102420508) (lf 12685025453) (lf 12685025453)) (node (lf 1646791) (lf 806229004821676040) (lf 1646791) (lf 1646791)) (node (lf 1974449) (lf 114359947362336) (lf 1974449) (lf 1974449))) (node (node (lf 51131384569869) (lf 878297595049787416) (lf 51131384569869) (lf 51131384569869)) (node (lf 8855301943827497320592) (lf 8855148807692109463576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586579) (lf 11006271524) (lf 6107586579) (lf 6107586579)) (lf 8389615677))) (node (node (node (lf 4765048839) (lf 3326245) (lf 4765048839) (lf 4765048839)) (node (lf 88521357598865) (lf 1026927928967725100) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504349) (lf 8855392004271011168284) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 7305757404690416893960) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 88520417992845) (lf 3195229) (lf 88520417992845) (lf 88520417992845)) (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35737953509409) (lf 864783495485456424) (lf 35737953509409) (lf 35737953509409)) (node (lf 6912794663) (lf 8117360104038119899150) (lf 6912794663) (lf 6912794663))) (node (node (lf 18143619768329) (lf 107213926793227) (lf 18143619768329) (lf 18143619768329)) (node (lf 3154436111) (lf 810740301567524904) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 1112467182681440268) (lf 1925327) (lf 1925327)) (node (lf 2056403) (lf 120957285662756) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 1144021517937393688) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916265447589) (lf 864774699392434200) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 12617441340) (lf 52232641470535) (lf 52232641470535)) (lf 17114816735))) (node (node (node (lf 9740205152082650513412) (lf 3359031) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8265006124671624773784) (lf 1035935128356700206) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714816837451367415836) (lf 9298185919634883772444) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862815) (lf 5903651734897633214476) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 114909770817673) (lf 3391845) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879653541) (lf 123153356161035) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 6862999537914772619308) (lf 106115288670369) (lf 106115288670369)) (node (lf 131956832239816) (lf 7674584209669826576410) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 12416393353) (lf 94567664214060) (lf 12416393353) (lf 12416393353)) (node (lf 62126769446959) (lf 810743600102408238) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 1112511163147206668) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 108864268189756) (lf 16980549861) (lf 16980549861))) (node (node (lf 52231030448159) (lf 1080949679992627228) (lf 52231030448159) (lf 52231030448159)) (node (lf 1515671) (lf 9371657643955939688476) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 16577691740) (lf 14430052505) (lf 14430052505)) (lf 139654889996480)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 122606218076303) (lf 878300894658461736) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825541145) (lf 8855211860285916020764) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 7305541231908302716936) (lf 14832853203) (lf 14832853203))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 99517145063587) (lf 1026927929907249210) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 8265006123018195828766) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 8117360102938608271372) (lf 15101321425) (lf 15101321425))) (node (node (lf 14295670931) (lf 3482023) (lf 14295670931) (lf 14295670931)) (node (lf 1417261) (lf 774702708455473176) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 1080959576134516782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523669583) (lf 6493992592248802672672) (lf 8523669583) (lf 8523669583))) (node (node (lf 981886983818403986) (lf 131954482741360) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106114751766697) (lf 5829873772398985314328) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178579089) (lf 990890334647713818) (lf 132505178579089) (lf 132505178579089)) (lf 8389615675))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293663) (lf 107213658980392) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107355) (lf 7822257242551085383708) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861204) (lf 8117288043145546956808) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 9961593105864873598986) (lf 3260753) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 6862999535715749363752) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 84671925010446) (lf 6778806307) (lf 6778806307))) (node (node (lf 5838725143) (lf 3375485) (lf 5838725143) (lf 5838725143)) (node (lf 12684992653) (lf 1134992877669023772) (lf 12684992653) (lf 12684992653)) (node (lf 14027399305) (lf 846775145363636232) (lf 14027399305) (lf 14027399305)) (node (lf 958547) (lf 8117459193125526880288) (lf 958547) (lf 958547))) (node (node (lf 103914654638235) (lf 864774695835664408) (lf 103914654638235) (lf 103914654638235)) (node (lf 434227) (lf 8264898033328603856920) (lf 434227) (lf 434227)) (node (lf 1531287651155091538) (lf 990890335318802468) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 14020088513050675216444))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954577) (lf 1080971124496269356) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221977645) (lf 8265105201110486532124) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 120955406614536) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 97316511015049) (lf 3162463) (lf 97316511015049) (lf 97316511015049)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238511067168) (lf 9298113868637915480104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503777959) (lf 114358739402766) (lf 15503777959) (lf 15503777959))) (node (node (lf 1261038683667218440) (lf 109964249595915) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11879702671) (lf 1080956279210246184) (lf 11879702671) (lf 11879702671)) (node (lf 1053962173398220994) (lf 806241099718197260) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9224480056518695862450) (lf 8117504231320823922724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 774704902311346204) (lf 14832607389) (lf 14832607389)) (node (lf 12685058213) (lf 6198817663272125448220) (lf 12685058213) (lf 12685058213)) (node (lf 14430134471) (lf 1112510066856788028) (lf 14430134471) (lf 14430134471)) (lf 17114833137))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 92918464454791) (lf 92918464454791)) (node (lf 1335331) (lf 1144021519413788718) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 9298239962830412316700) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 7674539165976971395084) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7674566190327676371080) (lf 3359079) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416589993) (lf 1035953271707844708) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 7084387488397454164012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131956832010408) (lf 7674638252865355120666) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10805780617) (lf 107214464483380) (lf 10805780617) (lf 10805780617)) (node (lf 62126769446953) (lf 95667176276014) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 806241099852414990) (lf 14027448519) (lf 14027448519)) (node (lf 16443547829) (lf 7674737350748855124028) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882882575) (lf 1144021518205829148) (lf 52228882882575) (lf 52228882882575)) (node (lf 1466519) (lf 6862945485923151052828) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 16577708126) (lf 15101141145) (lf 15101141145)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 963877533244899358) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023591) (lf 8855193845887406506012) (lf 2023591) (lf 2023591)) (node (lf 123159531028632) (lf 990900777659367494) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 15235080355) (lf 1008913530995081268) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021021) (lf 8264898036627138740254) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 7305631306099873546252) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 15772016813) (lf 1080990367493259366) (lf 15772016813) (lf 15772016813)) (node (lf 1630403) (lf 9298113870836938735660) (lf 1630403) (lf 1630403)) (node (lf 7584129069) (lf 8117414153830718210074) (lf 7584129069) (lf 7584129069))) (node (node (lf 85232590831888008332066826) (lf 116557896908811) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11216124835161333678120) (lf 102264246042682) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14966972559) (lf 12013649934) (lf 14966972559) (lf 14966972559)) (node (lf 974951) (lf 122059079008326) (lf 974951) (lf 974951)))) (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 8191075032088930599054) (lf 900827139132686376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 78074452492296) (lf 14967070875) (lf 14967070875))) (node (node (lf 95117487743109) (lf 3424585) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229469349) (lf 1135014320964337722) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 8855446048566051340318) (lf 4362592315) (lf 4362592315)) (node (lf 15101321377) (lf 108861046964236) (lf 15101321377) (lf 15101321377))) (node (node (lf 14295670937) (lf 3539315) (lf 14295670937) (lf 14295670937)) (node (lf 4094042157) (lf 711654512695427100) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453641) (lf 1008911877701107776) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648386740366983214) (lf 6936768493214165762080) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 51129505521691) (lf 139647641436227) (lf 51129505521691) (lf 51129505521691)) (node (lf 132503030833297) (lf 8855139800492854706200) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 10738393120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980599003))) (node (node (node (lf 1006706695) (lf 3211553) (lf 1006706695) (lf 1006706695)) (node (lf 10625612834976808796184) (lf 878304193461829676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 7674584199774221926408) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 96217938911367) (lf 3490133) (lf 96217938911367) (lf 96217938911367)) (node (lf 11342766215) (lf 1008916280780783688) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 9371756729744811786280) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 6493992582353198022670) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 846773498580074636) (lf 837756401773658142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290545674) (lf 891811141637423112) (lf 1486237360290545674) (lf 1486237360290545674)) (node (lf 2056437) (lf 6936768495413189017636) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186381) (lf 1008913529116033048) (lf 103914386186381) (lf 103914386186381)) (node (lf 1532083) (lf 774702706844860440) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 16577331248) (lf 14832804051) (lf 14832804051)) (lf 16980549821))) (node (node (node (lf 13356032135) (lf 3260721) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 878304193596047406) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311901) (lf 8855446047466539712540) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451415) (lf 8117504215927661133832) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 88520417976457) (lf 3342687) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318121824421) (lf 1135024766928781398) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575601) (lf 1144006672785539112) (lf 12953575601) (lf 12953575601)) (node (lf 16175128777) (lf 8117504219226196017166) (lf 16175128777) (lf 16175128777))) (node (node (lf 1253527) (lf 139651063988235) (lf 1253527) (lf 1253527)) (node (lf 855780697969049742) (lf 963864887921655852) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 9396215820) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 114361021104176) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 878307490923020316) (lf 18144022454287) (lf 18144022454287)) (node (lf 466967) (lf 7822131141761518780444) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 13959299123) (lf 122609976533143) (lf 122609976533143)) (lf 17114603713)))) (node (node (node (node (lf 286727) (lf 3227913) (lf 286727) (lf 286727)) (node (lf 122606352326807) (lf 1080950779504255006) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 999913478498795600) (lf 6241869851) (lf 6241869851))) (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078370853) (lf 107214464286772) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 8264916051025648255006) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585320401457348688) (lf 7305649320498383061004) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1269907) (lf 3342701) (lf 1269907) (lf 1269907)) (node (lf 12550791331) (lf 131949449314371) (lf 12550791331) (lf 12550791331)) (node (lf 56630687899719) (lf 9298167914032467279916) (lf 56630687899719) (lf 56630687899719)) (node (lf 200118633267244) (lf 122056126218266) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 102815008792731) (lf 123154966773771) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318524526737) (lf 1026937272937513044) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716473473078771784) (lf 1112510063769780238) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023639) (lf 8117504250012521594950) (lf 2023639) (lf 2023639)))) (node (node (node (lf 873787397950718084) (lf 3424537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140077751713934) (lf 1008913530189774888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845361676440) (lf 8264925057125391384604) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555817045) (lf 84671522357256) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 918820095555379332) (lf 3195211) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 6420241649148895789096) (lf 4228341791) (lf 4228341791)) (node (lf 15101305041) (lf 7674737324360576057356) (lf 15101305041) (lf 15101305041))) (node (node (lf 954862087519273106) (lf 3424633) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3020201997) (lf 837755302262030364) (lf 3020201997) (lf 3020201997)) (node (lf 14027399367) (lf 1080987063925211232) (lf 14027399367) (lf 14027399367)) (node (lf 7583965233) (lf 7305757417884556427296) (lf 7583965233) (lf 7583965233))) (node (node (lf 33537319477261) (lf 878294296514854936) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084346957107568115856) (lf 7084261376612771282968) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 1112510064977739808) (lf 5839167571) (lf 5839167571)) (lf 9372081034554964132026))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 88521357631633) (lf 963877534184423468) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 7674638242969750470664) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 927837191354318991) (lf 3490135) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11745419399) (lf 109964249989192) (lf 11745419399) (lf 11745419399)) (node (lf 35738356162593) (lf 9297996775047603634216) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370084) (lf 96766553096206) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14429642887) (lf 3441023) (lf 14429642887) (lf 14429642887)) (node (lf 34637904994319) (lf 1134993977180651550) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925325) (lf 1112510063367127048) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 103365099356196) (lf 2056439) (lf 2056439))) (node (node (lf 12684894365) (lf 1080971123154092056) (lf 12684894365) (lf 12684894365)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810645) (lf 999897535378866224) (lf 1810645) (lf 1810645)) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454609) (lf 963877534318641198) (lf 123708011454609) (lf 123708011454609)) (node (lf 95507501207548606221221916) (lf 8486529180390187106332) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664186958) (lf 7674485122781442850828) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 114909770817677) (lf 3514795) (lf 114909770817677) (lf 114909770817677)) (node (lf 11342766217) (lf 1080987063388209163) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 8264925065921484406828) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175112361) (lf 7305631313796454940698) (lf 16175112361) (lf 16175112361))) (node (node (lf 10805780617) (lf 86871082819614) (lf 10805780617) (lf 10805780617)) (node (lf 62125695688749) (lf 94567664648236) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465167) (lf 990890333708189708) (lf 5436465167) (lf 5436465167)) (node (lf 7852564565) (lf 8191246178216592326704) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165847) (lf 1008913529384468508) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515699) (lf 8855148809891132719132) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 14764703795) (lf 14430150809) (lf 14430150809)) (lf 16175079617)))) (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 87421577519247) (lf 1144021518340046878) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543145) (lf 8264916049926136627228) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 5239505895649074839560) (lf 6107586587) (lf 6107586587))) (node (node (lf 106507) (lf 3522881) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 900827140340645946) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 810734802398773278) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 6936768482219049484300) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10537345171) (lf 3285391) (lf 10537345171) (lf 10537345171)) (node (lf 128655344124076) (lf 138551552344184) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821735768159698950) (lf 8855247898978539700270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523751527) (lf 8117504225823265783834) (lf 8523751527) (lf 8523751527))) (node (node (lf 837756402579759250) (lf 126456924602470) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751783057) (lf 1135030261064368224) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756680) (lf 12013748250) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2056315))) (node (node (node (lf 2483134469) (lf 3195163) (lf 2483134469) (lf 2483134469)) (node (lf 53328528793629) (lf 1080971124227833896) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751532957909018) (lf 9297942725255005323292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555767837) (lf 6936696422425988169736) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 8412526040113556504708) (lf 1080969471201927232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 8855211866882985787432) (lf 8523341855) (lf 8523341855)) (node (lf 1843361) (lf 8191345237617185357836) (lf 1843361) (lf 1843361))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 11879686285) (lf 1026906486611935260) (lf 11879686285) (lf 11879686285)) (node (lf 13490512009) (lf 806232303356608520) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 120957017227296) (lf 16174948529) (lf 16174948529))) (node (node (lf 10478164998020239958042) (lf 878300893584719896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8855301943827497287824) (lf 711652312061558808) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150867) (lf 12013830180) (lf 14430150867) (lf 14430150867)) (lf 8389566557))) (node (node (node (lf 9597689991) (lf 3375401) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910169) (lf 1035935128222482476) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 954848890963263516) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 8117414143935113560072) (lf 1826911) (lf 1826911))) (node (node (lf 97316511015053) (lf 3277149) (lf 97316511015053) (lf 97316511015053)) (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 9298023796645367906344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13208400238163494748198) (lf 103363622961166) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 31338296188937) (lf 107214463729675) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228243471) (lf 837761899331797032) (lf 4228243471) (lf 4228243471)) (node (lf 1794243) (lf 806229005090111500) (lf 1794243) (lf 1794243)) (node (lf 2056371) (lf 122056797306916) (lf 2056371) (lf 2056371))) (node (node (lf 121508719763613) (lf 878288799225069596) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685090997) (lf 8855446045267516456984) (lf 12685090997) (lf 12685090997)) (node (lf 52232641372183) (lf 16577429564) (lf 52232641372183) (lf 52232641372183)) (lf 17114816703))) (node (node (node (lf 9740205152083657170950) (lf 3408183) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8265006124671624773776) (lf 1080971124630487086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899516968988) (lf 9371972895929856196636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 6936669403027247153164) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 114910844559497) (lf 3457381) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716168319113) (lf 123158389522528) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526449) (lf 7084360466799689891884) (lf 12953526449) (lf 12953526449)) (node (lf 131956832239784) (lf 8117306067439661121562) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1253513) (lf 107213927612460) (lf 1253513) (lf 1253513)) (node (lf 35737416605737) (lf 837765197866680366) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 1112473779885522958) (lf 778319) (lf 778319)) (node (lf 16980549845) (lf 114361826410556) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 1080971123422527516) (lf 52228882915351) (lf 52228882915351)) (node (lf 2023609) (lf 6346436651858344083484) (lf 2023609) (lf 2023609)) (node (lf 15101239497) (lf 14898937907) (lf 15101239497) (lf 15101239497)) (lf 1144052859925168320)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 122608365592731) (lf 878304193193394216) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639529) (lf 774704905868115996) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 7674476113383164837896) (lf 16846135515) (lf 16846135515))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 99517413499043) (lf 1035935129162006586) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 864777997927317534) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843423) (lf 8191147079233580695564) (lf 1843423) (lf 1843423))) (node (node (lf 10537345157) (lf 3359091) (lf 10537345157) (lf 10537345157)) (node (lf 33538393350181) (lf 810731505474502680) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 8855446060660679245876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523669551) (lf 90170691190816) (lf 8523669551) (lf 8523669551))) (node (node (lf 981886983952621714) (lf 9664659523) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318390276241) (lf 6198808653873847435288) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085524113) (lf 1112485875721568288) (lf 123709085524113) (lf 123709085524113)) (lf 8523833435))) (node (node (node (lf 1155205) (lf 3359007) (lf 1155205) (lf 1155205)) (node (lf 35736342732825) (lf 1135014319756378152) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845873339) (lf 8264979100320919928860) (lf 16845873339) (lf 16845873339)) (node (lf 12839366271999406669852) (lf 8191075019440519381000) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 87420906365063) (lf 3293521) (lf 87420906365063) (lf 87420906365063)) (node (lf 6912548903) (lf 1144019866924638272) (lf 6912548903) (lf 6912548903)) (node (lf 17114341567) (lf 7084360464600666636328) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 7674539167076483022862) (lf 15504023779) (lf 15504023779))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 103915728511141) (lf 1144000076923781148) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 9127223304) (lf 14027399305) (lf 14027399305)) (node (lf 1007699) (lf 8191246169420499304480) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682651) (lf 878307490654584856) (lf 121506840682651) (lf 121506840682651)) (node (lf 483379) (lf 6420241640352802766872) (lf 483379) (lf 483379)) (node (lf 186923151433810) (lf 1112510065246175268) (lf 186923151433810) (lf 186923151433810)) (lf 16980599005))) (node (node (node (lf 10134610055) (lf 3522857) (lf 10134610055) (lf 10134610055)) (node (lf 88521223381137) (lf 107213927415852) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977629) (lf 963856090218020892) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 122054918258696) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 114908697059465) (lf 3211615) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208974138999439392) (lf 8855446054063609479208) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1108012517094375590) (lf 120955809267726) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10330428900450345598984) (lf 123158389325835) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524477583) (lf 810742500590780460) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 846775145632071692) (lf 14832771277) (lf 14832771277)) (node (lf 2007157) (lf 8191291207615796346916) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730829) (lf 878296495806578716) (lf 121508719730829) (lf 121508719730829)) (node (lf 16443220149) (lf 6346391615862070296604) (lf 16443220149) (lf 16443220149)) (node (lf 14967038151) (lf 13288128563) (lf 14967038151) (lf 14967038151)) (lf 17114833121))) (node (node (node (lf 110511187370119) (lf 3522871) (lf 110511187370119) (lf 110511187370119)) (node (lf 11208532131) (lf 878304193998700596) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 9372026939125384740892) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161129118) (lf 8117261023746805940236) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7674638247921714299016) (lf 3408231) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879653513) (lf 1080989267981631588) (lf 11879653513) (lf 11879653513)) (node (lf 1597507) (lf 9297996777246626889772) (lf 1597507) (lf 1597507)) (node (lf 131956697792680) (lf 8117360110635189665818) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 12416458905) (lf 107214867136570) (lf 12416458905) (lf 12416458905)) (node (lf 11215908654132681343016) (lf 864790094165835828) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966989007) (lf 1112485874513608718) (lf 14966989007) (lf 14966989007)) (node (lf 16443416757) (lf 8117459208518689669180) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030431759) (lf 878296495940796446) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564839) (lf 7084306414808068325404) (lf 1564839) (lf 1564839)) (node (lf 123159665344712) (lf 936857579513495603) (lf 123159665344712) (lf 123159665344712)) (lf 3195139))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 105014166282395) (lf 1008893184392585246) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023575) (lf 756690507358601244) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 999907980940656710) (lf 1794139) (lf 1794139))) (node (node (lf 110512261243017) (lf 3277117) (lf 110512261243017) (lf 110512261243017)) (node (lf 1859747) (lf 1026927929504596020) (lf 1859747) (lf 1859747)) (node (lf 106115557138605) (lf 756691606870229022) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 8117288045344570212364) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (node (lf 12550774947) (lf 126456924405862) (lf 12550774947) (lf 12550774947)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 8389533741) (lf 108861986488346) (lf 8389533741) (lf 8389533741))) (node (node (lf 85232590957989897477251082) (lf 116561319952468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11216124835161333661736) (lf 1026926277821235264) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 9530433550) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 120960238452816) (lf 974935) (lf 974935)))) (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 954870334661230632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 8117206978352254140424) (lf 14698569883) (lf 14698569883))) (node (node (lf 95118293082253) (lf 3457353) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 1008893186003435550) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 114358605185036) (lf 15101305041) (lf 15101305041))) (node (node (lf 14295670941) (lf 3252619) (lf 14295670941) (lf 14295670941)) (node (lf 3288702989) (lf 756690508969213980) (lf 3288702989) (lf 3288702989)) (node (lf 180325276262470) (lf 8412724220483030745172) (lf 180325276262470) (lf 180325276262470)) (node (lf 1974385) (lf 96767761055776) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 139651064135806) (lf 33537051025421) (lf 33537051025421)) (node (lf 106114751733905) (lf 9297861658262689251352) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906966672) (lf 16577200160) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980598971))) (node (node (node (lf 1543577607) (lf 3277089) (lf 1543577607) (lf 1543577607)) (node (lf 10625756950164884652056) (lf 878307491996762156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1548349) (lf 9371783744745506291740) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 8117306057544056471560) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 783713206245908614) (lf 3359063) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15503532199) (lf 1026930679290298440) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 7084387486198430908456) (lf 17114325167) (lf 17114325167)) (node (lf 1603345245797105700) (lf 6936714440123032567822) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (node (lf 1433647) (lf 864777999537930270) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 936823494652878856) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 96768029491236) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230797) (lf 1026927927625547800) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466531) (lf 6641611576436974796824) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 936847140595564592) (lf 1745107) (lf 1745107)) (lf 16980353213))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454621) (lf 878307492130979886) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 1008892086491807772) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938719) (lf 8191291192222633558024) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 97316510998665) (lf 3375457) (lf 97316510998665) (lf 97316510998665)) (node (lf 92919941079177) (lf 1144031966183538774) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575585) (lf 9372080988917983051816) (lf 12953575585) (lf 12953575585)) (node (lf 16175128745) (lf 8191345238716696985614) (lf 16175128745) (lf 16175128745))) (node (node (lf 88520954929289) (lf 107212585435160) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 1008900884195442732) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 16577036300) (lf 5436465223) (lf 5436465223)) (node (lf 8389566565) (lf 120958090969136) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 900827138327379996) (lf 34636831121435) (lf 34636831121435)) (node (lf 516135) (lf 7895918118056491204636) (lf 516135) (lf 516135)) (node (lf 9076798001593970114710) (lf 13960110160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980517089)))) (node (node (node (node (lf 548871) (lf 3293449) (lf 548871) (lf 548871)) (node (lf 105014166282383) (lf 1080971123556745246) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 1112511167710609488) (lf 6376087635) (lf 6376087635))) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528357437477) (lf 1135014320561684532) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 774706005379743774) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348640) (lf 7674584201973245181964) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1728659) (lf 3162479) (lf 1728659) (lf 1728659)) (node (lf 15772115119) (lf 131954482544752) (lf 15772115119) (lf 15772115119)) (node (lf 98531217821735768226848834) (lf 9371954890327439704108) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 200119438671916) (lf 7674737332057157451802) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 102814874558611) (lf 123154966773827) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783081) (lf 1135023663994601556) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 806234503587856410) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 206716307161204) (lf 8191291226307494019142) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 1026927928699289640) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 8412499009715336232988) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 7674539163777948139528) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 918828891648401540) (lf 3260747) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412526040113757855906) (lf 1008913531800387648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341883) (lf 6641602578033813061672) (lf 8523341883) (lf 8523341883)) (node (lf 15101304993) (lf 8117459182130410602508) (lf 15101304993) (lf 15101304993))) (node (node (lf 954862087250788484) (lf 3449251) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4094009357) (lf 864776900026302492) (lf 4094009357) (lf 4094009357)) (node (lf 14027399367) (lf 806221308240166920) (lf 14027399367) (lf 14027399367)) (node (lf 7583965233) (lf 8117414157129253093408) (lf 7583965233) (lf 7583965233))) (node (node (lf 51129505521677) (lf 774702703288090648) (lf 51129505521677) (lf 51129505521677)) (node (lf 8855301943827497320616) (lf 8264852997332330070040) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107603027) (lf 1112511164489383968) (lf 6107603027) (lf 6107603027)) (lf 2072701))) (node (node (node (lf 4764852231) (lf 3227941) (lf 4764852231) (lf 4764852231)) (node (lf 106113677910173) (lf 1008900880973979692) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311931) (lf 8265096193911231774748) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 8117360100739585015816) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 927837191354310790) (lf 3539287) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010401) (lf 9371783751342576058408) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 7305703364793423233038) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3506559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228259887) (lf 774711504548495400) (lf 4228259887) (lf 4228259887)) (node (lf 1695939) (lf 999897532694511624) (lf 1695939) (lf 1695939)) (node (lf 2023651) (lf 108862657576996) (lf 2023651) (lf 2023651))) (node (node (lf 14832378013) (lf 107212585238552) (lf 14832378013) (lf 14832378013)) (node (lf 11363716799950966136882) (lf 8855247886883911794712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2007253) (lf 12616958003) (lf 2007253) (lf 2007253)) (lf 8523833439))) (node (node (node (lf 9740061028098481635332) (lf 3506485) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7084274890716363292816) (lf 1008901980485607470) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95509714830349899919687724) (lf 8855464061865049227292) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 105784551419033653416149022) (lf 8117206980551277395980) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 114910844559501) (lf 3539297) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716705222821) (lf 1080987063388209219) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559217) (lf 8855220876281263800364) (lf 12953559217) (lf 12953559217)) (node (lf 15369576617) (lf 8117288053041151606810) (lf 15369576617) (lf 15369576617))) (node (node (lf 12416458905) (lf 107212988088350) (lf 12416458905) (lf 12416458905)) (node (lf 35737416622121) (lf 1135001673762045996) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 1112510063635562508) (lf 6375989319) (lf 6375989319)) (node (lf 7852564533) (lf 8117504237917893689392) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121423) (lf 1026927927893983260) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564857) (lf 711654511084814364) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 14765416540) (lf 15101255881) (lf 15101255881)) (lf 139654890127584)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218076311) (lf 774711499381112872) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543129) (lf 8412490002516081475612) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 6493884492663606050824) (lf 8255135771) (lf 8255135771))) (node (node (lf 122891) (lf 3547567) (lf 122891) (lf 122891)) (node (lf 88253503491431971867082756) (lf 963877535123947578) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 8264979101420431556638) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 96766418878476) (lf 15101321437) (lf 15101321437))) (node (node (lf 12147957907) (lf 3309935) (lf 12147957907) (lf 12147957907)) (node (lf 128655344107682) (lf 139651063988344) (lf 128655344107682) (lf 128655344107682)) (node (lf 127008023044231) (lf 8855446057362144362542) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584145455) (lf 8191291202118238208026) (lf 7584145455) (lf 7584145455))) (node (node (lf 981871590655615122) (lf 131951059927051) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132504104607919) (lf 1080989264559079524) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724066449) (lf 16577151002) (lf 114912724066449) (lf 114912724066449)) (lf 8523849851))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749209) (lf 92367030124555) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819341499) (lf 9371729701549977747484) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057693) (lf 87970057289736) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 9961593097067773902854) (lf 3211601) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8412526040113757855876) (lf 1080971125838446656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 8264925063722461151272) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 6493947546356924235790) (lf 15101206689) (lf 15101206689))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 12684992677) (lf 1080949682140479516) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 806234502379896840) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 122056528871456) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805813403) (lf 878304192119652376) (lf 10805813403) (lf 10805813403)) (node (lf 8855301943827363070096) (lf 9297870665461944008728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8043744303020015894674) (lf 11006828580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566525))) (node (node (node (lf 10134560903) (lf 3408169) (lf 10134560903) (lf 10134560903)) (node (lf 123705863954585) (lf 1080958476085461003) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 9298113862040845713436) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 108860778528776) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 114908697059469) (lf 3293533) (lf 114908697059469) (lf 114908697059469)) (node (lf 26940786663433) (lf 1035944475614822484) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568160) (lf 9371810772940340330536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504007367) (lf 8117414147233648443406) (lf 15504007367) (lf 15504007367))) (node (node (lf 1261025489527685128) (lf 107214866432011) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11879702695) (lf 864783497096069160) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 806232303625043980) (lf 1925315) (lf 1925315)) (node (lf 1859795) (lf 7674737337554715590692) (lf 1859795) (lf 1859795))) (node (node (lf 12684861581) (lf 756690503801831452) (lf 12684861581) (lf 12684861581)) (node (lf 12416622757) (lf 1008889887468552216) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856248672278) (lf 891816088298897468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114587327))) (node (node (node (lf 9740205152083657170948) (lf 3424567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8265006124671624741008) (lf 107214061633582) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187765) (lf 1035913684256079900) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 84671790792716) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 114910844690577) (lf 3506533) (lf 114910844690577) (lf 114910844690577)) (node (lf 12416524453) (lf 1135030264486920288) (lf 12416524453) (lf 12416524453)) (node (lf 12953526433) (lf 8855247897879028072492) (lf 12953526433) (lf 12953526433)) (node (lf 1080990369708572840) (lf 8191093043734633545754) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1515673) (lf 95667175841838) (lf 1515673) (lf 1515673)) (node (lf 62125695672361) (lf 864786795630952494) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989263) (lf 806232303759261710) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 120958896275516) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 107212853674012) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564851) (lf 6420223628153316507676) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 14899634270) (lf 15101239449) (lf 15101239449)) (lf 139654084690112)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 864783491727163403) (lf 122606218043535) (lf 122606218043535)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 8117197971152999383048) (lf 14832853147) (lf 14832853147))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 125906229436579) (lf 1080971125435793466) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 8265042151815214858270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321377) (lf 103363488743436) (lf 15101321377) (lf 15101321377))) (node (node (lf 12147990681) (lf 3391859) (lf 12147990681) (lf 12147990681)) (node (lf 26941055082509) (lf 864774701003046936) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 8265042170506912530496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1648386740367179854) (lf 7305649331493499338784) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 1286173) (lf 13087408248) (lf 1286173) (lf 1286173)) (node (lf 132503030833321) (lf 6346382606463792283672) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178546321) (lf 1112492472791433248) (lf 132505178546321) (lf 132505178546321)) (lf 8523833403))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 53328528777241) (lf 1144021519011135528) (lf 53328528777241) (lf 53328528777241)) (node (lf 138001394393243) (lf 8412553052910864777244) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 6493992579054663139336) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 96216999387271) (lf 3342673) (lf 96216999387271) (lf 96216999387271)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 8264952085320225423400) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 87970459942926) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 97318390243469) (lf 756691608480841758) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 12013600776) (lf 1646729) (lf 1646729)) (node (lf 811091) (lf 8117504229121800667168) (lf 811091) (lf 811091))) (node (node (lf 10537361549) (lf 900827138058944536) (lf 10537361549) (lf 10537361549)) (node (lf 417827) (lf 7084324427007554584600) (lf 417827) (lf 417827)) (node (lf 1531287651155091538) (lf 11811577904) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980598973))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893785) (lf 1135014320024813612) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 9371909845535072895004) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 7674737322161552801800) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 97317584773263) (lf 3277151) (lf 97317584773263) (lf 97317584773263)) (node (lf 10920724719606218145828) (lf 1008923977362178134) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 1008898683561574440) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128805) (lf 122055320911886) (lf 16175128805) (lf 16175128805))) (node (node (lf 1261038684137005064) (lf 126456924258315) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 105015240155279) (lf 837764098355052588) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 1112492471449255948) (lf 14027432077) (lf 14027432077)) (node (lf 8389599349) (lf 103365904662576) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615939724) (lf 878297595318222876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16443154597) (lf 6420178592157042720796) (lf 16443154597) (lf 16443154597)) (node (lf 14967038103) (lf 13289021510) (lf 14967038103) (lf 14967038103)) (lf 17114833089))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351843) (lf 878307492533633076) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 1134992876326813724) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 6493974566855176880140) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7674638256168252850316) (lf 3457383) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524425) (lf 125357412778084) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 1925347) (lf 8191147086930162090010) (lf 1925347) (lf 1925347))) (node (node (lf 12416393353) (lf 107215269789760) (lf 12416393353) (lf 12416393353)) (node (lf 91882494649641645491191848) (lf 1008905282241953844) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14027448463) (lf 846775145766289422) (lf 14027448463) (lf 14027448463)) (node (lf 1135041811574325428) (lf 8191246184813662093372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 86441664369572614550798358) (lf 878297595452440606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 123159665344664) (lf 936857586157355078) (lf 123159665344664) (lf 123159665344664)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p40475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39862b583250e1e20ce26885650a8615044818905121224dc49c891510662114430888711aa06141228383070e11d40828151068e0b541e58f5705b23d64065801900aa3fa40978e6121bb16e43204f5981a2035c72f4f578aca3d5c06b80cb00323ed42a08fe9025e16e432083391eb13d5e7ab90c5807e09fc86250af8ad639e479dc5650a823ce485780d70abe242448a88d51fd23cec31f90d38d06418a781ce79064a3a842688f029fe3035c7f84f038ad63bb67768f02a10718940ce4f038aca42f472f80d70e1e033486989049ddb15943878905121224e448a8861110e0e0c1c38471068e0b6421780cd019e035c0118f5706720c42750ce790ad6159479c80d70abe3a1639886a10b4d39e673c819f1d0a3cb475081a1035e3c0c7be821b21713a16841821b21a23bb40d38e84a107067c8418e8521664342841c19f035a06cc0d38f3b21723bb273cc5431cf23a8419390849cf315ac2a18541064a420c26890dd03c2086c8728ead1cf21c3c4818905121224dc49c8915106621144308887030a09141c1838708ea04141a383cb21c2438c70d50e182a20b648708e8ca1cb0c942a19084a1c7015406e8fb2a1c30104094812f0b9a077a86ec32521b9437e48a8886a1bb15942a190bf1272218484184d107060d1c067805521ba421470d50dda16a3a92841c543215e420c742481d9116207286dc3cb21b3054409450d78c3215840ec86972199435619c80b2908f245442350d392720d1c4308382a1a306b40d18e78a19f24e446950cd8b9a192a865c1cb04e9432606990b100320322863c9091faa18fa862c3390559430e30c867ca183033c02a8102a17f241438750bd80aa034406450bb836218fa85cc10d1ffd42de02a80d9019142d60189088a16704343128196a15b42b47bf50b18ac2034c0e980aca15f3cb4856c3250e1d42ae018809ea153219c45e50a78a96151c852c78d0f1219da851c54d06c20a0c18950a184fe00b284fc03100e5427621d8198a13713c43f95099825612240974837922a20da84bc5cd03b6193284ac27f0631424e2ee8676a1231efc3e2875aa11f05f4301508d866e422e13f82b0a09f240c485893711c620cc40d904ea11341e404f50878f720cbc0d990858e1e420e7db80a0a1031c3c33f88d6a0ff139c27b8408a0fb152483dc3c9078e00b283ccfb70e1d41de16c8296a0eb05c430250738f5e1c3a838c4f50ff1219e4718866a0df084433c506da0d60bb4204506b85fe05cc04750698416083c20445958d161652833cfb70e1919fe471890a8cf719fc2a8867aa0cb154c2ac8678a0c71cc42d3506182e209e282fc3f307de08b282ec6990c9d22ce4598544a0b7027c2c7903b903a222c45f480d924e20324a3d03b128d416641090579272241282ad01f079d10ce1de8432a0a725244a350518c2607dc0c2504f813a00140c2504d9f76204a825c8db126e22d244ac895112e2512715c175011521b6497886c90ff252443f486b835238aa1f0c773084e0f0c24582a507c12006400886b079d40a681483cea09314e42d0504782f6022a822c5dd0cf1410e0bd8272a08317143ad502b8f02104c815503f82e204a27e1c1250c95231e3c087631f5a1e4481d88c690e30b7c1f58fc310a920164028870879f0eec1e748c3927e230a81ed03302b540ee4a48928a0731074818c7812061216e48d885aa06f2244496c92f125940d60ae9033900624ca818c2e30f2240be42d891b126140b620e878107761d94146902b8f220f34814d01d1255409e2648222845317340984225844a0ffc1145025848e2054811c939108940864028894a0331a9c325491da0320572416c92f105923fe48d88fe905720ac0ac4807900e24743a0501f911e407649f886a90e7201c43983ea90b324bc42c48fb929223ea80dc15907d63f0c4155019905a24bc44850178eaa102280ac7a10eb5404e29f882f82f6023a401c803105d40461e287890f521d6a807c3c307c140360ba808ea0171e6c218c3bd0861402614782dea00f252446350058d5605c40e78278a00709fc189500184fa0b4a7ffc61f032d3ff65fe8cbd08a6331a7fdc419082632f27fcc7750f953fde26d83eb1f8622327fac2091fe704340cb4ff1807e3ed27f7c1cb1fdb00f405644f589ea13942044feb8bba146a7f4c561007a0764056451d8a0a14727f3c33f015d3f962ac86769fc700d418f8fe1813e3f7e1c08fdd902a24e44304fdb8192032c046808b029613147ecc42b1f513f5e40c8fd5922a23527e9c16d025121464718850887310e410381949fa30d4405c4fcf8f721c4204fc095013d3f2e0778fca9f9b012403940b9812e02e27e5c3351f693f261ad80ca9f8f008c00e82fd0119226649b88989f8b1cac3864fc3929221ca7e0c04f01713efe17c808c9f7b204c40fc937103d059e0b384089f7724dc4194fb9906a24e44104fb79216238c40d4fb58abe02ba427c927109d3ece2bf80ca8b5715342a985a28b5316a42a385aa9f630f941f484d69f5f18cc3b487ba91d723b44754fad8b5a175a7d5c115023a00b27d4c78b058e10227d3c4c30f5211127d2c4a90476136a7d1c7891f430b3c36e4f9f8bce050c3024f9d873a3e6e05383449f3310341dd829508b60f327cbc2fb05d610227cac40d0892135268dc37906d6346a3c7c7810f1d) (ReplayFast.packedGroup 6 0x22ac2a243eb90f60faa43bc87907d521d643b83ea8ffb21d41f540178ffa005a3ffc7ff002d1fee3fd80169f8315cc04b8fc09ff710747fd45218a0a148228cc5050a311f663c487d88b6f141c2db4fa18f163e8236ec78b0db93e663b78f988a3f141428f451b8a0a146a35fc5090d7d179e3c685e6a1a715fc869515d81be0d6c10280cd0aa6400a8adc0df122b01842c18fc892271c94338891311bf245446f4307804e0c1c0cd51598662400a8abc40902de0f5c094515586620ac28a9c7330fed454617982b0a233187488c514f83ee184c05b914d904222b649c88ad0a89452e16a91498d820ac2850c03b2141451e2c09044a28b151c2a8864a9fff037c1028fff04ea008408884e309e6031c8a1c35d0811245e4718916a0df1614837514186620d6c13f83112006154c3808445019944fe2c286190d3241ba89ec0f1012714fc049513b80820ac289cc7a7062d44d602b9134a26f03ac2b081d3066a02c2895c095225544c60729130a26b01642044871a13e01c420d8870a2671ebc3608712a26315840e9912f806e02b2895c031225520464458810a25744ac894512d837a3ffa895c8b7102a0272894c5250b21024e0bd82fd0123024400c8092a24f1ee431f51258092427a891c5390c05448626587f6856f0bdc20442af856e0074157511f8ee61f2a88ec4230251446e10a8408a233186c3ad48d58ae2235288bc53f0115445617f840890fb0fac44b887ca22705443024835927220d2888c42709f53cee37f8f3aa207102402f8361019d408e12588d3a046234a7ecc6050dfa3f643794f2f8dfa1bec35e86dc9e0b1cac2374ee98c4a086c8814e759dd23a0473a81a51d453ba677481a1035e3c12774cf2f03523ba2887c80b102b24e440a510d8d5a1682885cdd91bb61022884c69b0b41441e2dc8604a20b0c647d3c3c51f4d440e0cb91018042032287fc205217143f63dc870ea1f71adc7bf50f986c61022743c05500720222222c3c50982111273ec4bb09f60fcc1134e739ce606b40d181b11cf939ce74381b3035639ca743ce87034e3bba863ca19148e0dbc52045418a821ee486350f7878a111287ac4d1070543ce380875a88df15c4237508583964212878c33921df09fc18b4869911621a2876c5b50eb5431e863870e923f247c3a050eb807a06fc0868130a1d31fb460d446f88de3dca859d0cf116d241610d90b280ef241449c88b680eb01dc00080749eff14e42d4446f88de3dfc3dc8f82a1cb0ffc27d4f7f9efe1a9c7bf855d21c9439e217846ca1cb1594824c7312091229649788a4919724bc46550e184fe0aca86ac5090dfe156a868c70121a1434e02a80dd0191434637f875aa19b1cc42d050cb80aa0344065505d8c32417285fc0d11fd142d602a803701a20232425c88b109542be2688248a15b41fc3fc508582e209c2831c42109f5413e2e686489f1f0f5c20448d58ad623527bfc56b1f013dee0ec8eec9eb3157c0768fee9eaf05440954f3d8c4a066279dc28706313c0e3a387510f9511be23785791db127564ea825913c93bb601f90d49d6314243ad4ea1804e04a2746c33920053a1613f83109cf324e485f4e6384fe0ab2443c1b9110e02b2730cccd0892330a485c42909f520ce1eb812e8a8741fc13b446f906611bc2a180d30ad639847bd483388de150c069856b0aca20cc4858e618abe3fba485c0d31216081478781ab1fd23e32485c19f01a643240648f8d004200640d580ad1e1e221e2a58196906711bc2a180d30ad620cc108888711ab15d47c748338ad6150c23780d31066221e2af86b70aca418a419c56521920c9406985411dda3e3438784cb1212245446a863f0d06432a2a1cf7308de15ac2a1819f1066221c10285751d62069c789488788de15ac1928543033e221c419c3250aca084485f90b71272218441980e10d46033413a834709960e0a419cead216a397a2a1c46f1066242c0f082050aea150a485c83308de0c9444345438a8615048568eb1209e3c4a443c565216e15d475890b51cc520ce237856b064a3a14070856504221a8c85f80cd12720d1c4308383099605c413b446f9cc23a344858e610ad60c94419819f1cf2134478181b1033e3a847c6870f007a043430f890903362454217888708de0f2c1144e798aea3cf2419c56b12160c947308f3b09a23d640f08f7f10663d5c73c4fb38036066a73cc55f01ae21841c183471f6600640568575037e3c4a419c90b0ad6398479d8f5903c20c944198e789eff13441928f8f0e1e241441989391e1e211412486830d0e3e342b081c70c3e43327accf3b09a215ac776890a9eaf24e44828e789ddb0c947764f3b8ad63cec485ce6112163a362ba8f7e92170c94485819f1e62134486881ad03623abc387810d0c3e2414484819b127224542178861110e11bc1c383cb045200e40208e1b05b23a32742c543210a3ab2485ce61064a242c73cc5752159242e2a1890b11c6206c05085751d6139862b58e791cc2067c7428f031ef53a16730819f1cf215ac742821b1d423c0e06b855f1fd93a8679c81a31e1d3a16730819f1cf215ac2b28ea1034606c474280d70abe032400c80ac9d0b3c3c85c8f8c9cc3398473c856b1ef6157c06b85651d09398673c856b0aca0c9478181e1043642bc2688e611e1e1c3c06b855f120a24e442290d30491)) (q (ReplayFast.packedGroup 6 0x2ec95ec81f10bd4aee4338386a573207c94c52b78042023a95ac62504554ace07391c0818715440618ff2a5171dec94552b182161022957c17702554ab60068072a22f05d488b52ab8f4e43da954c151025d4a8606a92a0a54f0b541d852a1866a4a82952c69d0bfd4a8e10f80c8a5430d6c05780cb0a9a4a7e0118312a4eb188c93a487b8cfe21ea94ec87d12694a6e13f91fca533013c2b980b6a52f178428d52958af2459a949c52301214a4629f8090a51f1834456528d880608aa945c2a9201d4a2685e84c521954a1e2ab90f0927f14d42c1805b0a3a24fc28d528580b6141429a891ea4d300dc9344fd18af23f42941c4130f214a06030927f8a0a14cc48f4805900a0f3293ec4c1033549ee2c2821b217949e60f88687246549de0bc92291052236293ac7010ab549ce0f080baa4e31c8c937c917104d49b60f29166a4d70cd4059526981ce0cd4057522d87960a5a88ac2ed222905fe0bf922ca4cf14fc02a808b011a05fc0b582ed21f2102410c80c6a4cb3f1c18952638aea21e28a1c0c92286032a930c18d0631497e30c86930c9543e61b090f8a4bb087c1108408a28713148a141798d0e05e292dc1c324b304340cd5257901620548b445e3821e178c2db5255853e00b27abc1051ead41c63549070a4a71f343fb4741910a1d02928c1e9249f184c0c2524d8d521922419c1771065492e36e86f4a493017488dc05f0811231610c911a915f231445752478ae21442464c5ad0bae16fc46188c8a47f022c91f808ea48717742c086252485491643e88cf0bae246c305863ca4871a7433c52418c1a07948d78184a47f0bf407f523d82e644d291dc023056548e60bb8165081148de43e88cea46b078405b5233a452091c4238824a46305d487f500d80724032917c1c321fd48b60b18408a457019420452298aee07c405b5227821a489601c92218b9a4882911c039244305d4095521f8bb216da90ec04f0ae607940d0921b816e3ef404e52198d9e1be28aac27f22a9485e0228070a42b0c4c18b82c3097e0d92909c313003a02ca908c6db0a3d483e18f809ea41b0a1c35f51bf807646fa905c357062548262bb81f70175481e0868129053600b2902c1290efa04aa901c7a7088942de1088585216d48062e6812ca2db05ec8b651ff902a027a8fec129025647ee3be900ea3f322b446e51f78c52110c0cd51f59f2e1bea8f9c6d70de547962bb91e4a3cf043c2db4133863e0b648f39124825b04cc00d812ca3e30c7c16c90ab221e427a8f7c17d04f147b610280cea3d7189c3ad51e9840a46328c4c205231246328f3d10f215547960fb80b6a3c73ef47e051e19042477e40a80a0a3bb1ad43fc51db8ff247663fb91d78f421f6247fc4c30f521f62455c8f5115521de47f8876a3ab0d1c1c051d38192017420451958af246528e8c1050311473e2c2867ca39b18340c441798c1218f20b3c17902cd472e2f2814ea393207404e51c78bc2053a8e2c4bf21ed470e01e8130a38300fc19f80aaa37f0be404451bd85ee10b28ddc17123731ad430251b781a63fa28dac7ab088946ce2048149828a052401651b1903e02da8d7c837104a02da8d6c1710d6a09c28d5c021011546a687b8f3aa34f016c01651a58bba14628d1c547015946860bd8090a33b00fc8ce519fa26a02228cec3390155466e19a80aaa33313e4399833f05e60eda8cbc03d015546560228fd0a32706a405051918d6a180a8c7c5d10bf946360db8ff2a317135c440888ea31315448c3c35b019946162c1806123070d1c067518184fa00b28bfc8370a8945f63068186a2f7007418951798d6a13e40b88272a2ef13e413a51758d9e14528abc04122ad45c67dd860d22e206128b9cfbb0c1a06248b8c01310f145b601d916ca2df1b3c3e6871ea2db0bc4044516b8e8222142185169806202728b3c045016d459619390aaa2c705840b78408a2c3011405c515f8aa60c4a8aec8950f7544ae2c18061019d44a61a880baa1ff043409550a1813e000405c506d85f2023a835c3511f8141460fb89212093002c05b502b86a21c927f5c5330a393f6e2c1806101913eb60228813103e02e27cfc4ff10f13ba62c08ee89f2b016c28290a09dd318648224871806221c24a4c03920d924fe02a8fda927b1e347cf49398ace44aa49bc567225124be3b2902a924f0cc48ae49258d624122491c03920d5248604c9050923f16047f546d58f0a1b5221ac3bd0869175e3c385d692371e1c7d647938f021e4a3c8c7810f211f463c187d08a2b13fc28a418b8132062a0c1c0990305062604c8188830f02640c3450f89fe143a289c4ff0a25061604c81848177025c05d43cd87760f321e8c3bb07a102de04b80b68a2313fc28848ed894a3e5204ec0950139028604a80a0814702540514897836e43fa445c5851dd1221644b888490bb225c42e4841912e2102418c897106121d6497887490a7222c4294839911620e2414c88b1051005e49c8016909b24e442648cd91da2332462c8ed118922a647688a8907723b441d48f5923623d2453c91b114d243e49f891e91e724fc49e48e3927e23ca440c93f110120f64a4883c9113238c44447ff924e1ffa44ec927113921e649b88788ff724dc3fd48db926e243a458c93711b51d064928740915f248c3a048ab92421d022a2c8af0a8921ee458854490f3) (q (ReplayFast.packedGroup 6 0x4b642c6515f866a457a9b6c50526d950de02581eb016d50d60ba8090a5d74bac0385433808a00c42c888b7116a22e440a881f101a45a405b8071033e07840a88272a863209ca17c9170e4950b62b893eca85700ec8aa542980b61472a13c8e5105202da9f7c57b27dd509618880270335508e2b680450b2250869678072a83f149449b92cf22493ed601b8fb4a83b067401383109fbf3f7c050541b839a09e2a0cc1110406065aa0bc33b282b0744055541387b60ab2a08c3372005503e0e0890485cf0b9c13e82aca81b06a40c24fd79fae0282489c0c9019607841a38912a817033c12d80caa8131a14a03c5690b250f4620983d0a80b1ee483c5403857a1b5635c86d4a80307bc8b353ff8ad61ca42c953fd88760c529a9c57326a54a862b58590a2f725343e8515f81aa0d6c8bd80af003200748af80caa2f70d6c2a3854d22f64a82994c4d1070d03be2af80ef1fcd14c629d803701d215ec9948530a7f718340d28184a7f306c43438609224d4fde01b833b1f694fd60d680a2a7e701dc3865289a1964a249ab53539132207c0279353016e17449b7510d8aba44329f8c27f08760c5a9f7c52d0b454fb60248512a7d719e41298602a7d30c9c04f53e78aba24929f2c0c904ee017402f907ea7c71ac42d453e18d621812298c55f0a6203a42d151c98c7e472446c4113822616da9efc0d327bb08447ed53db8a421b9428d5363a09a02722e1d363014116f62e1873b0b79246e09d891a82bf18cc3b485c282af057c1f28156a25f157c89753d380624f4a908c065242148ae031922aa603071c98053d9a0a2204a9ebc6190b0219da9eac1a720a14f4e022856d25df4bbc03853d18a7605d430253cf927a17f29e6c027003a04ba9e5c2df279340bc3c853c784fe0ad29e2d0e106894f0e39a85a0a7831c9c2c9533187a2407499845bf8b5a16fa998c92b26614efe9678074a77b01842c1851aa777238c495523b803248ea9dcc56b0e5a1642966d2cd0b214ede01382b2a76b15b42c753b383ee459a9d8c339015d4ebe2bf80c8a75b15840e980b0a73f076c0964d018ec61e4267ec56103ba02ca67ccb81171211245c1422987860f241144cf3878633cc67e8cf908b2303a67eccf308aa114c60f4cf3878a0f0c67e8cf308d2304267dc3c507864e7a67accf51a0233e42248cfc99eb4eb467d845519e94eb6227845f19e505067b983251ec504f60a0813d00594eae1a28316a75344d401653a78ada02e28e1c3c30792470a9d2c0331b694e8e0ea93a18f8e19329cfc1d509e21f1c24e50519f76207c2bb9050a067205445b859082bb40cc0ae539d8f1a17fa70dc045009e386a0a3c14700594e6e1e3828722314e662e6864c9e8b0cbc1968f44a72f44643e185cb0c994e562e59118a727414c47353918ada02ea9c7cf8903ee3b6a9c6c56d0b213a261938321064a3a22941c76525054e2e43f893aa71314fc30153878ace16429c2c04500e54e0e2ac854b0166007418b5381834e02829bfc04102514b1e1c1846f10ce4b1a9bec6f326f70c04151831692433ee449052b1808204b409583c325614de689a808ea6ef1414942891f00c203e29bac56b10f14dce397859293d727ac43c51b1808a46c44095371864e1cac387536f83c219e29b6c061123d4dae0e684f104e54da68248184a6cf06a43068184a6cb00dc072808aa6c73f5c31e53618c1215a4456535f8ada459a329c04f0a251936326854b0ca54d760d0832701414d6e2af85a4a6b3153418c535781160234161817ea6ab15fc2d15079a0f2028a9a9c04f0a214d4631282090cf14d3e35a84f104f14d3681d8592a69700c40229161016e427c03884b1026e0da415d8870a69305cc9a3c3d502514d1640d8827013e000405b53438a9a152c21d819b004e0c5a9a0c0490a214cfe00c80210c3e071c2ad819b061602ca8d1c0372346432a99ec10d267710ec0cd53398ec21e3a99bc06d207120c641888eea66b00b483d82c908111e963d187a50ab54cce12980c104554cc63b2879088671e7c219532f896e43da996c0610b06032a995c769082e117c1e7532980b6146c2f8808aa64f1d8c0ac9033a0661e42992c4ab09ad4c8e25484d6a5fb1d8c97e4445831a1112990c4a9263f10643c8931da06e135a98dc72f126d4c662b6859125b602e298bc0190a39453e04b914ea62b00d4196809ea1ff05c487f51418d0a1632493c92722814c4e9668936a6230cc413f85590c3e1874801831706b243da987c33f01654b2e0d792cb25a14c3626487d8a617192c32986070f5e4c2643c89030e1d3f9e01f8fe6a4fb49f47f9530781be084413b4fff837a3ffa982c61925914c0e0de93018c3e192a42bc8e310ad4bfe2ac864aa5fb1e4481b84d4a5f700f40ec80b2a5f3189497bc1bf1fe54bd6979903b25a14bce01892f1835e0272977d2cf0b1d4bb630f819aa5d746c440452e98352183431e52e78a8a3f5431d4ff5836e3fd2972c58504220322971c21104e94b861048274a5bf19fc38652dd8d1607942b692d50b1d4b6e41488bea5b321e445a52d781d63fba96ac8b5103e459a969c1e5016d4b46345858e90a7214c48652cf902222fa966c89d11714b2e81d809ca593161433c52c7917a1642962c0310e1a3edc04f52c3a076027a8e7c211239d48de91b85d6a58348143ad52bf8702) (ReplayFast.packedGroup 6 0x662ab3c561038e4e563549394aa770264a9d54bf8c4a52faab2c6a92369558e1eb82acaac31304113419189820644113528980aa034401b9288aabf06fca5b53f3a7e6501aaaec1b10d0e4fe446990aeaab7236c42f555991b6240aaabd3950c961f2488c5555a72a1f0c88c53958c9e4e543265553835a092292dc61f24b5495602a803b20f50aae1559254aaa30bbc1eb82ae9e7f06b40d98f3eaa9f52fc0ef52a380ba4a8a8a1c05f228555363c5878d00c21482aa5c2050331552606f835f041e031a743c16d1d0d551e9618590aa8b017410f85df021605940a755438f161482aa0c1af02f154fe2b89340aa7b15a4a9dc61310f154e630686091e2d54de30981e9030d54d61e483c5033554ce35a8272aa4b1cb4a9255318d621682a97c69b0cf954b630f933caa5704340e0804107b604c2a94c62923d5411e02a80d9208d471618b91c50625549e10d90b8a80f1a24a0355258ad6164aa91c0270329548645b9408a78f01041ed93c6840f081c8c09156aa3f4d3404e551d8b0a0844066551b80be032aa8cc01f00560ab2a8bc585019d54563bd900ea3a741a48e955138f1a052c20455118f161bd2a87c8db1169543681d9442a80b0cbca02514f8aee453a97ec41925f949060d29240a2e702648b95171813245c2850c56d2141247611b891ca09b06a4826533f8ac24cfa993c41f264d4c863af9320a0571cac8155087812a421a83bc03320ed53b619794eca8fb1a94a3e550b8ec21e429fac03127e94e0619793809e8b0c9c7a2534980724d22493c0df124d4cce2629332a397018c8e5492f877624ba1e6c41307990b9e01d82e6910f034c443549b89565252329c5730ca55236257948c87a31d941e853f1866e4fc29fbc0e927ed4e8e35793a2a34703448d14433895e10ca90fc621243d4bee2b092faa8d71584a35520d8916526a7dcc6ff2419062e7dc818aaa130704a5b55078a464ee2a82c53f0df9489e0e19226a9e7016ca7955038c3e06f4327550189720d92a7fc72b0e45481e17c809092931824337451f8e3219c2101c05b0a6a40342828175007204340db9205240e04a4491900f0872147c2f08203029d147e02d892312923ea43c6851ea9fb043421c84ed036e4cf421d83330ab252dc18b8499062a080c011801d07aa4cd2a7dc1a929ed445e01c9116a68f05dc9a354f9836e081ca5b84b704e5247e282891ea46300e491854f787820ef48e654f58d32192aa79c5352019504e0209412a9e3073c32654ef868e400a85cc1c3217141de1df83bb20ed53b61de83bb03661ee423954eb8ace14949f6545d8aba517221cc1bb0871539e10494e6a9d30ccc21b83590621539e31281bb032d411e01c9046a9cb15f488654e38072037402a9116a9c305fc047522182ea4882a6fc32729bb510c81d9476a9b7015406c9046a9b300ac189512f81d244baa6bc1970aa20322a6ac1170059534e2b486850b1d53062b494c09f1f46047c754d1808a48a28a8c04122a1533e304863ea99b183ca65c80712761eea758c5071d6153262b092fb03b200f4086861f21d604ac3288777084a0ce48074905837e2412a63d3f3126d531601982d9284146960068298a2df16042ee91a522de19eaa61c56b0e521642953c347254d4f7627f86090ade21e27fac6251fe94c0606f93dca5ab15b496a92d0a36b15849804193832646d2a60c6890b1d509e0f885770d0e1824a1354bf821a0672a5ec577016d52ee35985a8a4c7182493154b9863e028a919c1f1246552de0868194a30314140329180a96b177c33c4e758f361eea3b7c76f079d39ce7398e74a967197c48d54b18ec252be20e8790a95b107c68054ab883a1e4aa45c4af291552a6354904ea94f052c116491d826e105c48e9322a94b21fc80554a38ebe1e42a50c2bb05bd527e3b583cea93b408426b43cd8eca0f32a4dc42129331ddc8075497827e088aa4ac7970fa1524e2b691b1a36245a2a48c79128631eec479892aa81b15e4a18531f8ebe4c7a826c60d281a4134050548f8f8e193aa46c79f0fa1495e018804524ae01caa45c79f0cc61f42026c04b009a21d2a44c2f901f1521e42c82dea90b414c42a5483932200b2443c2050372221c05680210a8e03229abc4c526ad3ed60748fb49c5700e47155481870e3f74050547f859e0d92a3ec7d7042619f2a13d4270cdd239641488e4a44300e495b9220a57b02ec95e8382a8f707743275479a1520e0aa3bc1af014151d601d83d305ea0ab2a39c6830cf951c601b80e5282951be1c08415070551b619d8cfca8d70774a205469864606cc0505467806e015406891168113022c3788088a41f00d4907546585d21b6c80054638c3e4ceaa30c5cd0c09517e3e4875aa13b187c0e4909ca8bb1a9c9aa545ba8a2516620490f9086e0c42a2bc2d9063e0e1a99ec1c12679011e023806ea8ab01840165453856a1bb4156545187a60bdc156544f837e3fb2a26c31d2651512e8ca8351288d4ece2bb93b2a89305c48c85447a57a0e02058c33b0161510601f9440a88b07742b0803d067602caa21c68b0b25474621791d0a8830d0c059543f88560c02a10c0490a4a5082a1ec58300c23f6c28d81e10ba219baa10d421126d43262c28211219120063fe876f100150ee2c091a4a86350c405c543988820c42859d0b30c7d4b662ab802c8b1b)))) (q (q (ReplayFast.packedGroup 6 0x5c40e785cd2c224e62b5bc33107615ad60869156ac135824a0956b386620c5ab58c61926a55abe0869622ad5b1b048aa510fa156443c90b42078c3e50640e780410c3e46340868206ad5722dc82b969ca34303c417891a0ad531e243fb56a78ada551a79ec209037610ec79e48718af201144098817103e203405b80b910e201c2b51d6a304f15a96915891ead4704fc13a56a18e6e03dca5d569f8d6a1fe43d7969d8e521c3ab4dc7290e195a66b4987f8ad2f54a40ce5695813e205445b881b0cfe1ccc27c872927fe1c3c34187af0ff150160d99404ad275a443b986fcad231bf437d86bd0d9921c609b84b106a621c235bc7330d6e03dc7bf568f8a9e15242d3568d8d961b243ad568b8b9e1812820c5cb20815a26030851aad0f1cc49f156858f061e1438f56838c3e072432756818e621bf2b3fc7af0c661fe4265824aaadb0f6cab6567d89c259ee3eb87f6acf3015406e8fbea19b0f7c2e7877ea09f1574353904e8d5b157435690cca1e70c6479d90f2acef40ec8b456758e5215acaa356738aea55c28eac2d523a959c617c803b0a6e3e5408b808e82130424a6554cf8d0e533ab37c1db0c994e860ed93a0a37b09fc2c180611fd614cc36d851b0bc246f2a8dd45921f2546ab36c71f2cd71f343f955698d6a1fda8ecc1bd2ad142b683f91d921594e663559398acd305c435581cf0c9a09cc906812caa9706f430f954aac4705c42e69622accf1c4436086f2accb123c1394833808220cab31c56f2a755986462912aa6c706849b1965a85031424140802cacbf1a742ef93888c23184443c565d8c3e0672b2dc1a124a159663948095013e206c4098815122e4dd445b871f0cb2164a8ded45907a613a40be91bcacaf245cb2856558ee61b32b29c5b50bcd4e4e3e893930d1d59462b58722ac9f05d49cf564d82ea5182b25c2d52b5d4b0e9619386ac931b3c391564783aa1932b22c701062558e61029638ac87108420456418d821bf27dfc03b1f7d505601f9414a9af00eca6d4887a9ae221ab1fc5752a7558f60e58128ac77161410880ceac734fc421d9637837615640cc563583c23f6ab19c5d103c22522a6bc0190036034c10281b929ad09be06480210252108413745438d6a150ab18c3d7025958be1eb842ca82b0d0ca0a562d81321834984562b8f1a1e2433d5629864a1ee438956278416589688a816701214b369669340912b225426b5623839e04aab10c171039a0f6c096561f8f7206ac31f561d85b21cb4a104feb8b063faab0dd5d9116945062b49140a25b081489656198c264c22b0bc4a106061272b0ac7c70ff1584e06c9116ac235264096560f81b201540bd91beac1707a4b05560d83c242e2811c68727f206c4811560b83460912174c1d707b60ba4b04c02726fd581e2b88878ac0b15c4456407587b6075c01f812d02620544013807505aa0ba2b01d5991ee9580616a95a8abff211c43255fd813222b290fc5c7243d4e7e2e6939e9f1f01047c755f78ba21734afb55fb8ba20544afb55f988d224baafbc6a90bfd487e087921eabd71b04af5410b82165162afad2fb2bd20c6c83955f383b25552956d2ad052d57c62a68e8cabdf1cbc1929328aaab17343549554ab9b00fcae655d981325762af6c6c1211557ae16a908b807e0ce4845449f8f5e127aaf4c56103b21942af3c03f0686075c1ed8131004e0ad292cc1bf24b1579645c94c2abc7010401655e18676570aaefc807125147e604c91f8ab6b05ccada51f98c2647e4ab855dd891a342aaedc5cd245d41b601d853f20d957663069374abaf12ec24684faa16b14fc17c90b4abab117c49755d3822200b2ae8c3c3078e0acaae7c5fb0bf21922ae6c3432b85572e1e483c3025d57262c29288ab8f14fc85a52898a7e4a22ae2c591215342a41c055c383ae02aaae0d02f0f2556fe01c8163021604aaadec1750c0156ee29f86f8ab7307040cd55b7827e1022adac3d726fd43d619290f4a9c314fca7055b380aa56c2ad4c27f2b5156c617c95af8a7e4032ad6c02d021643e20a7c1630216053aad5c0cb0a9e154c2c2802d0632031c0c8c145032156a619b9412ab4f07a485755a583b6192aad1c8ff0631558e33a87f285eb00ec17a9562a30b07848c255a1804e0ab29e3c337278d4e7e1ed939ea15f068c8574f8f838642e40868131042a08647c7559f898e12e43f9554d8b06553287ec32521f944062c2821b22020672ab3c60d2acd56768518300ab371a042f8867c91a7234c3215599864a1ee4984c72b2611484e2b081dd0676484aacbc10b021e179aacad3430e25127e1a183db03ae127aac9c5611ef556461929080ab1f15840e38eecaacf069431e51b5aace1aa43de87c3208246d2a64c5cd2991563619b8f74ab1704340e0812aaaef09fcabb558981321834a219587a6ea22d2ac2c6930ac218640ee864a85d30d0ca0942b785d20adaac1d44322e222d2a39c8b712224ffca398724ab03155c18c557f8442087caba54738f9a51caabec5b902a21802abdc61f0ca1445e02a9116aaf30264a9e557788760cdc1885575a22a4032aabc5cd2aad5556aaa864aaae719fc388557183d2184c3374011909e004414c5343aae20e1a840d3f90f7242027d9c33b087607149a193831f6602caab8d05710c155be08681bf025555b608681c126fd55ae0e395698c3e) (q (ReplayFast.packedGroup 6 0x461abc3c32d2ce95dbe39494c6a30f461c29285712ede4bd4bc397890e520d6c19993fd12725e2e0d08f0aaf13076c018852529861ca4b3a88b912720c6c196880d03424494a968ef0af0f14942b892f500625e1c7bb832f2ce95e1e01885250092530c3949675117224e41979759101a068402080711e0217340a8922eaedf15c427f872906b65e2419993fd1cee562475497871d1600ccbb79420af131494a6188b5113254fc2e888b720ae1ca46b18d671d3e5e2c745804104fe0cc4179978905623aa4360978d8f721c2abc5c525298622d444c94eb0d9e22dc82b872900660caca10870d05aa1b04b7b5789808209fc19882f322b24c4415687010dfe0f7c3ad85c923cd5e1e0ed85cd2ea3010419e82f307b65e1a8bad1750df5461e7539187008209fc198835b062210bcba896c71ee95d4601881ad065e027440d88890e660bcc15683af07965d42bc3c131004e504a892c03107b60104024912500e20b540a88ea19d42504abc2c03d2b8545fe309917f2a6d5e0e45b94c2af0324ac3c7577f8a4a38dabbec7af0fdd5dee33e85e90d015de610d80cea593189410d92c8aeef22e449b5775900e23c436357738e4e1aa4b0a5771819e0e44064576f85aa5bb2457c8af0b755dae84887f8aec71ebc45b93ff0d0613bc39987f8a30f37ac8c3573b85aa3cbaafdc21b297d517608695b8a30f461cb838f32a30f57ec7a8976328ba3d4c2bf80e301b6390c27f809525e6204cb0393dd0c1a3d548c38ef0abf75c1c8af80db1cb200cc0248de70ae213fc7538095065a027c40988992c0e181cafd8f8727ba18347c48f090b0a551434e8733043619e433e85d10fae4d0428a8f970a465ceaafdc0db1cb23a9c019832d013e205c4068813113201242e6976b0a4654fcafd8070aed7173406d8e59113200cc2b884ff2ed63e24349976d80921ccc2fe86050ba2054428a806f0d9e0b5437d576b9bce1954b1f8f092172496c10a821911fe3e5c35487332d261fba8c3c21b230d5176071853928b959063999640aed3107416f57678f72190abb2c35b284b187c0e49424aec7457c74556dd86625b72429c8530e195d860d0809526c60274009953d10255d7e2608314a5bf1b0496f575d94860a44529575b852224babacc32f065a3d3203bc0772d35570e1a095c2a5471614951575780765c62b5cc35b2d7148960ed9224aeab06840d78f14a8bf05fc16a80908f831f04a2f56d58f161d0c3a796d4aea70ccc18950178e9a405a718d34d013d21ae43581af034238c2ba8c4cb08d9081e0e78206ae9f4ad40cd506181ee4182172c2ef05ca1022a1cc359287141260f2904927f540662e69018ae9b0a445ae574b850e1b72ba4d335059a1022a12c43b28495d1e39a93b4ae8b44e48e2452f8af614bab58c57d0d2a5ac2ba1c1710a6646e280dc41b008a458405b82bb203541860e69060ae835c4c02c8f2e892b00e40ba95af004204bc24a812aa9eb18640e794f4ae7f07342768278ae7b07a475e573b8d9e1beab9cc5590ca10e7e1cf839306255cde04f88131132207cb8596a6ae6b207c44c970aa08b1a6c2bd9044a03704dc258901aae670a0c18c56af80825abab98c5390b9a4436353914522195cbe086972d836e04a2830c4ed20c14b06143813f25815cae0f293faae5314dc28d52218a7e4882b87c62526794bae11a823f25d54a9e40f970e9c774e343939385254e4582435c86b1c755c9e90f875aae4b07c494c5723811a48f404854358a7e50d2b90c6c12e41036e06d9116ad6b0cf4b5a57218e665412b8fc1c11fe55c7627787f8ae370bf4a79571987860f1c15656b589de5ad29f1c73727c55c5e1ac84df07595c5629d9434ae271e2c37d571181ea14f417e9434ac2b13bcb0a570f868e02eab5bc35b2d6d518e0e49462ae1b132433b570b9f821c5c32953b58af64ed272ac1ad035e3952b84c53922195c1e0719686ae0b0ccc9fe45b38b66532a9a3d34711895bf6a8896fcae073e5c37e56878a725a1ab80c5392dff1a6c2d456fd8566590e1e19642adf71cd429c85a48a5f14bc2d056f98a725a029dac52f22193bce1978f751eb654b4779510f813e205445b8813103e15b4887916704724ed288dc0410662456413f831122aa56a415685570e02130487b819105560f5c10a911aaddb1cccb7653fda67a15649fe56f78e661bd2b7ac35b22555bce27a87f6ade3161406656ef8e661bf2b76c4ef075d5bae2b688b7116a22e440a881f101a45a48b38231242d5ba639984ef07655b9e1e283c706315b960d981a71e295ad61798733076d4f2e0db96b489e7037ca8e835f0d3e0844b1592e500be16142795307883a4f2a279d16323a613cc98356e3aca2245c45e94c2a85f0d1ca1756e181be5b7e1ad951cadbb037c49384ed06b60eb2b6dc209228d5b662bb8878adaf1bf4b48877b08595b5636686f8ada7008c00e808aada33f5432056cf8d925b22b66c7c10f9244643ad85c50bb645142db80210a355b2e2408316ad931b5c7dc56c785e656a2a15c2f128555b161728357075945b6078916ca0c31acc83056c3839e4e62975c04525d518ee304863aa9fb4cf42aa94fc9d8f0cb41978ec6ab0f561ca6156c1903e20349a5560987b65822b5fd1630c055af6013801d0261591e3559646ad7715b49c692db01755ae619983acac23) (ReplayFast.packedGroup 6 0x524c91481e11a5e2d346cd4d55833e45a405081c1065e34ea6a8d3151b1e5d5c19e831b1b2606b40504d2f878a0f24b2e463daea2377a114c2290c7a34bc0df82291b2934be95a8d94969b1a2c9ff463d84520f146aa8d5124b635b4345863d168b207cbd3463d8ada4a648b38d2e845315b4114863d1ada5e9434597a68c7b0fdc1fd8181044618f25a1c037234d18f60f2856d0eaa1d2c1e383c507860f2431e80e7006e25bc4b68b45168600b402180b71042572cae187cb169a3762ae5c56d012e4a3a31ec1e50ada00f4bd68d4b0d16069430697a510862344123863d02a216e4ae557ad9bde5ea62b681e522ce208402280970c1a490400988ac969b11545a642299ac600f41144d69866a4bea697cd2f2ea235a2bd3c8b527fd5e9640f8fbb209135460f083c5079235446aa81f1033a18946b852b587ee0fec1e283c9032a4ad4a9a57a3878a5bce92d8d94a5734ae44095083878a0f240f081e503e236548418df69c2348a405b96f31a9d366e1e283c91b36420c708422983b208a2bcfc3312ead5e26360969a9c7700c42b68813102e205440f880d116e38eababc2f12ead5d96bb28da2aecf34fc2928ddeaecb5d9cbb28dc0aecf457c6e057658b0e0d728d3c3c7079214148d35755838e4ff2ba8c505078e0f2401c91a6a203189488050558892415447656f383c2420a0e4c1c927f95a263b58e74acef028440d867f2d392d8619c8b60a7fb187ca9a4ef380f200b2435c19322550d76bc88ef310d64ff41ae8ea4ab070cb498a95279f6e5a6a1aec0db06ba395aa86c7d71fb10d76394856b2a1a00c46f18f832a4e3c1c0d09169102e206440a880d108e22dc2c885230b9a0d729fec86b1de65e4475280db1cae00c4394856b2a1a3e147c194072ec222dc783881522d2027c0d6831b2eca3dca890c1a52ea93e3e0d2958290d7018493f8ef310d63e3c89097a927f90026004800f26e94ff645a88b1117a245c03085830e5215ac7f585330d9e5a24b2885d1068e44ac0f08eab12923aa2890cf8f117a245c03085832a9a1ca42b58feb0a661b3c36d96890e3e17843e68d630e661aa4b794f8f8e52501c755486b80c249fc4354e41acee4ffa435ce4122425d9c45e8917116e205445a809500c21ca406d8feb0d9e59441a38f8f10d6001c9ba8e5d2237182472d486b813e027418d93fd10d53e3e98a80db03b61734ba88e429c834484bb388b7102a036c7c78e411ca93e3e050832f1ca1390639491212ece22f448b80611fd61b3cb288347116e205498a88b5012a553428280db0b9a3904003802f26ea41ec72e8e430c263e3c7164e41a62a036c04f832f22363902bb3c0610b06553439480db27fe501ca6186831a9e148c7f587332d121b6cbd185e109e94486bb380310e5215aca8680611fd6448436788b7117a205448b9169262a027cb28819f03420c6c1a3978927fa3c2abc4c5cd2ea25e7c778576780621ca40308feb22421b3c45b88bd102a245c04f96512eb20d1c88dd12b00c25534282804105e641ec88d51218b0614ccb4485e100c23fac36d954d0e524ffca0386831bee1cccbd2435d8d3a1ccc2c285fd0c0a05441ae81e10cea44841224ef3af223e047799788aeab3eecb1f801324a156e6086843f2b713bce7798ea6adaf06c4bb35079871a44aa78ad26310253bce9408031012a3bcc83c9755013a3c5440950799bce01842c1954d1fd614cc36d96890bc25e740bb96d70bd21ccc83c56d780c23fac36d85830a665a242f087332f4d3c567c48fbb2f625b5c9318f14adaf3eecbd8963ea0f301842c1851d0db60434b4485e12a9a5e7427a883305f65b5a779cef3035a06847ba979f1e113bce7798031013a41e435485330b9a444cbd750798b9a1aa483c4ef38b9a18ac01897ad013a027c0cf81ad03420cb47ba97511de55eb635497acaf63004c9288f08af5f160c29996890bc201847f587332f5d41e6315954d0302070c92d864d078a1ebc7c79079065a3bcabd6c5cd0a66444c39380610b065a2428e85e12f5a5ebeaa686db2f5e3834bd257af9032211c2e6954d27425e8c7ba84cb09ea582c6cc57ad8b9a070c326954d0b9a496c1e28f8f217208642c196890bc25eae7cb9692aa1b543497957a98d161a2475a48c1900e23042e046518c9e17a432857718ef61d6a1aec73306b95cee7cb8f2e86bb0d74021805f2e7601ba1aec0cf2ee20d7479757a7aa9a5e9627a97a3a3b61fdc1af84c922555e86148828d2d355e7e1ad9425866650921ecc5232c810abe1ec86cb055d5e76462840906be033abccc4f523b55e468af80db230e5e4471b5797ad3a19fc45e8936af235e4429291872f325e5cb638e832f370cb478e5799a30e5e64741832f1e555e66bc88525230e5e5e7419795806259d2bc8cf33230f457c8c3578f903a02828c3d791230e036c70c978f1cb65e64bcb80db05e65e52bccc68b28ee205445b93feaf2b0cbcad48e50af271ee4b56d6ad0e155e46bc791870ae2036c39497912f26148c70c8e431a7e00d419685cd013e206c40a867f116e5a6cb4e93ff280e1b043d786831cba551439987f909ca3f62bc9c0db2f265e54bcbc32d1c855e5606d8e18af271ca470c9547006a390abc8c2f32b52036c72882f300821ca406d91550d8238640d6832f20ce0282bc7d1872f13036c72c5187a2be))) (q (ReplayFast.packedGroup 6 0x2366aa081af24ee2364000881d25e156e631495b8a73340140e79051241a4e62ba8c7cd27ad5c2e06f9790ab4b1cb440f88b52885412641a881f20911a5634a95a49137208444d88b72e1521c6409881f232a21c2b85d70b271902c60ee80b0ae9b1cac87e572d8e5643d2b2ec21b0cf9595e3979443116e415c87e563d835245a2ae1c0310145545e02a9516ab5b079494c5573814255cc40d483b84fe56b20dac3cf036a20ec43754bd846e4c8aa2ac04107b60ad29fec0cb098a03229d2c79f08614c4e0d4809ca3eb069c19180a2a21f130c8fa4d2f80621494697831b221d4c3e01f930ea5d71aa4a4752a78afe169a5abc04529792d465ad8b5706e62d42943c0a51bcd486601a96a6a3874c4ca7551a1a38602946c291a11a7e00c490c8821102a027c8b4832f033e2dcc6e85219a34234fc2b6921922c1468629191a10149470e6c291c30e5236d49c688b5103e15b419892012eae0d1c8b08d3ea4330d1c900c3c7078a0cc418851c38e520cb401a96a71b09469e03085830a3941460e781712401384601c8e109fa700f40e58dd89c770f141e48205036e0652708c3c3079205b4b964dd987860f2481f4d7f80723f4a6bbd74d16d1355e1e183c9007a58f26aac8bd254134de1e383c300820aca69ac2d91fc534ce1e383c90a0a51525c3c17b23712dee0de93fc96eb05ec29f91b896e70f141e184ed067a12625a0c3c507860d045a041c9878a0f240e44b4189da1262114c3c5079208140e4c1bb032902966998229078e0f0c1938b41014a36d401d81c9103619fc17c9789056507260e480a5168208a46da92550aaa368c699832701424d740cf95351b2902961148d33064e029445b8815215634fa052c2292772029411483670b0e040c69983270e5e07242918b730a0a018499685830a3a41ec1a386cf005e027cb2b881a96e708a43978b74968308a43978d33039202941b38587241e205445b8b4116e6040c9968b75aece4e1c6ef4b739a6608a40e48da30e5e483c40a88b7280e37dc5a080550b0a032c3ac874b05121b3401a83f92f0e148cb738557250241ec36e807f0df12d061148d33241e206c48b803505121cbc3ac874b068e3f8c16a86cd2f0e59442919218839336140e483510451072611483671a9e0c6c052858701fe0fe41fb83c507861cbc69981c9170e0e0c1c0836516e62dd42248b7b241e3edcbd0463d916e22d440a881f214107260e493ff04520d9c6a7831b0e5e34cc69a88b7117a2054433920f014243d41c08d792c0218f20e4c22906ce353c18d872f1a6634d4052858701fe1a2c6c581c90706218440a935d2f4507261b383f907ee0fec268823b1afe07241118365168134d62b68d35214202ec40d881510ce22dc1c1823b0b2534d64108827103e205443388b501420e0c12085929a6702946b14b8790be207c4308815014a355c8508d7696f724bc5bd4b7d8fb21fba5a1cfa30df518f61e281af0342376492d8d92814b02945a1822906ce368c6ef872f0ace18f46c28d4f2106013c19d80b71ba22d86413886706a243d231ecda3006e0d9c1fb83ed00aa034483e907b015e0cec31e4b55809e2d4e3978b548c7b13ec6e884d112fd0296052833b0c790296052863d84520d9c6998d4e814b08a45b080a50c7a0d9c1fb83ed09f60fe4180831b1ba22d4c16c8db496ab0d4498c4b53878a0f0c5a98b5508922df231ec36707ee0fb427d83f906021d643a583c31a6a34dc69d84d10c7a1b345c340a59a7e08a42c38b6106ce04046aa80a7014a36d416c93a507860f2439791c3025250842f68ddf0bf24ef26c7c45d1975355611483670b0e0404699c3ed07f208a41b38b6106020f1c1e48db51a7e1cbc19082d900662864a108ddf00c200f40164b61807e363c83d8b61067234ca5b0c22906ce0fdc1f68d5509f6368c6e884d1064a2d826cdc3391a9d363e1e292869aab00fc14483c707860f242238343056a0ab43778d55005a1414bb38a81125e2b326aac03f06860f146998d51815e15348784d3384520d9c2c383c7078a34ca6a7c3f907ee0f1c1e2836506212e865d08239046231225d0cbd1046a2e82699c311017e04025bec3c5078632cc7fe80a716ad18f65ab829116f908a66e097651b4636142b682290c7a07940d094931a6634fc18d97571b6a0c6c1e383c5006a027440992a7062134ce1fb83fb0c7a06041118229034207942b680a11026205440f8fbb20a222dc05b9299001606143038d330b1e1a0c6ef91471bed34ce114863d03420284699856d03ca204c40f80b70086206442383f707f6060411180390a460f1c1e48d4f1aa20e941ce808f02a2091c2c58a0f005935464b7907a9a9f27f483d4d338c7a079411481a1102615b440f80b700864a6482894931a8a49fc6a7463d845218f427f804f1aaa354469980310a4a443a699cd8f1a6535466aa863d009e08a42b68d511026207c84180b69aa33544050819f2569363e2b68097078a0f2495a819f0142204c40f80b703c238426aac63d04520c6c697831b065e0cb469f97571b1e36c40e092b49a5f026c2b6858700d200c429280fb2dd638ec2c792eb22d118f66ca863d045215b404b83f707f64ad40cf8d551026205440f88b71a5e35146cd8043001e469c93f822aa34f0f141e48e11833a181c43c4d9b878a0f247084d2f808a) (q (ReplayFast.packedGroup 6 0x35ce62d8f791ae6384c19787b92ae560c63c487431bb71f2c3f74c5b98b635646b781b11abd316e62d8ddb035a36b262dc1af0366367a3d5c40507be0f0c7f985550f56189c62d94d50eb60aa41688fb898b715542ac94d5059a400a5f3cbe73062316c3358c6ab063198c32f8c5e97cf2fa45f3865d17e54ebe02f93ae972b2e3c599863316612e3e59d8b8f0c6a2e52c16c72b0e523d92bfcc5e711fe17f437287eeaf9f0c941938e9eaedb305460f863318255bae2f9851d0bcd578e25b827f04aa08ac0c8805f2bc55afe1559514a9ab048ca6a55cb858a60b2948c2c301825ec28fec17b2521447604891ab223a47f2a7dc17b00b614d49b2546180625baa720c1af0d16390228fc1f10c1215b43458821116e237405d851f28854f9e3949408a29b4534914407780ee530a9b7c65b10f14d9e2bf89249e5b17747969146a4231aac299817128c145be2a889249e5b084c7965121808a509a86ec55f1249436e04b881f10f202dc303936e9ec315f49f34f2da4225afa792c56d03ca490405b80132b962082729cf2b0a8e37446ea8e5325123942729c55f1eea15847bb868b27fe22d48908f010c12002445c880d116e21342a6854b0a9200f40df92f7021a02ac05e80c1005a400c13d8f4d00660c8416c829721b6609a724c03701a202ba6ebc1f1225112b68b78815116e12b42c4c523298512b640b880d102622643418e49006216242568dd70ace1494024934100e21744bfc4dd7902a22dc409881b0cfe3d84397846f1e4916260188815116e20647ea8817101a1a147bc868303521834285927f0bba010c30185fd02a216e403886410b12375a256c60d035239240188815116e20647ea8817101a204c44c868b0d0615ac25686410b721814bb681711e59392640986851ef21a2c341860d013243747248e53250a44f4b038f2c9ca720647ea88130352183404c8e352f9e19042dc85fd2c0e177472950dd8ad6205445b881b0cfe204c792c4ad26e1392640a88b710323f54409868b035218347248f2502f615ac8dc84ad21b945be34581a9014258f41938f5f1e5644f472844ad895a57626ebc4ad1bae57644094dd78352183404c80a1013a58f438380051166164441c852926ce0624450887f09b912b63428f790d0606a400384ff0a06140404e881b1026245c7dd872922e245cca7d859103c212b4291916f0f621ed46eb916aa037207c406901b213d60be1509804b05b0b040164d5186723542c15c2c306c9409e34986190bba247c8a393d700c6409ac14d52701414bfe3eb84c50cf94ab62a692fe90c700cc4308863109a20349565827806601bac12c7ab23895b46b688908b0471d143a886cc8ce704fc3398226a0ab10643b29054b0430ff41f78300b03f0cec189581d920e3f12c0dc1bf1dd960662ee81710d3e14cc30154f58b9a53d2c0bc0d1127d5e9e9ba97a6b02b1734ab25813911a604643f82f6b01f18948a356db8d3e1894b6d580d80ee4ffa977c04925dd602e2be85a0b01348d48b753d9a62606a49ec500985760da480458078ea21d4c2f384030db960162119498af5f0b0cbd74ff78f0a105415e8ff6b0070f0c2118408a3af131c8eb44dd895a402a26cc4dd07c61362814c26d09f5343e22190f29a1330dc1b88c7c9a0f1d948149282992340dc9414c8b9916341c646866b1a1d322e6848c8b0cba3242684c65f0cc6342274ace891e8a3a52a60d4c125b648a2c00c1d302015ffe91492db280d5c5e030932d2c76040a7e6c03305b23f328f7c6b523dd16962af85a4ad131154b4454bd882e52f249fcd33127d461e1179186ad8b0cccb8b566986625b129f0c53927c1433636590ccacc713fcb3155d78b9a59a29d2c24f2bad080e7088202a67f009499f502b8af240aa5a0c1d1168149f6086927c85ef12bc9d242af85ee0aba2f1c6210bc55ace13f96b2acf314f4b3c414f80ae053a7f5c0611fd53a1e06c8e86a9471074a515333827e4cca6d4c0a51b51244e2ba8912affb03d4b8053c38d364f0a9f7c6b127dd5fee2be8924aff3054430157f790be0e02ad2c5672b4a41aabfac813103e3f42715c5351c555fce2e59690afe303ac0e5803d233546660759198afdf15dc04b881f10f2003c91451fd812246ac8fe82a1025147be27b91eeaca31ca4b2857ed916250f2bf5c57529fd581e27f9606afd314b49b657e7835215e40f2917110264bc4000800524815f9610e8441297d5f8e7fa8f00afc30bc4a7957df837e02aabeec05b1f7d481e29f9206a09322dc82488b4afb714fc37d57d980660b6403957d783a63bb2beac591259e485abe9d7cf2d395f4684497cf8f5e5f3627c873323b95f2e1a38e8caf9322dc31793fea5df159c29292ee90f721ec7e257c79f8a416682c906a8b4b03a429e85a4af8b17a49de57c3903619fc7e256818d825a027e5c03d1f955f0613f9744a25315e4894529583ca4a52bdfc6a70aba1734bab57bd81e614f4a5dc731297546ae00d91aaa1df0cdc87757bb806a027a336c7cd0cd95ee677c8f6903ee3b32bdbcfa1059e1d6420457b58046007404657b3897e0c5abd8c4c506c95ebe2629512a5fb12ac97e57ad915224cabd2cea5009e39aabd1c32d064e3d1abd0ce9706423a2aa23d44701715d96039901b242d09be06480cd00320b348b1826f23a55d5e30f81c30c95) (ReplayFast.packedGroup 6 0x408c7994fd99e6a1a247c34ddb98ce30f46358d5f8f1e354e4a3948c9a57064c4ef84bb296d1e8e4ef84bb0326067ca5b87a304d61aa46a84d298bf61bf262dc17506011e8e0cf89df097623240c98125084a05c4a5b87a31ce619349568c5a9a4f349c31a86371a51349e69386391a551e8e0cf81250f46064c4ef84bb296e05c40cf864d1aa3354c6a88f3503463c2a6a9cf771e02069479547a3884a5264ac9842529321ddc0c987cb0f4643c26a8c1b103563baa66ccf691e6e595c7c54b8f807e35425c5c19f17162e3a63bccd90c72338262ec5470a9619f262dd0952931277e03e8425205d232603e8425097240ba271c2550976089a1d8c2551fb10e5e22b8c1480fb01f4212900f0e860f0c27a84e52a2a064c7cb96f720720b2cac087aa80fb0e5c1d88289023e01f41b38193024a2324271827f29a923261c7974e872f48342fd83df023e064c09284252e4e12e41cb82cd22a2405c3f78d5f2d65138e4ec89e909c61d8c81c9307057a27c2271c9df13b24f244f443b1823e01f40c9812518aa138c8a88c8107621da463f97f92c861fa43c58c790e2a31da1d8c1932ff201f40c9811f241a310c271915119021e7c2fd8c670be6317432e83bd024a31542d6878713ee05c408b84252c861e2ca468c7712962534461890f119616fc35c94b30c6631c45f78c7f25165afc1528fd9018a1fa405e83b089c701f40c9811f241a310c4fb812518aa17cc62e85fb18ce05c408b827d29aa017c7ec8bef027652cc32f88cd129e523464087df18fe1da431988c887473a14a8a407d8e6601f214fc1ad034e3baa03ec4e318b61dec14f874d0f1260dc6ed842509c6316ca8a829f306e101408b819f241a0494c1884f907460aac03e85390a66019c6a98dd5035a369a1d1c5490aaa192a14fc42509c6316c3bd95150d920a7c1d1819f241a04941e18fed223244ec1d884b92c860b34a6a85490bf6192a89dc42509c6316c89d95149fdb138c2128c5b2a2a3fb489dc1930746578a7f6c1170746067c0c9842507860ec425c964302e255ca271c3a3033e48340c98125084a0f0c1d382f3300a403c2fd81230e86193405584e31f2d316e37a95110746067c906819320720ec413480830a7214cc0918c5b1fda02cc06a85490f56019cba594d49fdb045c0cf8425078639cc07d94b7033623142aa87aa98b7109490685fb0746067c09283c30c9a526489d827d09e90e8e27c819f0326316c2a583a3022e066a1d1c3a3066a39ca1d1cc5b0a92151c1d1838b07360e840cf920d024a1094c1b864d2932048c154829d29aa01f429986f50f565bf403384bb0199316e1d0819f2382316c7f68e732382067c90681250bf6193262dc19f024a55ec0cf8193084a0f0c08b8fed09c6316c9199642a383067c0c98777022e470492d819b0c521f2a8e0c19f07421094a4c91c1053a60dc154877707460e6c09283c31ce6544432592ad0aaa446435f87ab09e960de2fd920cb06b0aec98353c985765da420e8763279160ce36e86f8a41b1ccc9065233a96e066c12a92331fb15ce63848b3a98af1534b9c4c3b982630ec22b8c56923719ac48d58319fd20e8497d520da41a1dec3a183c30dfa13947cb520d82e24832b93c1932e9d483690686a92e4d5fe625c974f86623a12b93c125023e48342128193201e4ab4b5956b78f121fba463c13b0cd6231a28bd00f07861bf437d8f2f2d7e1b2428b85b6a41b109480782f32e26064c2128117023e5adc8078123078613d4906972705525bbab93c27d07620ac4166896b2d7d5ade212900f078613d42728117023e064cab98193241b1094906900eabc70e547425573a38239cc0cd8195246715448a1520d872a0e847424fd989763f622dbc5b70f5a1d6a8a8c789097a590a81cc4b90f160b3cb214fd9832a088a271c4bb09c652dc7394195ae9e06526cfcc73187e115c60b47ab85963f620c9c4b70326109480787432c860a0c6cf87ab205f05c427d4d9f884a0f0c282922b29a92b4e31c863715a51eae25b84250326403c3a19643241a545409287ab1b3d3f6616894d49cab0a0c02f95aa9b3f1d246cf85fb05d65bba6cfc2eb0e665fe437a47ab896e064c0b88175084a403c3a1964305060d5c1b382b9023e045c091920d2a2a04941e1869d0c9a0bac39986f52df23f64168852329aa155c18983a1066a367c3d58e191b5b395471b4d9f8c9a367c5c794830c6e25aa6cfcf531d523e1c0199786971718e431b8b8a9ae75da43af902f0f1d1eae4ec89e913f227dc3b490388327109425b817109f609fc1988193202e0d5cb224193884a12dc0b884fb04fe047c3d58d73054a367c0c987ed1b5a08ac1ad96b722b202f42ab94d49b5b367c34e81929b3f109425b817109f60f7c08f87ab0786590c75883572bc6456437f97268327049425b8171084a13ec08f87ab0326367c8a292ad214a45641ad822a9b3f1e241ef87cb0e661fba6b9c4fb066245426afd2ad0f95354e1ae8d588f57354c21284b702e213ec13f833106ae59143d5932e9aa7109425b817109f609fc0a89643202e4cbc08f90b91fe60cc409185550a961564312900329aa4c3c1cb835b071e010c8aa86c118b660c434187eb1ae6367c6ac8d6f1abe354c0f887b917e1367e6cf8dad246636326cfd833246655cc6cf58339b0255ce19787b9183d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc62b697d48a2f349c28b4be797ce0a0c1668310858b0c041628be697c35db45f88be11a192fc631c86371a052f965f88be50c6e18cc5ff4bf199b6338431a8c0897df0c9c1908e9097d75174adc91ea97cf0a0c96c831697cb31dc6004be18c6a34125efcb6f16be2db43af8e7496572cac37e4b3996721be25cac315171712e499a4b39a0720c52596c03719f92c963548b2496573ea43794b2580fa122424581250c99277e07f8079019d253e202914291935e2c79a468d80be1a323d1cb8b17291a361fe84050d191db67a18eb503423c62346d3350195145e6398c510c6631821dec5492b950e8e4cd897906e225c20c9c7970cc612d49c9407d80fa10940c983fd205d0db64968790854f198c25a94948537116473a41f593ce00b20f1c08304d2167c0814193823e1e8c4ef84bb094623248a88193084a078ca4c87eb05361fa480b8125054e1ce45f081f50ec62f9462c8c5129160a944a68bff125a52aa153cc4f0ec6319a14dc07d03c61fac3bb829b023e1e8c4ef84bb080223248a88193024a0f0c153907f0fd20db41de865517ce05d408180f90be644ac88683a2877b1ddc0928175020603e42c3912b0f1e376c49988eb0d1a18ac29c85fd072e0e8e2f387530f950e5e62e980a818f0154063436d964a2cac59642a78f46047c8a888c903c61fa480b41e3824a064c8a889df09761e8c08f842506da4a2c1cb81e3187e2fac63a8c5118e231843318d091abd078e09287a3023e078c0fac7610eda31520f1c125032601f48a889df094612ec3d18d2b0536047c1b683971192109494583a30a2e045c5ef81e305420d120f1c12503ea078c15383bd17dd0a9e09283bd13ee310c63f948b129e161c1a28b3904fe0a9c7798102877b1e3c6af8929188a414ca4a41e3990231646238c8317e6302c3c0878f083a18cc1de879b057624a4499887f10e623ac34781e3086907d6092864d17e2300c15d8c110cc6320462c8c470f021e3c20e8633077a24a443981ed03ea3bba608c12517ca2fbc3c7892b1186057a601cc0b0cc62f6a5efc19322a2277c25d87a3023e0e5c1348b2d164a2ce4595cd5f1679145e6278c3d18d231ac3b6871918ca1c7463186e717d2319c600851718d50e8e6148bdf184a30dc6178c2d0eda198c6af8c32872f10941b6928b023e1e8c4ef84bb094623248a8807d032604943f68397074630a45ef8c37186630bc3b68b2b17ee52bc4949053292a19ac2f88c2a96570a84c10808116550e8e212928b074631d438c8c6e8747128c1cb8767074631e46208bed18fa145c60282a13042020459b45178f360ef428b43a3872e0e8c38c8c4687471d9c25183bd0e3232045f987810746302c15d841d295e24a4439813b0be2317a1d1c2a13042020459e4397990630d438c8c7a86db0a6c08f87a313be12ec464915100fa064c1b683a31a520e5c3f68c03183e1c1463d4c038e12300c6104397824a30ec3b6839718261c245ee8c211822198c6af8c1c982731146418bf11abe31fa601c71918350e8e09283a3183e304c6108c110f36604449d8faf0e06394a1d1ce851d290db608f87a31192454403e81931b3e3d7c21283a3185e31d460b836d06d231bc601871d0dce31b26cfc11f0f4623240c984250746367a729d0e9182934a66128c3508ae3032684c7630ed231fa629d05329190a6e08f829a8c37107480445bd86d260d214dc29b024a16f43f487ed0c9916f614d88c90f4616f48a886a9223116f614d85610c561e8c4ef84bb1192454403e8193024a1094341864d0c963fa497d94990c3609a4c1782890fd2394c2de8bfb17fe342460345bd98a616f480b8cd9883a34022dec92b118616f2629cc2918b21c64629429b8f46277c25d84a3080223248a8807d0326049421283c305361ddc08f949905121f2c83f87eb0fd21e5466c911917c234a45f28c2918b231546298bff29160aec20e8371290e253288ccc6b185a1c646324cd9884a526401f811f305e33640554d2985361ddc08f842529321f2c3ca87530fd21fac1e189df080241fc14487a30976128c464915100fa064c6948be119b2394c6849017990230cc38c8c789a131d8c6844e538caa2f9c2f38175225604042af852e9a131e3c494893120a6216ca468c371816342415d976899b31ddc08f842529321f2c3a9803f305e0204059855f18ba040489585e711aa2f9c66c4be197c2311c62186630fa225344969339295630fc1528bfa9a53047c5958b3d0e322cda14dc1750535145e15d8783083a52bc494887f20a621cc21a81f529290a6e21288c900fa064c28b830105360a8418845178786277c200907f024634ac08f81170f4612ec25188c922a201f40c985171a52394c33d85f30bba3cecc194fed9eea39442928f72929f25344a7892d11d61e3c346863318a9394e092811f2df2394c5f8901718b23fb463550178f06405c6338c3d17d231846168c01267210741de82bb125221cc0f681f51dd5405e3318be51fdb18cc7ec4bf198d22fc43318c829ca73de47c587b918fe31146418c731aa64ce2694c7ed1a51145e2128125099605443bd928b016602ac2a4854b0a9a157c0808e530fda17ec28b4e53a256157c62e88d519b23fb47298f5e9fdb3fb41cbcc3d072e31a266ccf7919b23e22695c11f1a552c965998b250cc62cf27f6cfd90d0a) (q (ReplayFast.packedGroup 6 0x8a60208dd883930f141e183111b8e02941bf8f5f19f613c46e48433093a12643d7969d1206207c19d8dc7014a356c26f81a91b2208a470881c91fea35ec69c81e116ae373226fc3c50786301c5fc8bfb20aa2ff2219c8851ebd0dfe18887550e96111c3cf837f1b921f2c3dc84de86ff371c0e780a486231c9c6f380a508662514223831105120dfc0e5834489bf1eac4648cd486ff0f141e18cb1195e112422a88c919650c460cf80a50f460c446b184470eaa1d2c0e987cb0f560dfc430905721fa1c346dd86c109bd0c4622387550e960fb41e383c5068e0d44b7383110aa6358c0e98339014e1f2c6dd8d79019a1eac3dc93a519a91e8e050881b0cfe219c38787a3070d287eb038812928b3744442c1cd014910ce219879f878a0f0c59a8ffd11921e7c22a845917f11e7e1e283c3197611a45fd4433878a0f0c51b8433198e32ec5fd87e30fd21fb46678ccb199a33243cb8765250618dca184433946e1e7c4428433128a0f8c2578d0719a61f8c67244338e4e1ebc3f487db0e1e288450f8cd719a6240c21992832a7a354a4a2ca370f3e22144a2900b19a925163f182f72016339a442c883110a24b44a2928319a61fa46698c0719c61fb4b44863719bd1e7e1e18cbd17f21f8c3f487ed198a33046618cbf0f3e12bc3af863708624e2c3dd4a37814a08bc1e283c3146e32ec2528cc1083228e626b8891125a1e4a51bc0a5045e1c9c2068b39094a135c448888d125a21fc829928316ca1ebc3ed870f146e28e46728903086654f4a464b65a016338a59cc4cb014a08bc1fc83f707da0fec1e283c319622fec59c8ccd093a2da45b2910a96d3132c1e280a5045e2ce435783c5078612743aa83f719961fcc49787d9051241742b0834496cb0f1405286370d6a332259cc40d0fb6333c6658c9126492cd61e283c3166a11346c74b35878a0f0c5fc844917f52c96027857306a2511a4a0c6370f7524ee2098d068cc3196433093089193111c1fb83ed078a0f0c3f187e90fda13ec6738ccd1986338c670845325063024494824f20a6522c644486388d2218a3d5c3c5078639843d1c3c50786113c22f8cba8d1b5eec6da44df807e5742245c2d9091315b4a2343bd9a7e358c6f38ddf0a4a00c496141238b224c645f89421116a0aec20d881f05be02dc42a807d896204dc439407980fa01e43bd8123022e0f6c1de874f0d990a1603e84ef05090ec639a8f7e850b01f42438489024602ac1ed8117024a2c94142807908ee122c22387a307620ef63bd848708ee2f9cb2184b91e761b321d8c78d0f12372c6b78dbd063e24ea162c7ad1d610a163f6807d09c213bc21282852c860f6c62d85fb2e250a1603e848708ee0a12135c7630f1d078e4648ea880f3049403c4083807e02aa03cc07d090e122423b84250106048c08b83db00f2078c059854d058a09ac59c42c580fa121c244812303c602cc2a4807901060f6c1d396d509bd09ae04083bd0601078e162807d0246359c08b848708ee13840f1407980f2048c03e8117058a121c2448477091610941e180ab04d61a346b383b11cee0694b9c89408d1b01f4244807909162cd45c68639173109ae135812300fa121c24480ab058a3a0a135c07d091201e4245826b0f450ec6a5b945d076223142a885550d1901e6091807d07b6045c1628b25090e122423b84cb084a3aa405580b304d215242a6855f1e6a37cc7a98f8700f2396c01984df02023d9c190872f05b20e1ca1088671f0622f4030927f280e3e2a26fc08300fa137c1d383ab2c861eac37b40799be601e45ca4517806e02aa162c517010601f42438477084a048c08b83db16ca02041d382c496cb121c23b8be72daa1384b2145b781820c5228bc07d090e1224245851704d616dc4a083db16ca06bcbcd4b6596761c2459a494196de2ca431c8b628b6f026c03e848708ee122c2238941065a2c9403e812307b616dc5b2451780fa121c24484770916111c28b8be11281145e03e848909161e8c28b4b6597de3d2a28bcb25065a048c2db851696bf24c449588f511861b1c39f85ba850b048c1424517864e3d9a041c07d0912122c2fd85170f46020c09185170be617ec2db807d022e121c24480ab09be2c9423b848b088e2f9c8a8964312760cb46b745b780fa0f6c08b848709be2c9423b8dbd03c5145e041812300fa121c08b847709be0e9c1d5951103c72f9cb2140838bf601f4243848908ee122c2128b690106048c1ed81e317c2145c142830117ca0a3c03e83db09c236e4b214285822e2f9a0f1c07d16d209a404183dd07b6048c5f985f30bf6148c5928487091211dc2458b5f03c61f8c142853902050a1608b80b30a920ef43d586f483c709a4202811701060f0c3f781e30b3e02cc08085490a96153402f85b7050a53525afc48b09c2454426583cb2c8635346de87ef06420b643938863070d24ee5b28b5f16ce2f7c5b8893b0cba314a5b4c07d091612242fd87a317e62c942438477088e048c0558c1317de25065b48b6f16da2f7c3b38941125a1e3a5f9c12300fa122c2fd8b25090e122423b842518262fcc6088069022e3d9c5f08517051e0b145f24bf38bf6148c0a88f4b17fe302c5f085170e0a2fca609c3db00f9302e7a58c0b1c7d30462fd8e4b1ece302e04187a29807157c0594bff8a723d225f9cbe10a2e3d1c950828f277d) (ReplayFast.packedGroup 6 0x1f603e885505bd10b68b1842c9ceb05ec29f936488b3279454984591575398601c80e72fbd394e02d9728906320c40ab47398e721f4271fc72b064e0ee41a880011fc13426684860492831d7c3cb8940849f12ec12784fa9c6340dc6aa4e119682368a6edc4b9072a37321f3c37b05be0f9c26d4d07883e341a6e6c2691215372e265872706f62d42026c72b009a5a726e4c27f066e51d26e3c7a70f9536f63af931f0f220fa481a4dbb80ae574a6d8c0e32e15367e31285852cb921be22e83cf10de4074401888f1f6205626c9c137095221ca622c38f188936461bd84d49b1f52944944d7f84a2030407f4d7b8c8e3fe26bcc56b0b192e660c684c1173135c6249982e9adb107c81a4d5f807244726aec13702b1097e12f890a9ab7109c1cd84fa9aab129c26a4d4d8842121c27d4c098832136c81b950a8e7704ec32f8c090832224449688cb0e75352e1b494a09a8b40cc050473b8bae1cec3c84c0b8f36302a69dd1150a7e4de269cd249019d27be4ec89e1052227ba69bc785057e01f2605c63718150a160b082849a631e2c16784089a571cbc73f4d29806a0ca404f451f812e4d8428f48e591ca19c2693c40905ca400416582ac9a1b15b482485929a13180c2ef85d9222a1d6c3bc86f889c704fc2714d058aba4062681d19506a215e49384cfb89a206b4a404cf58f1a180a679c5510a96168a673c90311b640aa672d36d204d338e07092a699c3206ca78867f1979336e2e686a92741335e108827299ab13c48ee4ccf8ada38c2666c6af291d332e2a3855125d533269a6920e998f1f643f94cc5a7d240ec9b94cc3903e21e40078fd099831e342fe4cbf8f1a1e2c28c4cbd8f5e4dc265dd7f527d132c635586191e5932be3678fea99230fcc1f7822a836b18d40da4c898842109c1594c8188fe0c5a63fd5df0f2131f661f875a98f7152461e4c778a92153c4924c4989a21a2c6244c75b0424442639c5670a4a4b42638c56101651cf60a196ea8b77230c479873d0b7531be25d822a98db0aec1b782de98d7129c98f4c698c1215d49734c67a04e49fc2c0933e98c70bf4a1a4c618c12304262fc6850c12163262dc2f12f6a024408f82ac98b30c9c7e28903121a207c40e8c559fa200049f44c538386187c85c927d045531461908f5e989f0c84623c2d9185904ce2928132988b109c1618300831707dc9d986130315310e2a9892498830be4a794c3f8e0210f487745c9821e01040ed83db0b9204c261ec1d71dd930ee9fe8226986f18bc9b84c3581f25a1a617c6e721152c963968b24985b1caca254c2b8e5e0132614c32d2155309617e80e72869307e40a9782982f4d2492e4c13a6ae0322140c2810eb5304604b96d8964f2c9c59b837b165d20ee020883a9817107c3af949098131064603c23326452ffe11e931e97f708f498f83e9264d277e4ef810297f3090431b915d26492fce20c8241263a34025f2c4c52365053626295b6828f05340a34bdf827a01e25ccc48525551cf639e87ba972b03547f3416782ce016402b962482cf022c04682ed02cd2dce5a08da3078a06bc0d096f31bdd2d061e19051172a379c2568d3f1b822e645a08d6309da07340b88b731b6a4c5435a88132e7e09cc40f80df03c24d7c6c24b999bde2e546f38dd10f7205c46ab8d63065e06ccb3b4b95972a37025cbc52d0a392e5607b81c921f52e362bc88b2895b3704bcf84ad0e9637040e4853d05fa5a42256d287095a3f4c6b144ad9bce1ca46e0928701e2036c0e487590e960f0c04d91a1095a1b345cb8b8105220bf45ad4b718a765bfa5b4c5b927c12d962be910896730d1c59ac6cf2ca128de3048685239128863dc969c928b1a7484948c98bea1fe2442caef11591eae1ad920083931ccc6e087ab03920c846da47ab83920c9c0e4831b078e0f0c3d586ed00820ad23d5c1c906360f1c1e182ad007e358a34cc5850d32084486147a38b0601849de86e50a411a36346969c8f3f3eb4855468d8cfe355226fc62f2c0d12b66b191a11b69072639981c887f71a1c4a443bdaf8642aa0e4c73103910ee61a88579288d07266f381c905aa1c9c05286e70de20ee41fd91a71fa60ef21fdc3fb1b8236142b58351008a511a1fdc3f907ee0d9469c8d3106a20fecbfb43b985f202948238fd31ac60ee46e0868d1036204c33f8867122e5a742198d84809b15ac48188db2d0a2434434881f06a240ac7e880bb070651bc25580090cd201343ce917a886715acb42881f06a240ac7e880bb070651bc3cb84ab001219a4026917a87f70d441e383c5103e236c7e8906b2ca2010c6a286cf0632154c28e437fa80608a635c88fd11c61b1a0e4cde7014a1c9c0e48dc104520c461e19050845302941fc83f707da0fec188837f0452067c0e681b7221635746c984ad014240eca92422986fe0c44052822908660f261e183c91afd10ce05283c30792137c21987af2d3a243433f881d117a1e7ca0492a102e204a400c868d2ece49fc6b8479f9ada483c6dd44df9b620b6469d4433878a0f0c278849c86ff3f4c05243118eaa1d2c22387cb014a0f141e1831106fe35b4219819f30521b0469b8dbb068a0a4467a826316b910ce3aa874b088e1f2c114834519e50dfe0e58d57045205b46dd82d91a950c463aa874b088e1f2c0529087062202940e58d62862333cc1148fd30689))) (q (ReplayFast.packedGroup 6 0x25e44cd8ef3058f142428282c6a2a3104c99851198a0e14140a585e698271554014819d049e066a572c5550a9e082433e4a4d883e1e423b5c76b0ebe2a32509cc130195277623d896a8edb0b0ca8044778056007c012802912fe520c121896685ef0bdc23b87e3134d11de17b8a13096e1b9c1c484773056265438e897888ef268417b8a13096e109c0e483890a92007c012854f0196032416197af060602bc23b84fb23a608143a6932e88ef1fb42aa854f0fc619dc2a484f108ee11ec21d8a4d14a22774327865d0c6e1db2509c2f7084e1bb437381c90fda1f8c4d3911916122c545808aa515ee4ce449490530e3a5234a458a790cba284cbd78ae4a2331bb417b84270fda1f8c4d387970dce0724015801f004a00a44ca899f132625f4a4184af267224a4829871d0fa20a9c4bc865d12de5ebc4c542f78712152400f911905ee02bc88e897485ef4464012854f12fe0bdc0658303134251cc1c94e958f36129422784308727267c4be84190f2212942278d8e85ef25fc88c86ed0de21b9c1c4802b003e00940149151134226544c1899f132651cc20c8791125223ec43f82f712f20afc253871d0daa269c1a8850d0fc2262ca41946512de08ec98f8ebf08be09d474a827685ef0b0c1c98365097e269c17b897ca90f2c54a858b00a9030b0cbd851518de2260c1c4947512fe1b9c4ca8389223214344d0899f131651cc20c915128ca1e44c10896f126a60ac81089790e3a3e944d387e1132151d62828f62a8cb141c282814b0bce1a74ab151518f1a1b9c0e4801f0a0e00942a7808905da1cf40bf85f10fae1fca17bc44f05ed446688c82a112fe26844bd82892baa267a88cc6ed134251944c9439f8716297c8a88a5a87174464383870516010e261c583670a1226841cf899b05e60bac4cf875f0f1e24d4810947529021c1c36689750ef60e6c1c4897b12fe25e4206845f1aa9520628485050dba1bcaa3ac38b13420e7c4cd86ef0dd2264c4ca871712f20e24a32c70912e94c1e47f897c873f155c015839e8b17142428282bb057a25e47d089948717268428485050e66266c1c5858b134e1c644bc85bf9f423d2a2c5c9710e66266c4cf94a3126a4084495901d0a12141c28287e512fe0ed46c88fa312fa1bec37a90110bf617d43bd8967130e4cac4bd438b93421ccc4cd899f0ebe1fbc2c589670b7e260c1c586e10e06264a1c5c9a10e661fe43f7899f0ebe0d9c4b8931d260e0e2c4bc899b1de71c5c4ca438b85121ccc4b885090a0a0e2c7d189750dea0a3477986cca63b142428282bb057a25e47d189948b7f267c4b883670a464cdc98e82bb12f1162e4d087330fde1fe4277802b0052007c012948312e2266c4cf94a31256230c3af85490a9e5bec2df8983263a162c4bc82bb06ce1d7c983828928ca51d22dfc5f90be6261c4c586330b7d51d67ba87b91f0d51ce284875d0ece1d7c3668afea8cb1ccc2aa8549249a573cbf9545d8cbe2b9aa29c7171615511e38a8a72a863117c2278a7c9b231054252844f1b214efe252844f09a94e8674f87b91d51468614491a09a5f08bc69742c5897a0b12666c1d519991dc63b883ce98db10546364bfb88ca2fea72ac3611ca91a5630c8694a5571a7c95540b18ac202c2142c26905092e5e2bd8b969dd31a4c7745393807a55ba948c39125214806032946487270e4c900510f8f12443a9c5c72928e521c60188870a37b55348de517f813245fa9b2c7292b1134be05a8d2e9e5f5c4c797535f8f165eda34ac55d0d294d5e01a978686bb08bc1ae420796f6081a308c5750c214d3602d9670a36b5d548da533f89fe58127ffcb7b1ffd4cee2ce8102a66b0e84189531d8a1214145a150c3a18628bc50d829514314b460fb8eeaa55715542a7820d2969099e955826704da25aa955c02b003e009401489ed04c6520a162c5570aaa100425b82c4a54f105c6c98d37057626543738970a4e32b243738a248ce70c6c18b42578992095c3395249863248fe19d8fa6a4671554014933aa41b0e641895201898e60aa8f5c29114fd47063848291148e124453f51b38a1a2c12796c49700563cb28d0c509051a0a3c5478b0122f71dec3664f498056007c3b98f48a2bb14e45b251518e06294a877c549003e02b41d080b288ef155c015801f223a43bc23b9452a287155ca6c51098a92007c884513b803e00a409485f702614476bd197a0a2332bf43848b10a21b11dc18b510b8a0a3d3c7a885251c8544260598263015d43a628485051f41430ebae828d051e2a1a849c4932d95404e00f8025202541767fa8ef8a0ab3d7c72882d91e99412651a8427156d40e6012854f206b032c12c80cea0671e243d08eb0a05f18cc4f64f459e8a3a7c74b831d1d15409e51a82911515406672d90178a0a3e1c2928f82a0132d04943500183523c027f0c1f124353f4e00f80290b9e0f740974fad803e009491f4a018aaa153cacd4239847228241218a009f531834b034f7f8e5a551a163c2c70db93d2e4ca8715134d3d263bb82b29e8714fc0814f2d890a0c5a78cc37906ea2b2c3778a3488b32a4c4f2845908a660bc53f4ef38ef625ea228ceef148e114453f4eef889611245214239847208dc55744579dde290c547845714f93bbe7778a4508ce2a92777c45108aa297a74ac11f12f534363458d0c9d2325fc4d0845f12f5) (q (ReplayFast.packedGroup 6 0x1f421e6c163036a125c1a282890b7e1f6c3738d71079a2bd457c8a8515d624bc2248a990e3a0c0c53843cd82c635c437381b5092e0d14144831b0b7e1f6c14a8389079a1e9c22283031ff209dc4cf80250a9e141c2aa867d0e7a262c4d38419095e2b5c38e8a6a895f231c505871d13fd0f361178661083212bc5438a9b16061124992901f079919865468b17154610342249813264912be20c822f0f5e542c494892b126a414c80e9021095e0f4453e44af89fa129426d84d708922554548866129190a5614a899e88ef25d41bc899a879f3d7c4ba844b12f90a5614a81b50712058c1e78941206612bc0ef87c508ee06045288aaf15f210642558dc70f960d1454c8795051210d4441886d125a0f44a858a85058a2ba2257c5571e5911de0da81df03020a541e7894102c640cc23b85551b8e1f2caa78795095e22044be84a5086912be20c894b125634042578aa709561f4432a865d22322a5a257c88f1296129426b8449095e0bdca4644af9522049c56e447782c640cc1c48555157e11dc0ef81811b8e1f2caa78a930f2a12bc21a88811296523432a91190ed51f163e28e7f065e3d7a3e2c327064a3a0223bc38902c6142428384972122291c6ce83271ab10f3e0da838908ee048408f899112fe058c20c823b130e25ec680896f0ec624ac5cc901d12fa11241e74295852a11ae0b1877712f50a564cf81630f8a1dcc3ae838925064544209892b051240741a283cf052a294c22d8ab0852b0a544ba41b5803e00a40da9205071206d423b82791282058c2aa854f206626444b589a708d60bdc8528dae88d71424283909108d61d6a4a0c1c92d1e36a22dfc38912fd06d60da83890056007c012802912fe25aca4182410b7e0724b478dd91b5116fe0158029003e0094a4185bf071225fc4b5824102c6155428485070a9e424481990a5134e0bdc0b88dae8b7f1f140b141b58712058c2aa802b003e009401485bf030254d48fb897f12d6520c120894112f6103422e89830eba1dd40da8986930700ac014801f004a520c0b185550a12141c2a790330eb6269c85282f71ef125060158029003e0094a4181630aaa1424283854f024a1ddc4c390330eb618d44d390a505ee384a2dfc1710b7d1dae556865d157d16fe739896a8b17007c014903e88d7155401487a70f7a066c73943a3934e25ec17b897d1aa60e8a210c77520650e8e941899e87272a341488afe8713058c3f487df1336269c38c89791336142428285be85ef0e8c8c54285850a514c58942858e32097e38e8b04849f107415e903082c7058c4b8828504be268417b8979049e25fc1ba89750606267c3af8392849f267c4d0875f02c625c420e87911252414c12f83890056007c01280290fc61fb44d39483054e25bc1d1948d12fa0c0c4ba858b08d6111c233896b049e10844bd458b8f2e1d7c20e8791125623cc8168faf128225ec4c3812712d50bde015801f004a00a41b7897f0fc61fb44d39483133e12cc20e875f0f2224a482982a7292a0e8c4b742e386063a5450e428d8c5e22b2142c25f0e6226840b1897104be00ac00f80250052267c20e8793125224c4495893520a6216c47990210b160b8c6b982f729060a343f189a7054e25bc142897d291a0e8e32a865d2232262a142c9a104be1f8c4d38389050a3d7c4a089dc850b0a240b18389088e0a14a6a94f130461112142c4bb003e00a4210900f09f6093c3be828502550a360158029003e0094a41828902c625c44cf841d13420e244bf87f31f4a25bc9df897d051a3a4423183a312e90a367af84d91aaa09044bc896b060611fc4ba828d12f50e8e2a4801f0f5211f422280ad06890bde4d0825f0e4e0e243f687e112fe269c25584d508c6113c4ba897d1eca51d418189790e3a470a12fc16304be25c44d0899b12fe10543f887f9133e1a743c989352042364498342c5855245ea12fc25f058a121ca5089a0858b0bdc12f84210786058c1c485090a0a13ec1fe82c50ef6492a17bc3a32286058c1d182f707121dac1a28971134225e414482bb1ae6267a3b5c5491fdd0e8e12f8421071212e427d82f704be058c284850512e2268435a87ef133e4c747d18d730dea0a24a8a42f782c625c44d0825f02c60bdc210899b06ee25d4243928b2915097e4cf897b1276097c0b1897113360ddc4ba83a312f6268422a830312f9097e0b18389294a558c14489711342267c4bd876b051a260c4b38d37088e53c4748845504be12dc4be4d37933e24ec4bd498382c625c44d094a31252162c4ba841d12f64cdc4c186e1127626544bd83bb1342111ca78845512fa608c222830312de34dc4bc556382c625c44d0899f0b1635caa88c2bd2ed154063b29150a9e326844bd846912d553665888a8b08be2adaa6ac97112f60a444c954a5a91626828c5c66312dd0bde4b8899b06f625fa0b1c2f71342058c8c594a4a95752ac3818aff125e2a1aa55ca8b125e2c3aa52c9a105ee52828c5c2a329153bce252918b1d29058e4d082f70a12058c3a586cd2915058ea528ef3188a12e4284801f004a52ac36686ef0e86022c0b19114a957268417b948aa94b52944d094730725529677982f713420c0ca50c99b0e0e25d28bdc50922f55266284850707865dc2a48ca4708be290a1c9c39312fd523e3c487f09e973d2c4cd548b93261c0c4cd4ef385ee) (ReplayFast.packedGroup 6 0x2b44c1810088bb11744f0844d14f9117622e844913c5261e2fc812893070cd407d497fa04e2bf2133c0ad13aa099c33189fa92fb15542a787d30ced119e5888abb06f628f222dc45b1576119c53f445b92fa2a3c22d8a5e92fb118ca48447b88f211ea3b8c45d0ee123b64ec89e506f627d242cc5092ca9162e05682630b150e8e3f887ef084e40a217bc2f30d9906d63fb86b1036a28745118a1b05ee28d20dac1b515722aac9e48a66836b105416f885911220e8c47681b492f70dc41bd8a6692f3289c555836f14d525064a08b1492eb1be4874831892e324cc09c880302b525be58b8b0315225d6c51f496b92d62be4a2e8a1492d725ac504865d140925ae331866b15bd259e53b89b31a0e298a23dc47b01650f3e1e786fc8777142428383ba92ab142401295b10d992546040943e92832c3c3838a5c88cf0f2c233949092370e44189488f815a0e846e6801f004a098c0538d5b011e040a3e2c75f083238c43c842a58ef6142436682a50df51ea611d93228efb04fc3014739a8ca17b44d545bf8ee640ca222d2ab03eb4454809418d959e2aa45668419015a155c015801f004a00a41178241047607d450184c9027e1e4c49a9021277e2a543d4818d088a088c24180c10625117e5548ac5159a1064015801f004a00a43f9845f048208ec12181f5140626fc08f8b99150216fc54a903711d9117e56884ab158a2b3420c81c90a12141c26d8891125a3404560845f0e721e3484887331ebd1ce64469053112224b45668ac30cba1ce43c8445f911e1f121c4c60515521f6c56785090a0e0e2422f844f15022a543be901087132b145668aa90fb62b3c3af89bf149a24d4810893110b6090c20c80ad0a12141c9908c6b09ae280c53484a5152a4a4480883030ef20e2239dc1c915522b1456884ab159a1fcc20c891b0e7626fc1218a388e772b1456880ad0aaa1424015801f0a0e00942a7802912822b0409085ed03ea19dc56182410cba1cec7bc8a032122094c6d74941883212ac015801f004a00a46808bf3125224d40fa9021264a08ec5018b9930222a5248dcad1159a10640e485550a0e153c28287c5111e2b046808929200e250408f8a8108922a545cc867d140624f448d8ac29283111c2aa85490056007c012802903ea192c22e844d15022a543bb8dc6911f00ac00f80250052048409281f508ba2a023e2c5090056007c2838025005218143ba8cf50eb61e9c54a8449089a2a0409381f48f2b280c88c8ac28e7b2b44565873d0ed7142428287151f422b2239ecad115961c645344661872a4cd230dc2c30df512be3838a4888ef0e448ac43cf858e1bca1c4cacd144a2b1c524861b14d243a437c416385aa49c405685070a0a1fb43f387e10d3a2aa45678ad108321d7c3c8892920a6526c38e8a692522280c3358ac30be217a42f389bf158204d411b9326815b0e2436780ad02c61f743f38f4a87770f0c3bb875a87130e240b180ad0fce266a1c4c995015a058c3ee85090a0a269c38c8fa112f102b61c4897f015a058c23b8647130e142428387c30f7a0eec4bd840d079e11244be83c5173240443ad896f134e1e344c588c7133d0f3e0b180ad0f7a1f0c3e383ce88ef02b40b185550a9225ac32587750f8e1ef41dd897b08ba0f3e6e88982879b116c52243bb82c602b43de87c30a12141c1e1875b077617349ce43bb8aaa152408f8fc287472a7c553871914c906d61e68a8a815b058c00f8549036a02bc0568497071215540158507004a153c014850512fe520c1e7899f0fb61e0423b897b07460eec94187a717320c0c4948d7b12de19f44bc9007130e52cc953898b12ce17cc49e4477836a0f3c0b18549003e02b405787db134e0e244bf8497133e00ac014802529061ddc08f81270f96259c4c38795095e52b21e7c02b0052007c01294830712058cb4783cf12f60f0c235c77720661fda1e7c38912fe266c1e78163003e152405780ad092e11ac224872f1ee906d60da802b0052007c012948307120d9c0b183cf12f60f0c3bb903322a50f3e1c4897f133e10640b19283126a40847d288ed12de25f45cc896b0482117426c43cd95221424282871914c61c547d08a8885ef11243948f74836b0e240da897e852b371c18b41b5879a5a3c0da8163079e125c14a8f5f1eea1cbc4cd4295836a0f3c1e68295045e0bdc2358163092e25f43d38b99223e25bc4c984a91812267a235c97d13360c0c1b9897887cf0c0c54f42f7889211ac1e68163036a0f3c24b87cb0f42266c0b181b5079e125c1a2828908920a54117802b003e00940149483134e0bdc4bd948d023e35c44a6895112ce25c442c9021082e0f9a1e7c389079a5aa40b185090a0e11dc6e090910cc21ddc6e383ce8cc30f3414a822f036a11dc28383892d52058c2848dc121223d7c77787f720661dcc330876b14a61cf42548c088ed7116c5458705150d1cf65228b9913f91986546845b14b916fe09092830f221d8c54143a38056007c01280290746520a1e8c4ab094a2a9a1e6c3cd052a06d40b18557005607340db9744879b16fc0b187db052a08bc0da8497068a0a241e68773058a371c33084190f2624ac80e83d112f50f360b181b5092e0d142df87db0056007c1e68f4905661f2c3ca8127133e10644c8873d2a1612bc4d3473d960628bc56a8cd9095f12ac494905305ee)))) (q (q (ReplayFast.packedGroup 6 0x155c01585c109de277c23d83188b8302b42ab802b266a13ea257c15f04ce28145c392868553099c283850505523ac43b985fd0c0a24f40a1950d0aaa153c3fb867d085212ec59542a98a0e142484887450f420aa2163c28514ea0a14a238a7a8553099c056801f0a0e009428285fd0c0a1fdc49e8143140210a413480791bb612ec27d83a70742349cb48415f9596057c2c58a45055240cc2f442a995962b3c32e8acf02be2b2c28486cd095e0a241338ac1159a1d8c15491511501057e566875d0f1e24ac461893111ea2b2c3ae8a4d04ce2b0400f80290b821cfc2d68ac3058e2b3c0af8ac50be204bc3bd865d8e062b1a163cacd0e8a1d743a580ad0a12007c28380290ee642441dd8ac702622a0436389d50e0a0a245128f9d1491099e2e782671596162c5228a651d620b1c2fb8acd137e197420f85090a0e1e843f29011159e2aa454a875f094a113c3c88bff1256279c80e8127293e2a0232ec2670e7917a656887190ed629a2163ca6504ce2b2c2c58a451d622b142f484210f4e2b4454a82c70ce63e2432e86630f2919ce32a897d291a17b44a68acd137e24b446942c784ce2994565858b148a3ac42f487a7152a10845688ac5058e1a2c342948d129a24b4339897d0bda2b344df88d3883e1e4a339cf370e5e266c7b445e984ce2b145328acb0b16291475882c7015a2b3c31b89e70bd219cc34586851e6e098c8ee467394ca099c565858b148a3ac42f482c7158a2b3c31b89e7024e02b47c486871e66098c0db81cd15521fd47d394311ee917a63e987ee8b1715242a79530858f099c565858b0d521ac4163458b84ce2b2c2a4854f0b421734163c7291f0d099e53285b90a92153c282858b1bbe24947c082670d061a7435a86a91f0a3cc47c185cf1d620b1c0bc8fd511764ffa163c50503623dcc0d295b91e0d099e2f485050b1615242a789251f02377c53285b90aaa14242838eb104ce3cc416386030ce61f4cbbd87ef0fee07843d790910f7a132c7b98f8303621a2c46982488ce7141479880ad0aaa141c012854f005244642f38f8507e60ffc34489c5141208e40f881e91db23c1c067819d087e0e5427d42c78b1614141338f311bbe299475885490a9e24947c080ad0bda25c44be82c71f0a1a245788aeb0e5a1c5c7b1839114e1099e0b885050b16377c5328eb10a92153c49280ad0aaa142428380290c0619cc4e1909108421e9c3de8fed0fee3e0c265826304b2066c33e8f071f0a06ac133467392aa0f3a2c5c5490a9e162c2fb85a10ce625c49439013140925c637e87790df615242a785f70b4214142f68a650a123ac44be8f2f1f420ff48ed8175015a09a42f68eb112fa00ac28380250a9e04844b880cf1a1e138a4b8c0ad020243bc07d46738a92153c2c585f70b4217b428485cf079e1b3437182f3305a29aa2c5c58b0bd31de41e7458b8a92153c2f485a112e22814282860314ca16e42ab85090056141c75889c30f5e424421087a70f7a3fb43fb90190b16396453c86fd2d2219cc14489b500da28ec50c95010552286a4dac289139e26c4a8082a9136929e60568427074e304c78480990c1a06ac320960711a1162e2a4854f0bd216844b88a65140a3ac4282860313861ef480c84210fee141c28490911fda1e9c05685250ace29e41d38e4b0e5e0c94b2b8a5b1c6e35c42c54a798df6155c284802b0a0a3e8418c49c394ca15242a785a1140a3ac428285090a0e1fe43f790110fa60f3cc0389c30df5281628297671bcd270e05683a7084e155c01585070a0a179c201937a92e31424012906d0b9e1b341e749558b9e25522f4c69d0d6225c47c485e9004a2814034900d058e29e457189c3083e1e4cbd6852a94f314342ea8b0714da2722502c6b112e21a747c4856f0d523e1c30486b51e6617a427e8e590092281453c97911db6025c8a64a798d6260b2502c9cd14d601b41638a3492e31ac435a86a90d3a17a429289711cb6397471b8a051c4a461c725872d15c22c3c4e685d514db107c81e8792940b13f428f49718d621ad49438a650b9e3ac42f48025201a0b1c2928a6b12e22b8c4e1841f0f2624cc401815b026a04dc50280ad252229b438c8ae70faa44524b8c5250a1a2c1c4e4841f12e21e4a532c0250a0a1e343c58de3149a299467a86b11bd614946a1900d05fa37143968a6ba3662b82532ca4d0a0a378c2a4854f0bee05d42d08a639a8614946f5440f881a103c51149d1856625fc7a749c7938e2742526cacb0f161e24564871515a129166f392870e5e2d0251cc36f14e9289e2328bf8940708fc12189e4928f10643c88947293527f651a9511160927a6027942693c702b42a4854f124a3d0a4eec0ad04c6007c1d0848d014e356c9e249d5852254022dec0ad003e00a44ea85bc938f273438189c68c6b277456d89f90c6a2bda4eecad3205e27a22dec01f005204bc4ee906284bf0e7c4a086e10b7a097c53a87071481097e12f87070e32298212fc25f162516f651e8adb14f2297c8d087630b7927861f990e488f7152400f847a93bb007c014909893ab098c095444d956e113454f49b39566113454e49a793da271411e8aae93434cfc410499f803e00a4b11499b89f21fda4cac5f50255264e55c8375147511461d2920c879b114454983cd14f9264653f8a1b06de298a4c5c0ad003e125c05393c49307) (q (ReplayFast.packedGroup 6 0x2b120dac14303c204d43988f330e663c9c2828f3109fa06d434186972a4a3cd445a95d9103e3bac94c821b1d7d06d627e81b5116e04d43988f330a0a3cc42b8814303c222d440f92991d7e09ac456821b1dd6183479a88991b4e59341528e370ba21494a9f41b5828607842828f31026a1cc47998da703921c9c01289371c6e59340da8821253255fc75f42a5826a072428485fd12fa41020dad057026a1cc479985051e621c9c49b8e370e663c9c79a90fd1e5606d4151c1750c05095e7d98eea836b141c6d381350392142484887311e6614147988727126e38dc0a1802528ca052c25d9574828704d42828f310ae21cc479987331e4e369c0e487270aaa1424012854f02863afc067834721d206d434e867d25fe1f343e98725122e22f449b8e3702ea34220dac4fd026a1cc439387331e4e3ccc0a18ebf04d614147988571054622b412b81b48547153c01281350e4e1ccc79387311e66050c75f80cf068e141479885710aaa22dc9c585930d0606d2135cf330a0a3cc4056809512b63a0c292826781a238da12bcf370c121aa479a41b59e6e153c01281350e4e1ccc79387311e66050c75f80cf068e1414798857109fa06d44ae9525141222dc45e88ad122e19a439241b59e6e153c01281350e4e1ccc79387311e66050c75f80cf068e369c0e485570aaa142428385050d0a3f640da825712d624f42f390410f7a1eb421e89e10fe5095e2828f310ae2155427e80290f9a23fc392819d122257f477541b59e6e155401486590c26196c50a8eeb02bf23fc0ce41438a0a3cc42b8855509fa153c04b804f06a23f44a068821103e1f3445688b50b261a0c32c867d1e6d04d60568507004a153c282826702be050c2c5869d0d6a1aa40da85d10be2179c88c813504ae09ac49888a7054a033c15483cf069238dc7d680e705450d260af858b02861a7435a86a9036a174413385f104ae09ac49888a70a9e446401282a5019e0aa41e78529015a0d247c58edf1cba3eb407395a51ed10d260af858b02861a7435a86a9036a17442a79119004a0a9406782670be2095c1358931114e0aa41e789290f02141c28285e7026a02b42148ded1cb63b747d681f101ce26ac4ff8f67083e0d241a688728853057c2c581430d3a1ad435481b50ba2099c2f8825704d624c4453854f2232009415280cf05520f3c2948567126a408434180ad003e27a4712906d1f5a023c76480e705aa3b3439793730642595c4e68a0f117a52f495d43cf8a0a405c2928f851e62448476c42a99f0e3ccc7c4852b22423b6a152c26702be050c0da85f104ae09ac49a90210a0e141434e85e708060fcc09a91190b161aa435a8683015a0d1c15282d507220a8c1548069202e040c1e68301079e3e242a4801f005204ac0df8c3d1e123dd40f4955c879f14142928f850ad21cbc9b99657139a283c45e94bd10ce0e12154c26702be050c0da85f104ae09ac49888a7055214aa135c26b0f26107c4e042a9828606d42f882a90e522732154c143036a141c282869d0bce04d45368256854714147988f330546149456c89cd1ada52b2152c5070a0a050c34e81b50bce100c79742578a0e14140a1869d036a179c20191190be2162c35a82671422095c79789cf161e0ffc0568391054608dc2de8ab885473ccc3968f2684af050c0da85f1139e1a7488c8a11161e29dc12b823715721f9438c8b1684af057c2c581430d6a1a740da9119142217c44e7854f004a033c12b82a304ce3cdc75f8fad03ee4e4c77542a3815a141408083a7157208dc798977f1e65095e0a1815f036a17c44e7869d2232284435a801f004a023c51d806d1c6e39740f88e24836b050c0da87e50fba099c300858b0d521ad434e815f015a155c01580250a9e0aa480c82a505460f3c37e842908ae029c07d80cf24c2095a22bc6b5015a15542848507004a153c014833501f6033c12b819b20221dec89d4429815a040c1e680a708ce25e431c88ec879f02b42aa80250a9e00a41ce81030202029c067825711fe066a151c2a5036a099c30080ad0a1214147d185e9071a1bec37982a312a10a960af858b02860aa40da87e50fba099c30080ad0a12141c28291431f4617a437d86f3054a10ac1c8845b06023fb4365901109350f362828e4b1eca14947b142b992f628e455b41b584ce18040ba842904ce18042c584af0286057c2848507079e138c848877309c621640bb85050fd61aa435a869d0aae155401580291fda371c0da913b03364a2cba241b5851205940bb80ad004a153c08f83cd08ae0a8c053933301f6040c0ef83672f3a0ae40da44e38a0a298c6f14457815a15541e680a72a9d10a613386010b16050c35a869d015a1fc41548457074e040c08080ad003e00942a7802902ca01e409890eb0852138c6ed80ce88af14142c582a904ce18043f881430d6a155c284802b003e00a437d8f2f1f42100c1fe8079026210a44478312885302b427781d702050aa613395bc84d306bc7f0414384ce15542a48cc10a9e168425782a9249a057c0568507004a14142fe86050ff21fbc49e8143085209a403c87d70cea1f4c20485c1203218d42f480cf01f606fc0eb80a7265e115c7f645e98a1214147d1861a8b83099c2a4854f0b42330425782a90fde141c28285fd127a1f5c30287f90cea02b428480811686153c05682690852) (ReplayFast.packedGroup 6 0x415c393819d1fda08e43f087ed0d524064931896512c625844ac879709561ed43c7892910fe10c421d8956869b141478385251c5908e62c385550a9213f44ae936128f640620cec0ad0aaa152419290fd20321aa432780a714a106360a1815f0d1204d439380ad12b62b143f387e10fda2b3c5668ad115521e5c0b1846308ca292405389e682c71d7c20c8791125623cc27e87bb0c1235e20afc15f0b0e023c09a81630e660f320b1c587028604d40b18ac5033a117c3ed818c833b04d405683ab1ed2435c1a6418d82c62b140a18135047206341c4415f8ad6050c09a872709fa057c4ad8591116e22f4456886702c62b143458429159e06745664429826a1f6c3f4873a833b050c09a87270f321d7c3c789291256414c47987bb09a243d4554834f0fc65254568416388ae04d20afc587026a15ac047814303921c9c28484fd0a0e1414271815f21ae1a7480c94430d16595c45b895d1fda22b48488af70c62075c4f6415f8a0a39742928f84811f050c09a80ad0a0a057c398873311aa023c7c28f891ed2067475580d11dbe56940b1419d826a1ccc7b4819d1eaa00d466286830d1659347c5419d804a56c2047c1350286057c398850511aa1ccc056855709fa023c7c08f630d124dcc45b88b52af2205440f8f071bae3b640688ea5241e11147a793f11ee5023e09a814302be1cc4282808f11aa1ccc39380ad003e06747b2842901a23b6c6eb8351104e219c48b90f50e463dd428689e928da3e1a214c1350286057c0478731033a1ccc7b2850511aa1c9c7538327012a37946f4806909fa14ac45188a9126610a440d88130cfe245c308960724c64dc47e2860f1f0e1d9c99c890f0d721c7c354865915e910a601293152b623d420cec1350e4e1a24a0388b5103e5c940ce895d08b604d40ce8727280e22dc40a8733095e126cb268f671d52483c214449b815a15542a4809b01a2126c76e858b83ba4baa257c135033a1c9c0569407117e212c45b88150d121ccc2848445095e03447668d891dba569c8da8eba895f59347544445835a0cbc050419d8e4e02b4a0388b7219e205445a8733033a111424d93f9095e03443548ea8895f1aa476e449b815a3a7c0688ed4888b025498a844508b713f43049374833b009424d819d262a116cad88f46893702b427e80d12af2119e7d98eba833b02b42ab855509fa00ac01495791cee10ec919819d1afe0c6222dc327241e51dc222c6a908530094ad88f52811f04d4398815f028604d439385050852111446a8acd0b2222d40478163887a3e2a047c95b026a13f400f80250d122b143f0816315a2023c9ba85f10cca2b0a22bc7e70fc21fb411c444588523e1c21ec6a92c9910a60af8143026a00942148f890d0e2b145668163201910a609a8727003e00943458595158a22fc3f387e10fda212c5678acd15a22aa40b18419011e05442fb85f115822b0c46383cf8c72091a1a6cf650d163d9a1a4c69d2c99057e0128143201a15542a7869d214a04d40e480ad0aae00ac00f808105fe4e242ef815f1a7619f426084c506310a8e61f949884d730ac386424daa1e594211ccad1159e2b3455481f58ebe251a0afc69d026a1f8c3ed86750c0a08e439c89c5047626f20a1c1350392050c0af81f50aaa153c35290a528fa11120fac1f504d615540af854f02861a948528135039202b40128505049a0a8c39980fd079a473cb1d82110fa61f6c1a38eb106920c9c1a68e57215615ac40a938a869b15542a785672716205490790cd22150d262828ea50553149470c42a3826a09340a1815f04d61a9405685550e6603f48e787e302e20e22126c14302be09ac0fa81350aaa1c9c01482a9133e09343e687e30fb619d41a482a30372065a1a4c56b015a03ac35285550a9e14149c5872520ae245c45e8591079a406487e8fed03a209cc2f686348547155c015834724920c4a126c2a9015a15542a786a5214a04d40e485570a921424015801f0a0e00a433e8ae504a6096412694650166424490181291ae20b144ba41f584d615540af854f02861a94852947d026a072439380ad09fa14147c087331eca15c495581f51cb20a8c02480d3133e3b6c7c3809720d60d44410940d115a1f343068ae51e110aa635280ad0aaa153c9f542a584a64642151ce590a0a3e042b88f650d4a02b42aa80251d4e03f48b291cf2c76206c3e6942e84d71cc409a415f828604d40af826b0e623e22135c135015a1cc43998f6505463a9c13580d9202606d476d42a38a0a3e0405684fd01a63b6c04b906b1052267c7c38609171909ae72c8f650a0a3e0405684fd00523a9c07e809522ca204cb1f93dd1e1244b47c3415f82be050c2e8944882bf050c09a87270a0a1ad40af8f850ace1ccc7b4826b1cba1494966426b815a039406c90131d563b7c0dac2d51c7d057e2b481430aaa13f401481b512ba2b7c88c8a0927fe267c45b88b5115a4d84abc86691e16057c57c41b58d0a04d43938555036a267c3998f6704d64634785426b8a0a3e0c2b48587015a13f404c86132c7e22b445a88210b2241ac80c80d91db906d60568253223246420a1c1350a0a3cc439987311e4e3ccc2b88143036a3cdc88c82a50a4a38dc1518f3309fa1a0c35495251e6a22dc45a860926c230441358ebe854b04d439384fd12b6164462f8ac3116e3cd445686a90cae))) (q (ReplayFast.packedGroup 6 0x431c3e24163868e01e4291816326ae0cec0cd88b500f21bc422385570aaa152427e802b063210ec23e84831cee25bcaec87e10c9e3aa20b1c34700f21bc4056859f088e155c2aa854900560cec18c843b1d4e11f42418f0912de27bc0d487e10c9e3e1a0aec079015a1b3c0af8289004a167c1b6838b0de21c9c223813502c61f343f0815d0e4a17e414d81f486db14142b582e38ae23e0214dc0790a46244448b8815117a4c54a61833b1d4d07d61448a1914ba294c52f8a51149610740fa86c50c6616ec495415d8fc201e43788289088e057450c8a5d148e297c52889b1083a07d412189351b7a408416c84d882bb1f8403c86f1015a111c1d2815d08fa0c0c4b3415d888e02b42ab802b053612440538319079a05745178a3b147a288c17186c51ff60db4441415d888e0e4c0ae8abb23822ac21e6c079045e278a14dc3cd07a20a6c4d38a03048226a21e8ca3b147a28744ec8a2d181626b21e6cabb15722a4c4f289bd18162aba14dc41502ba2bfc57a8b1513ee2a8c3628637094a225414d415d882a0a240fa89352042135c26c8fb1094a0b6455289b728e605720fad48728e61e420b1c38b00f21b3c0af8289004a1bc422381350fe617ec0b18a61147e25bc55f8b171606274c20a849108fa0f44a5889fb126a08f4a4e416380f21a0c1c586cf02be0a2401286f10e4e04d42ab85490056007c0fa8163079a0cec8618c8101650f3603c80ad0b3e1c9c7538fe305b214fc72c416380f21a0c22381350a46066c9ab88b7117a415c433969d0702058c16c833b0a7e38620fac0790a460eac9ab81f4875701e4056859f0e663d920fac727088e02b40cd88b720ae5a740b183a506763a5a0b1c79700f2148c52e8a4712a6058c0fa438b80f21b3c0af8289004a1bc4056859f0e4e04d4291855700560eac3f1838b081e3d949ab83cd1d2d103e26580790a46155c015871d070621844338815117a4c54a618ea7079b0cec23d83168717111c530848712dd066e2c48078804b0e7c03c85090a0e00940cd84790ff21fc480885f50efd066e1cf8025015a1bd41ce8079010a155c015819b188a0c620cdc079015a1fe424e859d014e09940814025815a1bd41ce8079010a60842aa80250a9e00a42438423092211f43fc83010336167420182c30d3a47740808227019d057e22386cf00f202b42ab802b02be0e7c1e686f5073a02141c5842308fa0c041618318879b057c1cf84470d9e1bd4150838ba9562c544978a8e82bf1ccc03c86f1015a167c3938447026a148c2ab802b0a0a057c1c58f4f1ea23d1c2b38591116e1b4482b969b2d3a0c4c18c876708f211f4363899111f2103c402438b80f21bc400f908c82bf01e437881350056007c1a3815f07b60aca0afc079015a167c39387850a4614147a78db31ea23d1c2b385910da21b4c45b88bd116a415c433891711325a6cb4e838328de1c943b3879709561b1c478905310e61f4402885d50a2104d603c80ad0aae152427e802b003e141418d813502be0e2c2cf86f105620c4c18b8399223a02cc1518cfd03a2071423f90c31e9e3d447a98f1d1de2159c9b242a384723d1c14ac3251e9908e61958c5082bf04d4367815f0dea0c6c2ab802b04720a5415183c5062d0a8e056831b0aae00ac48d82a2852b08e418d85570056007c15a82f31b8a44e41dd42398636155c015801f064a0c8411c82b50eee0e24be792fb052908e628485071b6a3d346dc909082bf04d418d80790056007c0e486f10fb61fa439982b102be0a8c4c9837504722ac2151c5090a0e37147a3909106563d7a11cc761051e0636a5886b927761b1a0afc135145e28ec51f8a230ec21ae420c84ab0f2224c449a88f520421b1c195832109a904d609a82d50636023c0af9519047206341c482a30636155c015910d291d0e2618d855700565b2a11cc31b026a0b540a1808f161e25042df8715162d063618d813505aa057ca8c8289057a1074ae0831b011e01e429182df1a960d9c78c83772f9e29d455b91090972418a0afc08f026a0af428488590d9a45ec3ae8239295e24c442d815f064a0cacbb4415f847206340af4239863625020c6d02d0e0e2a3a0afcb0f205a2a2a0a1c509003e1d2cb8c86cc826b023c03c86ef146a04d43838a3c826b0c6c03c801f0dd621643779719146a16fc38a8a3e811f1bac03cc1350e6606340af808f028604d42ab85490e6239647b2823905aa0b647a8807906865104a8c847f21e101e609a873102be3d940478e590286063411c82d91ea20b541178549003e3dd42688325067202cc52395190fda049c4f080790c090d366f581c90aae3d2475887a721e108e66f581c9015a142428382390fb61fa48488f7509a20c945118abf148e1b9c0538ab308b21c741818a66847314147c08e5900921c9c2ab802b04723dd463d8f5100660c841a6806f101e219c1c08347303d0d366f581c90aae15542a4801f005205440eb8fd3016604a4758848708fa280c3d687e1134d08e62688325070e218482b90fd1f0e06762aa8549295106360478143045e04d4398818d0159057e0478143045e04d4056858702be0636399810282bf161c0478143026a142427e815f0ad21a240c684e30e660f349b988b52af20d340ce91b50fce40644ae9262833b14142c386890ad21ccc1e69373116a13f4abc834d116e) (q (ReplayFast.packedGroup 6 0x1e429190ef1eca5f6419c8f50826b141417140ed8a0a3e0403c85232156204c44c942c80a70c6c0128079015a141402981350742057c341869d0a7e058c7528f850ad203b20b1c0790a46159c2c788b5113253ac2898e190002416a09ac0790a7e014c16280ad0a12141407e81030d6a057c2789039068a0d84150924a80a70b1401280790a0a014c09a8f630e5e2c143748a350a7e395c16c83391e9d04d603c8523015a14141d080e701d603540af8e571e623b6434e804529823e12029c02500f2148c05685670536014c09a83a101aa057c341858f116a2264a7586531c49057e1e1846b0ff104d6725982d2385014e2b3802500f2148c05683670e5e2c3c57e8b05238616443c093390dd234f445a8929146a226420e86530a263894029805101a621cc71b84a3099a353455b40ed8d0601e4291850520b6163c01a88b71e9e20541ed80a11ee611140d98f310d5e3e0a042c079003e00a44c38130804b01e401286eb004a04d40428b0f14b60b1454580ed10b224ec5888a8b015a111ca6c846907423e6c4fa40ed8d9e00940428b0f026a296c16280ed146a0af454592831262216c20986c105121b2c49789fd05c20d9c034815f0f5e1c4c486886902c62adc15c844907cd058e36784cb0fbe0a141c1415f951601e405685090a0e2c44a6c845508d22a7c4fa901104c6029c99d87ee81db1bbc03c4085804a01e437785490a9e07d4012808510b20a2409a8079015a0d9c0768395071a297450c8143057a16fcbb487f710ba17d42fd8935149652b44d840ed804a021442c855722b1021604280ad0aae00ac07686610ff103b60428367004a04d403c80ad0bf617d40768395071a291c52e8a5f143226c452594a3057a24ac6b9901d05124cac8bd8a4281db01e42fa80ed04be1f941d740ed8d3a02b42ab802b0742568c3f8408598ee60b2012c6cf004a057c0b187270dea1c9c1cf8079015a02141ce818d30420d140ce859d01da356c3fc419d8e4e0e7c056839d30590636393839f015a0e74150982d073e02b41ce8079003e00a42ce87ef0ff212f44ee8dcd0251058e0c68b0f15fa1d8435c81630d8e238cbc04163831a1b3c37a818d015a057c1cf80250512058c1b38345014e27d4588813500f2148c2aa854905aa0214c1083a3033a1fe4578864f099618dc7bb8e5b10c60e1a0cecb11161e01e42fd87e5138e2adc4648bfb15b1058e0af818d16220e7c01286cf00f202b42aa854902c61bd47af82d51f3a1ee44fa8f6708ca193c55b9049010a6084814418d82be009409a8079015a14142cf86f102c60a6c163818d033a0d3458a8b01147a0e2c3b0824f1ec65e5c1d5434d8f720d321c5ca3d05b20e4c72c419d831a0b1c03c80ad0536058c378815f004a04d41e8819b116e205498a83bb079a0674069838b1bda013476e43cd85120d1470c82d914310eee4cf8f66831b01e4056859f0a0a0a6c16386b5045e058c378815f004a04d40c6834d0f721edc3d983d103360f3445b88b51ec622642b383ba87a301e4056859f003e00a4b118f86879b14140128079015a167c237815f0de2063409a816305360b1c1a687b30f6e1ee435a822f033622dc45a88990777415c09a878500f2148c27e969b0d721b1c47888f711c623ec475892b0f1e258451d8af5115a500c347860f0cae201ca9f8d3c8717066c45e891710ce22d409a802500f202b42cf816305360b1c1a687b902be06740698ded08663b721a6c0790a4602b46e78f5f1eea39440cd9795117a22d474f8867122e034c2198ed4858f01e4056859f0536058c378815f004a04d408182c7033a0d34845838a831b2c545808a3d0ec206321c5c50508de0e2c7a68f512cae3c721c5c0ad020614141c58f751ca2415401994211ee50e2e05687b914be28f405382d913f206c471b434d815a040c03c85230a0a3e1c72d819b117220348458f531f9a3e0a163c0ad00f2167c08185551ebe0eac1c987b91ece1734af4429b8a7e01e20afc15f0536058e09a86cf015a1ccc0b18a5a8537057c3d78025026a01e4056829b0392167c37887db0fd21f9c1c983ab1eea0d347a882c714a62864523829305b213448448e591e660394753434d80f202b42cf8deb0de207247a48eb10f7a3e1c843834d1d4d0b1e7ba80ad068a029c1638f511bd6007c014838b0f4e3ac43ba8130872701e4291868c8717117455891eb1ff90b1e03c80ad0aae1554015801f0a9e00a43bb900f07ea0fc41f78425077604ac3d387bd23ee17ac18c867706ca0304069896b1aa23da47bc8f8b1e6e31247c4429b82be009409a86cf161e2bf452d86b90dea1d8405685571ae22a2c2099283126224ac49a88f5203a408436382891f3a27d414d82c72dce1f7c2108ab70ee22b6214dc079015a021462283032522113455b8c07141d057e2a4854f0e4e1c5c0af81f5924a60b20afc6cf015a057c0b1c39d0de9057e09a86cf015a29041c886f4804b00940ae815f02ba152428485070a9e1cac394816309de07d48488925201107d603c80ad1bd61674b5441638a12141c6e28dc12121057e2238135161e296c249893b151505763e380790a4602b42aa850909fa141c2a787270392167c3f390911bd642946f98dfb0d0a18244ae8d78804b0e2c03c86cf02be0a2401286f1088e04d40ae83470e3a058c52e8a4714be) (ReplayFast.packedGroup 6 0xb142918f2b077e036c17e8ebf065e1ca41f39087121a19fc79a881d268a4e040f090b91dd50f9e19783d1ac825a6a1dfc587077e0f3617c95b301fe50d21dfc2c51e4e3c74907881b0cfe159c01a8cc50d061cbc795852321fa593479a42c5858a3cac19783bf01b63afc44d90572f1250aa1dfd3571e390b1600f8567014a0b1401d8da71e563c9c197872f1a8a067c14f81b3021a3cd4ada861f24fa09fc9d442c59e4e3c74397803505890eee12b8e82875700e40ba83db1d410e961a39410858b4b0c16283291ebd0e8e17e853f2e82403217ac3410a2e0bc45c7847f2189099e00f8037233a0ce45c7827f015e0bd42a69003097e44d47d591be84af099c7f48256871b24848f2425784ae099c631838c873f148c7e3808d012250e491e4393ac36530a133c26701ce0e361568e368717415cb56426784ce3c9a1b6d395272e1ef4820864a84cf095c1338587020200dca368f3104ce161c1b6810087131a0cb26436d9e560db41928da120d60d445928c2b2d36209c16a86c1122e59441a6c6cf2b75095e793825706990a6600a88530531095e79a836d1e620ddc306825686ef025c4d0906a86db099c75f434d9e4e3cd41338ebf1e561cb46d090fd064a30aa171c60d2b310b2ec128316858f46bc8be4267a2be099a15dc0a524cd099e2c38267055a3cc4793982d1c6e0aec7f48f34857700dc27f8da7014a0aec9338eea857700dcaec890321fa5784795426784ce0ab615d8f31055a14949ab8e8285770ab479882bb0a4a530c75f8097006601242b3852509fe22d445c881f11320a144068fc1253253ac9a08073057e12c409d878505b60fac46688790b62199c2eb42bba2be0b1a091c0310092159c2928729024501f68e182bf0a4a50845f8841b00f907fe16581fe855b1ca41718e831b42369415d82c71e62159c2929387258622d445c881f101a4d2c1568ebe85c70b8c1638f1d067e4bea171cf31058e1ca42928567126e22d444c9341103e012427f85871e6a5e44aec8ebf012e4c6494c8c5f10f20d5409d81ff0c160b2e41f88cb0bad0b1e793872f1e620b1c17182d105950b8e29282bb058a3a0a165c62b0ace14946d28da11e3a4c6ca3591c3116e22d479586d120ae2264192870d26825e5c3b387b30d8e23c447b88e3100e23ac49585d30b621e3c347933f0d522bca163cf3105960b1c793803302660b646959420858f0b8c73f8f1b0e5200c42928937258624e445c831b065e067c40682c685c74c6c45b881522ca3a0a165c2cb1e610b46019961c85973c9c3968f3509fe24dc45b88b520ae576487e8eeb1f663caa163d1251ebd0b1619392c2857700c474142b98366449a0fac60503ea180a156c587054f5e44798429bafd6556c1c0428f836e52da063c0d9018d0a161df83c10ff5097e0fb85770352486a127cba1047608dc1198ba283eb1de4876419d83b24bec30f801f021a00f40cb927d04560c1c0a4419ba5da1204b41418d8e56340a0b1c04f0ae64904002921c82bf4b6c6eb415d97062cdc2298b808287430407f40ed803e0b2c168802c81ab0ff43ec40ad874e31d2053c4171b2620aa047c5251f9901e623b915480a3025461b9374805706848f095ac805310ec0dd95230631009618c847d0625007e03c80290dca00a403c80ad0b3e1c9c01285230a0a023c52a83a5003e3d8c7b285672386164472588b51132194c2898ecd000203449618e96803f009458380d516121d7c014808f00f21bc4518841d0f0202b42cf87270a4615542a4850501da132c3f687e315d62c2c00f89f10c9e18dc7c18f871bda159c2c888bd116a219c44c83830a261e4415d84b300a24a7200fc7e316161fb45758b090ebe02b40478a55074a01e43788a31083a00ac00f80a7091a0d143c8892920a60a9c50593a50dd63222076c025160e0354584875f0052023c52a80790de228c4559836f14e60c0c54e844f094a363ca5740d5815a00a4012808f14aa0e9458380790de228c420e895f0e4e13f428287af0dd61f6c3f487e715f62c2c5598aeb0ec252c40ae84ab126a408406a89f1014e262c08f834513920a24093824315ae136c5af846f0c5a4c2206acab30956090499284db13660dbc1818a72811f01e43788a31039202b42ab85090056007c283831b011e0ac457d828f0e120c4c6dc8b09073242441514029804a01e401480d50dde1ba45828a550e0a2bea06ac029004a01e405685490a9e03543708b05228603b41ca81f481db00a406a8143004a01e43708a55160a28c43838b090056007c42c82ad071216fc585877306ee2c1c559815f0bea2b5c97e8461089627c454e86451b8d035601485090a0a1bd47d0914280a7123c27d402998ee014c014831b01aa01e4291872906da0e4c9ab8b0f151657e46a240d58a0a0a6c0298029004a02b406a8ea502c61cbc0768f6282c701e4015801f0a0a2c1437486e113a1035603c829b00a600a40128523015a00ac00f8163116a2264a7586531c32389406a8e4b0e5e2c1437486e1056625fc72141638336014a09ac6851ecd03b607580d51305021606d8f6280a7009418d80851d4e0a6c0294085805202b4053808480a703b472c402980a614147c0831b004a01e429180ad003e00a414d8e5901da3a9c053813527da227c408816302be17ec4ca4163815a029c2828f810092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x489c73b414d86424ffc45e88670a7e01542c3835d0e5205321dcc3911c850a4e29f82fd2d250a2e0438459012e11a200bc729009e025c27f832106a241ac23183b92f8e503441082930d861b14145878320ae4cfc00b969d0f3a0f042d944698b9a121a22cc45908d21734ab28479090f4bec18d81d90e5215842b384ff26161a0c2438592891f17142e590d088f3026423c4487916e415c99f86072be911e675d90bf1c5911a61688d690e5224dc45b90570b9a5594afa8607267e026477c44598b0e3b240618f4708b242fc72144598ace13fc98d88b50b9a435cab28f552a763bc222bc33b16590eb62b0858a85771cb416c944c81875e4476440878186014415d8087075a013c792868b09fe39dcad2851f27fe3a5c75588b7116a189482b881f09024a647e08e9f03c20d1c1dbc333087650721d6c0871d150e7e2348936855b11644f440c3810e39ac02882bb0d16159c043839f01b63a5c9b988bd10ce3a2cb2b8e9f06421cbc27f93651cee359c06d8e97014a015488b95af0382030c156439f810e39ac02882bb010e161cbc884568577021c75442ad80aa0ab20a6c143201902460f09516811f4cfc45b408780a202440478087029a0aec1cf8fb3076e159c19584530f721a2c23c82fd075911e62c3982c88a71ee4a218e79116d0ede043868b1ebe039c6ea803724d20cd42a6872927fe22d440f82bf1f82148c1a39264873f0144043804f1e4a1a2c77c82fd073e3c0419587b9075b039c1db439f80a2013c792803701ce0d04057854d05fa365c05296c50e520afc291972285773d1c0278f251de20bf40738db9006e029493483350a9a1ca41cf82be838b177c0a74087810e0e441d6845305763b340e28ed527f2235c33f84808577036c6e280d1006e0aea229c391075a1a2c1e78ecd05fa114a0e2c0e70389114e073845306561ee41dbc33516de2d9c3f587e7076d0f3e06d927b1ed10eb61d6856709fe4d9475d43ad8ace13fc06d93651df10e4676480db1e8d021e2b39657075a0c84043845307221a2c2b39373117e212c45b9057116a1cbc01b80d100aa1824345969d2c0e265c4c680890fc217c40a885f7134626244c2866b079d114e084927b07233ecc76a4087814a0eb419085672cae1cbc01b83911e023aec6cb80d10676395404343ad8ace595c1c88ef11f663d321c8c4ff0ace1a2cb0d9372838b0d040e28516829b56940284091811e0144048814c82133ecc7bc409182121ca401b80a51be63d9c07382fd24d20cd42a682bf0a463f1c0468091062601641ac817e857f0bf402780a526320d1c18a8313075a12dc011828329c104267a98ded1be20c84397804f012e159c27f906b1856118c13583b9104222b43878f770d861b14149828b0f323ecc00b81091e1507be272967a829b023c0288f53006e02946f98edd01a2036c02a8f6706421cbc72a808706763ddc0a693b9280e148c7c585851425053639788bd10ce513416a95c6810f015406880371c922dac2a38089217a432c5098087029a1bac5a784251aed023e028808f08a607bc7218051009e3c943458e2d27fe22dc7d9905709023942118c3911e5d07be027852525aa4b74a6081e103de3bc497c8f5483df31cc45a881f1f822264a7582bf0f0a14942b393411172203445b90cf25aa07ac0f7804f2982025c34584ff00664e1490b828505b608c4922445380a2023c229847889030cac510447f8f7242ea23dc7850f0e143a23cc56709fe01442c38e252f224d947258e2d2cae11de7d98e5088a714940248c73116e22e4406847708a600cc0388151219e1a2c27f858708f25e441c98ebb272616e47d996d71da911e627f8ecd07261ca477c89051f663da411c90811ebd11de23b915f1d9111de292856709fe3d1cb2b8f4d08d70e4c7d98ef0811f01440478f531cb61494a6184698a4a013ca608033012e159c27f88b51172207c44c8285101a3f04a1b940129d64d049c28785057e0b6c43e88cf0bae16c4b03446396c241aa047cf53011e457c76e408f9cb614940478461901a5792047c08f1ecd01f602794c30e5222d498c881f00fa4a6222ec15108b9117e00d92b688af115c74b445d8b724e4a22dc37119d5116693c92770ba255f222bce1908a63a2a22ac74109b9114e63992cf011d113604c928e80a3014479842b3ab5e050e2c28055014a161c16a82ff05da0e0492e8347028603220ffc125056504ee394804f012e159c27f94c307264c6462f88b7116a0d5499f881f1132182c94c8511027607fa00fc01f1b75052600f81488897007c5f24449803e5d2221bc01f17bd051e00f81468863007c5c5413d803e04f2214c01f10750aae00f82aa8843007c92a4415803e41ea209c01f0f49103e00f927487d7007c2ad43e7803e3eaa016c01f00590efe3948095006a0cb498a908910262054be4960687771cbc04a8567198a4fa484484df10250b160d48eea855b0b5417682ff070223148c14257886e0d8c18a405184ae0ab41dd82c500a238dc06d8ebf077e5b1c78e43bf8e52025401a832d262a333c84488130d061ebcb0386070c5e425c79a4051855a095c1dd82c51c6e161c2238051079a3c72028cf270e5e0c9c6d08da5012a159c27f8035241e3314844881b102619fcb03969b00a21e6436286c329961eec307894311d61a3a162c5671c6e) (ReplayFast.packedGroup 6 0x139612d8ea91ac2159c27f906b009a139441093a11d56113479e8e7689cb025c39785672812182466188b489c7096c74544dd8e5e1a24a038cc5116e001441a965b09b3489c77844d58a4613360b885cd237112e6bd1872f29b912ce26583470972517c1be44b18ba219b2257c5670a4a00c423f44a3a44e3be224ec813103e4a640f095d689371aac249c53f2c9912463e38cd4890f0dc48f142d184b63a2c1688e9688ff0c9c7bf416782ce46e42a191910426594a14ac239052911de304868521665022235c0d3275910f60699414886f458c9f2438d8d160142183c04f0719099e2788f7884b7099cc0a8436833700f485890b92aca043430f92fb03b23fa42b0803d22625064129825b0252066c19c830723f600b41f88066886f099c2b081d9087a099c0ec85611dda00f413390b1086d11a63d796c2887b3bb421e445da0a2124cb6144378ac200f4a368436887b142c04d8016886f53d41d5d5d720be584215fd63125610a362928e5a84cf026c285801f039600f413382bf0136142c00f81cb0ace161c27f83ab086e148c146845d110e034c8238e2d1c96026430681712b324d3c7f6428d839600f4146843d1c950a3604b87290ace13fc8358821103e415c22688b521fa4dcc146969d079e0c6c072851688bb148c0e5803d00ea10f60b680e50a2e505c6af44378e52026c285801f039600f427f94c3072622f4433843d086e221c0698e2d01563be474391a30636475221ec22f027510de04d850b003e3b3439494c3116e415c87e803d1c4a3b54072941687570afc04d850b003e072c1d585231cb63d9c82380e50a2e47f476e831b05aa2c921d5c56709fe530c45a83ab1dba221c7858e5b2a7642dc7c543aba98622d440f906b1ecd0afe04d850b003e072c01e8267057d0ba6af88eec857f149404d850b003e072c01e84ff0e520afc44380d301560c6cbb797970ece0ba41c987b91df23c04168941508d50ba639491c30da21e1429294c3116e3c2c6f68f6701320b4499f86c70c2a185c45542bf8a4a026c285801f045e0afc0b8813b1d9a13fc2928393298622dc82b872905a243f47648ebb2ada3b5215fcedd0a4a530c45a881f232a3d9a133c0eb2335091e2c2977880eb1494712401f802e014400f80751cd63aa4ad28e9705e6025cad287290d164ffc74b804f1e4a39dc45a881f2532078445b933f0c0e415c020971f2f263a7a03ac05100ea025c02782470d163c9439495a527fe22dc45a9057267e207c303929903c24bdc77c82f3211656a4360978d1e01091e03a803f014a1ca41238df304ce3d9c19f80e725663f9c2a682bf0a46316a133cdf305f21ca4027803f20d6118c1a88821104e207c7bb9319281a415c48b88b50a461f34b2893ff0d9e1a0cadd86c10e161ebc13f90c51b921fcc21b84e126f1091e02787291cb6149449b9319116a0d1c40f8339200656b42a6981b1e1501d62b384ff014a3b749b2807505f2091c073833f1cc235d413342478d164ffc45b90570ace13fc9b28729048e3adc1748f5f2bda5e32174c1bf06860eaa123c56709fe4d94b2b95a9007e3ae46c081bf021a56d413f8eed005a152c93e913480eb159c34593ff117e212c45b90cf09fe4d9403a8ebb037e4c3c2a592f703c25b1c76a81b12dae117412340758ace161c08080752cae3b3203ad5cd1da9007e00b805100ea0ba421e856709fe02942c397911ace3aac74b846926ca595c70c8e771d3e00ec13f8dc92aee007c87c44698d1613fc2c380690a4a31cc45b88b5219e57640818e7727f24d8474f898d130217d4a95445980ba10a221ec01700ea3aa4174c051087a1a2c2b384ff0b0e0ba4bc8936527fe22dc867845927f242d41e7c4771c590ba6345856709fe161c63988b7219e1ca4bc8936508b24fe49b0800325de50840a882d505d20f3c78044599ed23c34b2b8108887b13fc02887291f16501c45a95791e160f3e01f81bf021a09fc8ce8eed005a152c05e8ff280eb01441e7801700ea159c27f858706ba4d9474b8e772cae503c74f43cf802e3aa403ac05108b2153403a843d22be1a2c32a85670b0e60b4a2188b7219e11a4b2b847f1c960f3c3068ef888d3159c2c284ff26ca11a49f880a51c5a365c94444699ca249ec780443d80ea1614052843c80eb11642b380510b0e11a43458c73116e433c03a965708fe1834bc889051df101d6052807488f3161cbc8407598e622e440688b7219e1a2c292803f120a11e41a180750b72559c6cb954504fe428ca2d44798ace13fc9b28f0088d314942a6805108d2457c2238587305a3d9c26883252f964b1a234c525014a161cbc88587305a37cc7bb92a1243e22e440680750b9e4f1c3648c7c88b301445ca8585014a1164234843c88b32e5422c84698ace13fc61e890526ca3c04b2b8ef888b314942c3803f2f223d9ca6188bd10ce30f47bb833904fe57bc19282d522925dba21ece5b1be64a221cfc5ad0c7e1da446042938e5a3d9a145c7490b964f3a0a6c53f0879021e0a895f6802f0a2c04380510e523a2c0a6839f0e52013cbff862b002e159c70c8e971d5614fc17e86930e665bbc14996150fde5f6c3608e9f0f9a1b3c195871f2ab25a6a1e0c32b2c8260320a6ce8b0b0e39ac1ae8e9705a2386429f83890b0e0d7474b82d11c32359c2b384ff27fe22d40a68eab2a76)) (q (ReplayFast.packedGroup 6 0x56cc08180410b9a42e40868219042a20cc72a840887a3096c735801f0d261864043822f014a005c12d85670b0e161485287292f221734ad982a91c32040ca6188bd116a245c44c93410ba24c1433b87cd0e4a0d1c065802100be20cc92e43bf8d522e4200fc087045e142c00f439f834a559c30694f7073d0e4e342863a869b1b04b14413ba3ae0ed2047c60d2c3d021e285805104b60d341df813b011e1494043408f8e52159ca6188b51132207c00b825b0d5644f41c98049268217441d993192532023c1a381e11d5641948ac43b384b639aa1c9d4c3116a226440f8729002e096c2b384ff07663854288809726324a642e89587068e0784333915920ca388209dc50b00a20d341df87290a16014412d913d05520f44249843f1d52142c028825b09fe04ec1c98ff51cd1124e12d808f1cd510fe12d8e7102763ad21e8c25b1c3e04ec70a43bf802e0ee617996dc869b142c02883b9069a0efc00b82f9007605ec29f845f2c450efe12d82a91d2e096c1df804916a639aa1a6c3b9002e096c2b384ff07a2148c29287291c3239ac7548e9705f2025c835817b069a0acc410845f2f9e3aac22694e71ced0f461dc825b1d2e530c45a881f04b641ac73543bf84b638545aa8e168773005c12d83bf002e096c1dc960f1c310ee62c3825b298622d444c8e971ace358cc1683b9002e159c27f91c326821b3c2e8913f1d5658fc73b86ab04fe58e4102954b225a5f3c47f84410036008408894c719165e5c15b86c1278a0c0c3d782d32c861fca1dcc01704b60ee41dfc5230a4a535c70c43b984b61ca400b84ff298622dc82b8ea91d2e0e4c87e8e772c723a7a0ccc1bb087e06621d9c043009e45b470a438980364eda16dd5fb061a545a03acef91c96489c7b3401784b6005c03a8e8a8187037c9714017802e0e2406180750caa0b6a1d1c52510122034b9a977685b7025c01980490a4a096c2b384ff1aca358439494c32632561ca118bf1116a0d541a982db103e226494c9341026e16c491b4389802e01d412d8eab01861ca4047c0970a4a159c27f8937116a207c44c92992682197c333858c802f030c01980490a4a142c03a8017045e023c1b3825b0ace13fc39494c32386508445e88b511720b5448b8899101a4d0403881390e6613e473580df132e0ed45c48285068e3fdc2558724855b182434297a68187023c2858075002e096c043d13d1c3101d604780750186021a091c7330745030e1178587024634bc061412386ce0ee40918f5302c63bc4721853f035e0ab47aa8625071251dc99e975887131a741c442ad809e0ab2091ce4305fa048c7aa86190d260e242228f4d212e173424a43899c8614fc1b383b9009e159c409889907a1048e721853f06ce0ee402785672e4a208c44e849c810f01d4047850b00a2021c03a8db71b66023c1b383890246390a1c4d13d011d021e1b3850b00a23b241dc80870636037c1c49758810f1494bca4075810e01d4292849280eb023c0438075077e396c285913d00a214fc0278567262a204c40f88992e4a3e2c34e83d0871313b41ad96b907660b54393941e82670524115408780ea023c043822f0b0e5e441df8edc810f01d4047850b00a244f409984dc80eb0cb4043850b00a2023c03a838926ad127635483d08713148c01a809f1026207c94c81e1009e5c9490e8d2f1132206c33f856707121a4c1e890b91c590f4617e87332a0a5f6cb4886cf0ef2463c28a43899cba0bf4b90969a80eb021c2858051011e4d5c01a809f103619fc12d85870a460e241ae807487130bf41e840878712021a249c32d006a5cda1c4c49d2629021e1c4808f227a124c7128049006a159c98a8813102e22644069341010e01c2249c525011e124c1c4c389011d124e89e8e248713037c9cc42b3a6c25482063c4cb0ff1023e04780c71c96096c74b8f47026714949ab40c7811e3d1c0638132828702549ee413384b63a5c1df8f66818f031c7b486930925031e12d8e971e8e00d4285849b00a25d84251408f811e050c09980c7063e159c01a8f7f0a46483c40a88b707125492063c31f0e5a483c40a88b72a4a204c40f906b1036245c433809504b613fc1df93751be63b7402a80c71f1642dc15940c78ace161c7ec96630cb23c2c3928205068e031a099c08f0286483c40a88b72a4a1a0c18f872d103619fc4098133012a096c2c384ff0a1634f46a084e30c5613940288103280e397430c93752d365a743cc86c30d8a1ebc27e85cd212e0d145b144fd8b5e22ba272c31f241e206c33f84692d39138e09984dd877e396a25cc17d02d2440a259c44f1de5050e0a1808e87771ebc66a41438e5a36e412d85670a165e8c25782771c863b2429f805507763d4c259805109ba3d5491395af1de2050c7ee935c8967411c76443bbaf46159c28584b90776014401794da85a31a2c0d7951e84ef0c9c39680950ace013c83583512f8e2084413940d0c7a205482b933f10ce4dcc050969d0f3a0e0ca378767144d023e285801709c6023c355825b1ace358c27f82d1064238640bd853f069a42dc06c8eab23fa46ac17f82ed225a41a473b80c704ee58fc42f84b2869b1cb412d8d610ace39ac835826b06a22c9441386c105aa245c1a68722811f138c285801704b61cb475494c51c320c8435a84e51cd642dc06c8eab0d0a5024304898d011d) (q (ReplayFast.packedGroup 6 0x13dc0bd93788aab3c1c0d38f728a9f051c2f3454980b614d44174543858e5cf476045258a3e3b7c79b81e51e19147e1638ebf03d23aea28bc05b0a0e14d408c4513997e046691592970811006e08c801a84c7098c081401b80365682288cf6703663a5a287c50f189630141b78c308a1f143c1b9837117f9143e5fb837b184d14362e7812c8a13010408691812795141e3c6954289fb043427e42df85be3dd2282c77520290b7eb7282df1d6513f6a94819689d33ecc78342ef85de534a272c061234e17bc29044e38d3a1fba053c237014d1376030932d23da040a257c171269d128e99e8e34890f13e4a99447b8b7246ea23cc2d500dd09a6022826888c330ec0644439908a210c41a881f26d10f4e02d8e2a877300e403e43a389a2554a1c9c2d52a090d26194831f1ebd0cf62b4856d1dc50bbe45b90cf0725071610681c485bf06ac73d42c783e24b4215bc205051d0ab6a3b8f3285273ccc9148f88851b1ebc8ee4285a22a538213bd31325e23baa12dc1f7058d04e61e58474810f125cb32407d821a00b2038c32f064e3d7a00fc1a91c59005e0438525003e005c12d94c2803f021c2928c1e802f021c2928461003e021c855832f22d200c40248525002e427c03882d502a209dc03e8139124e3b5203ec017003e021c8b490ab0a4a0124018807102a20cbc18d819f00fa142c02881a100824494aed8f0084ef067c25784e484b7007c85580310092149404a80170512159c27f88b51172207c44c8285101a11ec9a54139810e007c855831b22d2067c2929125002d021e03e84a3003e025400b856709fe142c69f8d43010e096c13b8e51065e04e439493ff0d0609fc1989311051a20847e0834722b259142a686ff20824c2c324819f0f5e59da146c32f102a415c222969d08d2014213bc25b2d8e005a12dc0870946007c13b8e4a8273021c03e84a3003e22dc45a8815103e4e0494c960d1c59021e25180170b0e38940439791124e005c2518e25010e36c4b5a40c389da09fc1ad94e92dba59a4ba982ef0aa6474a043c4a30e52389403e801f002e096c2b3850b1c960c9c0618e51010e206c40a867f10ce245c45b8fc50e1e1b043d796c30271058615b86f882734ffc34194c30a46392c3948d430b0e01440819329280e43d416a8e5d068e1be42c292a3019a032c367822100be48ec38f96432cd5030e25187291c96007c1938e251a8634fc03e801704b6159c285827f066e30fc06188b712224ffc34187c7027213c49d187f320821f3437f94ef0e4904e619b827f088e350c69f82890b0e0144081940716da3974497858525462d741e9951a81870c9c82b8fc50d825152043c4452702014444b8e2c80fb007c00b8289018605842928031010e37b46f884af00f9021e0b085250186007c00b8139033e0a34043833d07464492043c0c302c204e428585250ace007c97a8051009e005c5a98086851b007c0618161027206cc28585250ace4bd4028804f0692374c6e7868529a64f4c45a901b117104e6292801f22d224e409c848724ad05862518e5b0186128c00f801702c2392c39490872d8e39420b0c277003d030e00b816101863b741dc80c31dba161cbc881608187007c146852502c20d9c00b85670a164bd40288139036606a40618ed509ba3aea061c01f02c20d9c14681390a1614942b392f500a20a4c06f81a9033e163ca698683069213b40618275040a3c32149c1610a160a342928567003e4bd40288049002e22e4406909f05aa5b7209cc01f006201242928095002e0a242b391691026205c40a8899101a22dc9a093ed213e01c4a6982bd083604e416f8855200e175c3058f9e851b161c0b083672012128c00f809509fe389472d847909e60ab472e41618946007c2b3816105263d9c7bb8e5b051a0c8c0188f7e8527007c0b08293094606cc72884af1ebd0a4e21c801f12720a4c00f84390a4a159c8b48815116e163c34188131272025428592f529a60144292856711324d042e8872d1f3e3b347b4860720dd10e60b084a3003e392c72d8e510646028440d867f0e5e43f20b0c4a3003e005c285843909c606bc0cf81a900a201046ec8161095e021e0b8808689c7007c25184390b0e138cc16893889c7128c00f80170ace13fc2858e4b1a7e1cbc19380a129ba204c02895d902c110e67b384af1cb505860208e251a8638b410291e9021a55b42a8843902c205bc2248d3889bb05c4ab644a38946005ca158017094656c402c850b0d920bc439986dd2fb5128e00b82f909ba007c251816d09c6067c04392211ecd021e0d981a9010d139618d832f2c123d7a271c4a3002e0be426e84e31ece073c91044e389ba007c00b82f92b523d7c19787b92ced137600f82770946005c17c8e87003e1cbcad48ed505f23a1c0b6803b0a7e117cb1190871db912ae1ed81cd26fd128e00b825b0b0e0f32076c0ed0db91276a088fa6892b1cbc1938d4489275af4a0943b385f200ec29f817b20da4de402c84e907a610b21a4c1b303525f8c7bc42a9864606b46a240879df255b47af401f8766007c043825b06920aa4a6188b5103e4a64ad681e1217239da1a4c3b3009e007c043825b0e525ffc29f83491d5510fe3de924c87a300ec086827f00590ece1d983d104b63aac12d84ff010e1ca4a0388b52c7e39dc2c3822f2f22359c00f80a5002e) (ReplayFast.packedGroup 6 0x3a2c7358c4f1c31186e1338639051a18d407e872f0ad20c9c30d8b6b0d0a3f641a28f531dba13c490792191036148c33f86568c6b1cbc2b4858300c218d47458ea91c320c8416c86850c12502445e88b510ce22c41c3838109960d1c895932d03c2040c338940b24a518d603085830e5e15a4193861b0d0a3f647a98e5b241e0b647f1881b068e14cc33f90350cad186e3978cc9198a00c4721428d8c721cbc133828d01fa186c7548e6b1c321a140228b912ffe1ad4741461b81fa1cbc1938b6b0c36396c76e80312d4e148c31a461b8e5e15a43429409198a22dc018881528d20cdc728428d8c721cbc133828d1d52502445a86f70206265c30d46f78e5e502445b90571ac65d342cf8e9e851b099c31c8569051a1bdc7ec86611cb51bde193872f0ad21a14a6e8cc5006238da146c3272a9a1cbc2b486eb1bde396c85580311036551c33f8523234e05a414646eb812a15a43428609198a001cbd346398baa099c3758ea71f0e3d44304920f102618e476d85770b5918e67538f51241e204c30480950b0614dc72991a70ba21b3c30d863901b21a1c79946eb8baa016c13385370dd63efa334c6690b591bae7538f87064e18243758f3301fe0ab434391a7277a204c37ac6cf0ba218e2375cea7064e00ec02d86e11db609fc3758813014206a403e8f088dd715dc30485ac8dc300ec06c893e8bab099c2ea81031d4e3e1c04a8327055a1b4e30d88128bab3a9c7c385d527d21b4640d867f0c2e4dc2366c57704d11a363fb91db099209ca339c22f0d6a13c46918bd5123a055c20b86711006224c9924269806209a2336c8130a465fb2335c003000e0aca334d02b0cd244a2333caed15de4dd2332d1a7265a1b3c1a397ea8cc300c4662465f8d9e16c232ed3bd2c6644aa32bc6b523ba44cc329c6fd3042476a327c7f923ae1fda15cc1b31fae0ae2322ccef06de33fa31ec1f12ab9170e30481af0d0e170a27ec1e109f918ee268902280231cac16c80330532004231cc5751162236c33791852fd5186e395899924c5185e3d787b923ba13c47ba40119f8a21ec00889068bf71f543fb4517867229621ddc30b060621ac1f5419183223a1219ec5372fb9099e7b48f8904ce0cf41dd81d3226215848db86170a661aac6fb8dfb1dbe39741b684910dae3de437d832505aa30b21ddcf89077617ec30b85371d5618d476f43bb9f12005c19e8df71d5637ec7c283270c3639748b2881b0cfe05a47f5828d8db641fcb4f426787760a3419e8f890a2e3e2c3978e5d1dbe011413341698a6605a42f0919084cf0d447e8940d10421f3482b95692e9a099a28bc017006e039473a817b29f614fc02c80571c0e38240b343bb9f120a3419e8dfb1bee034c00b8f850b0601847ed93fd04163fac35a86db21590a367c483bb0bf6145c1dd833d2a9a37dc7558e5d22ca206c33f85331fd64ef436d85e126e241fc14643bb9f120cf428b861b0a6e0eec75586359c7e0b541a8832718b21b0437b86cf2ca2244448c8815105242821ddc3bb00760be42a4461b8a6e03649968fdb2a9a37dc1b183612c4d185645e861511690eee3978ee71ce23b2c1938035210e42241dd8f788a2f185c7c4433d9ed20cf430d8517029a10ce0808fe8867b3e2428b861b067a040479b8f8b08663d542b596572b9a3de219ecf371f12145c30d833d00b610ccad88f548c670d44b28443388661a2c7c5443386424ffc45b88bd116a415c43389171dbe37d4219969c867b014419e80171f223b8cb2b872f0c3b3de46868fb31e25186e28b8f890c36005c7c28dfb0ac202943548feb0dae07641b6461b8a2e3e240528f8b1bf63cdc00b8f850c363d5401f856b2cae3de41a185331fd64ef436d85e104fe516a30dc68b0e5e0c842b593ff2cae22dc7bc810906763c3452c844c8c1f00dcc0b45178a2e3da2300c7292a3d145e7c480a50c02183c07f86170a2e17ee2fd8eaa8c2b01344338917086517ee1938df51dbe3974026861b22c9145e39785372fba17ec35483450a2e1854665461b9036245c43388131bea10cc76f4617802e3e1230ac7c7091b12343fc460f8e5e3cdc7558327002e3e140a681031cba2dac9969165068e206c43390f507023de416c83371ea90e4e36083928c0318047c445178a6632fc72994290bb61b6c36b90910ff2138427585168c031cbc79b8eab0bf23e2a2fdcb6b06420c9c74945f98ad6537a04fc327013e12d640d881310ce245c40f804b864e1cac1a8857918b238fc7e8902b20d644a4a378723057a500c02584b510ed17de89488290b1117c683c8fda8b1b5a5c013858c8bdf069c8b445e9802e3d8a2f3d4fd1de1141e29985070231175e2ed85188bab00c472c437196a217546e583708bab2e241b78b788ba75534b30429586ce0a52208c23d082105563b281548b1f14cc2c7458d8ea61632282c7890a09170603191c68b7f16044a2443f8c3a10fa0b5c16b2cbd0b2e2ac82ca85eb039c17a440387f2100a272c58309c90cf62b3833c871f0e3c3b645bd8b9a59ba219c72b086516ee1e2910e8b671e3469d45b18ad259622d7c56b271516b604b8cc28b3f0cdc8de4411882221ba0aac155266116762998cb08b2b0c8c67d458fa6da319a2c6c74d1a1d162e2b593648b13025c5c644038806253a1b8c37116ed08b60a4822c8ab7014479c455789ce)))) (q (q (ReplayFast.packedGroup 6 0x1b5c9ca4635b0420b54357982b23b6132c27b83011656101414186c121a20c4c18d95948c2f0b1c05b454f808a5ffa2a1c6af039e17340b890050bfe09c427394a689d30d1ca3c44e5868a3a245b541338c3e01040e1927d02650dc684e8371028a518a1b8c22b18de60841b844398aee184c0d18439215d0dc6262837087a30db436491f2873f0fb41fc874b06025a42159c14d028509963428251a32a4b6ca92415f82be54920c8c53502f61ad467a8b7502d253cc176911520fe12f42fd868d039a3fe20a1c2670286064412882651e6a1cbca0388b5103e22dc41a80171f063f64159803f04fe375c76e8061005a04141cf83251eee3ecc78581e92af24944506819f05d203044cc439f8e5e501c45a8339117a219c52c980d2c7e1b04785908b1f660b54af78f7685673cd43979407116a22f44338f5306420acc72d82d92bde3ddc7d9833b1e16296452b953c85673cd400b8f83006e0f44c0b8edc84cb1cbc1328339073e3b74069941505650e7e3978339073e396c6f6804506a250343e684e5064a55a42788f7689cb1cbc61695eb04d50e7e072947105672dac1928f7684cb005c7c18df30e5e3d4c19082651cb60b646168edd01a6160c030932d1fb62dac5ad93fd06c20c0c622820b0676600c67c8f7684cb005ca7d8f8284a306440a18267073e0944132872f281222d4159810109ca005c397856900a2595c7b98fb31e0e07a47c742658e5e099406882b284cb005c397856904ca014476c8467acae3434136c4e91ee509963979409116e20d42b48f95020a150c75f96571daa3ecc29293fb1d7509461cf82670322050c3979409116a182434285690c2e0944397827f06721a14233899915de29641368265156a3bb41ba854d242a28ca233c72f281222d445b90570a9e5d34aec84671da9185e39785ad0c2d09460698fdb172209448ce454f8e5e502463088b485672664159439f84ce06443978143073e502445a854f0c6a139630486850e5e199c29984e50dea4ef231ec5330cb918d639780170ad201447a7965706423dcc3048685067618d22a7c72f281222dc82b88b50c121a142b485ad0c790e7e133860903221a143978143281222dc82b854f0e5e1c1c069839e8e0f1cbc31ecec90642120431a833b1da9185e00b8ed9110e034c78389992bb10e7e4cc839e8a9f06442a182668a8b502445a86090ad216b2159c9970565150e30485690e5e50242d688b4893f0be49a690c487a3057ca03439f932e5e9a0c8c14304ce3e1c2a1839f07a23ccc01f833904fe1cac24f84ff133229647c0832500c23dd40168fb31e1207a450680c10321127e2ba8545064a3dd47d98f09034a58fc8bf88d1085e127ca6745458aea0ce43048a5710f6420436093c71ee90f4606994151eea0c944438f090132182419c872b14b215d4acc439f8a860f4472c8f870286099c7a8854f1f0e3ccc34383210c1237a43958575002256443618f7506763ecc52c8a571e1221e42a2930923f2234441b87b1073d153e4438f090132034c19086091bce37ac6f28de90e56153c2ba80111f021b0c3628583265a3f6c03093fd06c2082c8e9907f0816476c34189130f9a1f3c3f887af2612140463f8b0c8a9f182427f856f0c2e4c222a1c3d11f0e050c133863d0a9e3ccc08085428a9f099c0a183d10c7a153c76d8f870c120ddc7c0463d9db639646278f508a8746740eb81bf1eea150caae454f8a66072c28bc27f06723bb4174854d21e2485425f947f0df50f460a182671f0e1c1c1e88517216a3b6a28bcf871e6602d40f8863d1eea3ecc7848225034a60b42a743d18c120394a0a8f750a2e3b6c44383d11e123e04782809909fe566228bc0e50c1215dcc168097282a3dd41928517282a580a383cf870c123d44190828d1e661c1c7c0860f0e563b6c2ba8dd7012e42044108f75115a0cec52c47079f0e1c1ca338eda8e0f15bc27f8f330c12025c027914c851b53ec146470591ae1c0e33f974c8def208405d46eb84fe30f4ad486e18a9a48522a7c1d717d912f63fc84bd0fdd0a3607280370d6a05ec29f8b7527125b4c2da854e8287099c14681430dc21b4c2b480171f06395c34286608dc3050c14682670ce61b4e00b8ea48ce71cbc2b48327002e3e0c3428609281253746648cc5057222dc0288f4f005e3dcc40a816d07b65cbc32bc0a103523c1a2eac6850c12025cbd342939c0a380c0258ee08287175414682671f0e3a9c1938f810cae3b6c027814305263ef415641439d4e3e043048327012a050c7a88a1f241d050e0bd8143102602840d981a91eea55b4784414382863e0232bc609064e025432b8a1f0559195e2b78609012a036432b8f510da6483a32bc0d909fe0c9c04a872b2b3256345b54639864e182450f90aa87a300ec49f428d851a18e439782670ad20f447548609281222d432b85ad1cd5195e3978ea9281222d430486850b0614dc72986f5234d18d652c8a572f4d0f4614686390e5e099c2b4832707a218d47a98df11bda483c01a8cc91036204caa38fd910ce245c40f8523208e012c76e4635864e01a439785690d0a1824a0494dd199222dc45a8f1d102a22c40b694690ce63d321e8c05b0dd60f443708edd007606d42a443d18e5e15a479a8fd9280e331445b8005106a596c1e88f0a8c3703fc1e9428d851a18e413386350c36) (q (ReplayFast.packedGroup 6 0xc8c05083bf8e06206a1b6cc15173e0a864188690853b0f74286428d806a52e2133c2671eee069c7854267836640020c8c4bd16f9051695c80a082672344ab340d584ce04640a280d503223d941468f270d123d9c354814d086660b457681331df2184c1df41339b8a04ca0c8c0d50232099c14e8f6505423c9cc1686850ad2510c45e88b5122e22c429981908543099c08c80d51eca3c9c766982d2ffe003c2ea41bb8c124fe4bf788d081ab06ec08c81451eca402414680d51b8a3d9c0e984d50542034c177d32d06c20e7a150cdc520121ad42b081d306da1d1c7258ecd0a660f44b488f4705aa00ccc16942281ab099c08c8145051a3d94304868505de1ad427896a903a24024ab491dd0f420354150839f81a63f6c8f7906885431ad47668097305a0a82177cf5f073e1ee4342860929a60bbc45b85b9219e023c31f8ef9033e00f487f439f9ebe1ee434286b50a4660b45768aef08f631a2146c5e91ec906ee14681458232051474b41918aaa19720a2c1910376099c0a28119073d0efe39482a0873f3c9cc16837119b63d9a1b8c1af0d1215a4335951e85cf4ffc159d03b2629064613381bb028a0464248819109223a6c34286090d6a1ca457682a08323046435a8191028a13c413381bb012a15a40e68171033609cc07e82051c963d9c77c86090d0a58f40d489eb10250a760dd81190bd1064608c81450376124480481910bd106ee08c8f64833705c4a0d4189837612ba0b7c5470aa233320a2c11904ce3d940a28f5f1d2e3c9c2228815116e60b4a034145828a3d9400b92111ec5051674b8f651ebe3d9c0a1c0710c121a1415c41298e5a135495041198286099c159811902524a1c219814502de06243979407116e1a242b483ad0d52181c5768884831301440ee80170e2a158435495570dae3faa0b7c129056605141338143023210cc943816f031207642b0872f0d12005c38a86a92aaa2bb463287090b06435430382a0831315847bd8eeb0c263cac1928e3700a215a478e86a900221b04299865318ea1bf20b7c14502520464159814304ce05bc21941338c3e1584099416f82de071c30f80170e2a1cbc2b08eed0312501c45e886702663d3c15d8f728313158430f80170e2a04cc028416f8c3e005c2b08e570b060fac97d830b24b505161338143023204a4a228f331eea1344a648f0903d2068c0ec982d189639f45f641338b0643548da4129828604648db8143023204a435787c709e21fd42b08ccd03a60cec47f9382825304cc09482b30286046400b81d30ac23bb414a8145073e052e7a78c471db1051600b839f1cad04ce0a181190ac2074c09482b30e5e3bb40cd86af2a061f0c3d793030c3e50645bd85c50cce14cc31a41298286046415991b7025212440e985611dda0eaa094c5610c3e33347ba83251cb23b6c0e98eed188e3d4208cc2b30286099c0c4872f02de040c08c8e830d120efa08cc26702860acc0c4816f02661cbc0818569064e2dac173858300c23f6c08c8461027e052c0a293bd0a46125423f819f005e00c401a802d02520a74721411984ce0acc0c4816f0232050a173c0170ad2014472b86890cc10466081952d0231098e29186cf234d04ce39782630e5e040c3838119064e2dac19b837082331cbc4cc8017014a15a4be784e502661c5422782e70e26204c40a8543116e160c030932d0b2211849fe83610a460fcc08c444f802e3a0c74f8ea5280e1344274932c85cf1cbc4cc856905ce12540508523102a22dca0380511c6e469c018865e85cf1cbc5b5801705ce4cb4181925a85cf01440d68f72826709fc39781330e0d098e7418e190a9e39aa0b7c1430922113c0c482670566050c0b78e191cee184c04c97cf0ad2098a150caef2f4d098e39796c320a205c43d7969d261219fc52c89cb117a0d14150859100da28ca0b7c143089e0b9c0c482670566005cbe7872f0ad205bc0cf84950142148c40d88130cfe245c13189990a864cb42aacb39234d150eabc8f0684c7098cb4f416f802e1c54397816f09ca2cdc020855500c24cb469991ef085105be00b87150d5e5f3c2a185b70aaa05bc107825923b505be0208d3300c244ac21484f702de09ca2dbc0950e5e02846328c1b102616dc5f682590182312c618836f180a0a8482845b793e615a49b74543868a5b0c2e695d724064ab42db444f85ce225c0a142e78286124415980fd0312050c2a180fd0e5e5abc27241898566050c13382e719b60622173c2b304ce050c173952d02063ccc7538f75035a070cc168b3685cf396475383272156204c04a873905ce3c243098189066e1c720c4cf091eea3a9c0d386131cb20c9c85588131f76206c33f80950e5615d49b88879002626644f9818904c6113c55a42e7912e0b9a39cc2e71cb23a9c19390ab1026225c2488f090c263a9c1938095068a1c76395857514b221e2173ce591d4e0c9c8558813103e206c48b88671bca37a40258eda82170f6c02a803b04fe0cdc6e4802d05ce042a38ad54d1bc51c4e0508713053f068414f8f008e273a0c14f8f2a8e1301447b981a31e0d1c1e112852516951bd619083271d1504ce09990b88d1b4f54409938082bf1a240af43d18a660f42202c40119ea3734b54439f8a660e7c333982102d21244357982b23b613dc1808b2b080a608c8d4836c8ccf14cc37d96932e26) (ReplayFast.packedGroup 6 0xdb630497ee858303acbc2421da4fe018c03285330e660c2c34e84f5043a5eac3fc42af855e1d6a0dac0171e9d05ee79b8edf2f523c3205cc587201206d40bd8e1906da39ac16088b7116a415c74580171d4a15ac022881f016e078405c82ff8e660c2a05cc0450ad602e41a380b703c23aac91493b31d0639dc17f84811d3d0bfe1db855900510b0600b8ea51ace1ccc16082ff169a3a0a1b6c0171d4a4a0400b8ea50ad63aac34282c1116a22c41ad863c85834f9c75542938a661fc425893bc82f706d414982c11ca2390c01a817a85ff14cc93f85dd05fd0b0614981b505810c2e34e962b03de14cc182d27f0bba019491c860285ff019434f919103de458a160c03105fe080c2b582c11e550bfe01897592d290b6e00b82031ee50a4e0da82931c8600d416d8e250ada0bfc1608e3685ff00d415042db802e395c2c3835d22b638da149c1b50b0e4024018856b05260b0634581af0c010a4e018801705260b042b58031012a1ca416d9357065a4c548448813102a22dc2c986370c5e4dd41998a5912e6276c1d4825d142e01b44d742db9b720b6c45b88152c7a179a16dcdb90e5215ac2c994c328121a0c2918f550e6605a4be6943b03de5a4c371970285833d3c150c32d2d290a4e0188f1d065a4c5439488152ec642220dad6c70b0e40240da8e19052639ac1508e830d1601142b680171d4a3a7c6b380410c564e8439497a927fe114cbff8e77116e0c6c75597e520ae09fc385807d0d82554491542a1808218ac9d0872905e60a841c588b68543005c752940930323aaa149c1b50b0e249c13cc35d1d0506d60da8e5104071ca484341b59c82080c0da803102f60bcc2b58041002e3b546ea8f73008a1ca4b6791550d9609e445b88b5102a207cb1e9169016e3c040cf84fc84f3005c7b9940930323de2101c58706ba00c400b81b522b605ec7b941b580623cac0bdc729280905168b98812828710ec08681c1296e4d2446241358e565d341a8890d10d243d208bc05504360b6c1dc40d98e56118a044c08901b23b347b281450e4e05ec0a180171ec6016ca7d928520da3a5c7b48f47223a045c01a8135199d050e06c8f651d9a01a47af80171ec653ec9428e971ed2050c3468074822f14fc0bd86ab19ea07540a281c9237213c43e3816f022d05b69428f68822f394ca1485b50dce1b6c3f992850b96410c2a488ff099200741b290f281b3126c06c40e5822e0e2206cc0d901c9059e00b8f8281cb0394044c089028903960b38ea91dba039400b81b51f05059e072814502ce39ac00b8ea50e4e15149428eaa82cf05b40728145064e1c9c0b3416d81ca05b40dac1b5052505b619380171bba37843398f85096a3fd432b4167802e3b6494282031dbe3aeca04903b2325039613c80d9828a072473a805701ca47f4176853f02f653ec01b86b519ea059a044c05501b200e40b68088852700e42a44279828a1c9cb098ea71db60d442bc8c591c7e1b0416a95bb0d9e1c8c4888919102a20a462a42738c260022047ced5011e3aea0abc0171d9d05160a2827901a905160ab80d5028a071600b92851ec5055e0e28156841b15b490d41c581aa05b435281cd09e209cc109820d2d520f2414e83b3222a14fcb484157828a05b40ab872f240e13920abc0d5028a07140ab8017250a05347be415781aa42dc0a28ff5002e071494282a102da195411780690e5e11bc1609381034e206c409881510ce245c40f88b726e61a3c474882d02ae2e940e782928583053475742a1829a3c420e2c1c501aa05b4942853f0609071606a921f038a0d1431586a51fea00e485b8d4f0a7e2dd420285cf05424344b488ff92e8a371c03d911505fe17ec0138431062909e635280e502da072c13c84f105810c2616a9292828b05140728037282e051406a82c182f61a940728037210a355c7f78ff5038a072c109854d214e09e48f780ab20fe467c16182c1063248fc90187ee854314fc8ee84bd222a155a0a2c145054205347b742a19d4e051406a90b705420c242488ee4861331641c98e3e8543035485b92851eea1a7c0bd8655045e1cac23782a11db50c1683682f92e810a8639583230542067c050881b1026219c48b881f2d0a41ac6fe804a85431cac03482a1034e0b8c8358f0f244e3e32171c3510e560c8c410882720ae219c9b884650705051606a8145033e0b8c74c81cd00e24a147b584ff216e3b447fa8efb0c1a5e3c2c442e3828a073406a9285216e3dd41718f75028a067c1e8414581aa103c0a28f651eea42dc0bd92850d3e0b8c0d983230aa615648528655045e01a41b6834506120c14185921f079243cc2e783df0259103e06a869f250a42dc79e84f1208607842078f6b1da23bec27f8571088a4a62207c0d50d3e13c482181e11e7a4a1485b840f1cda3ab473d8573225213fc222c44d1041103e06a8f3d064e103a150cc6505422e92207cf0903521b4405041459eca3dd431580d5250a42dc171856302890b8e7368ead20b25d320a2cf7503660c8c22280d50d3e4a140bd90b70caa08bc034836d068a00ec0a281c51fea159420787f7265e139c27b909526be60acbed4145a50a07147fa83c91f0206cc1918095216e13fc0a282e31d79051634f817b028a0784821867b09ce13dc2d944459eea035485b87cd088a39b4673974c888b3dd4219c1b307a3))) (q (ReplayFast.packedGroup 6 0xb041cd96b51ea90e6e18a96b503690b0619982c0862b49fc18a8ce48727148c02280171be63e0c39497ff1f160ccc93f82b70032008c03280631ea65144a74840885ff0a84291844706660bfcb5a8f1c85ff1ca40288da11b4a00c404a8c29065a0adc409881d052625cc8448f370ece1b0c2c4861129990a8666d8f350e520f22105c58701f60fec2b580170062082c76c8ebf1daa14cc394832f035a0a4c844951f0d821ebc34187332dde2dac1cd87f88417161c02282a105fe148c1c9820b1e563d347f68dd50e520bccbff8f7904fe0cc43498ee924fe33942ee821700320194a1c8e6308121094301420b8e520cbc105439385fe148c0228587081e3cac7f68729056e0e4a207c3290e52082e0188ccf0d061ccc1058b6a85ff4d5c21842a1808a005c79a8f831eee06b439494932ffe078417f8f8a816f161c804808f081e0fec00b8031016e362476c872905423b241818ed508a714cc61f96cf08a50eaeb618171040e4e7c3d783ab211102de20780b707f5114e0ea86ab2d9a4104b234303865e5f4217dc2fb0b3902de2b580b70d56135418143ab86361aac0e785cd255a5b0cbe083aa816f011414495d703c202dc227c821088b205461443038ad61ca418184318ad600c4b3a94c3065e22d445c8dd31b9e5b02207c3fb00621ca4be8832d065e3d4cb638f7687f73aa4735856b07f63a0c00b8ea5008a1ca4bff8eab0a661a4c2ee8ee928764f5c0f086cf0f9a02dc937871e86570cacbe943fb802e484475242639036205448b88b72ca2098ca6143c9a8c24e3218ac02128c50c0e2769432856f1ca4022856d006230a4196881b1026333c48b881f0d066022149d5272155082e399803121124b143d786c10ff20e6cb77408f811e392c105808f0bd1097e0d28314849b54741b184b927c908361018729305242243b387b108a9082e106808f04be4a047b4820b1e4e15ac2c38533277a174412681e107f6237c45d982d043909367f586cf0ad6161c8958347305a0934a21420b8b0601842c3900901a64cb47ed93fd0416072c8f78d311fd5097e047820d04be4a047b4425f811e3a5c018856b041a161c342860904be3c9c08192f10cda4b2a12fc6090d0a3a5c018856b1b8a161c804825f1df206a49898a372a3e204c3d7872711623fac36d829302d241fa12fc58300c247b410286851b8a161c8048171056e04342e084bf0a1210ec15b81b71d2e3d7c7a281b306061ad460a420d811e3b342b68587041a3c9c080868b04be0f240f08b4522cd0f2634592431df2079434e8b4884bf3c9c766804504ab161c7b483a92ffd08361069819011e3b342b68f690d0a182412f81e116ae209440f88df116a04f433894d3281217443e685230e4e464412a956884bf023c7b486851d9a15b40b8825f07923be212fc1cb007a023caaf92f72e5e152c059831b08fa3d7c9ff87b92d5508360478ecd0ada161c74b80fd041a3c9c13481af292607947b481e124863be2106ce97006201146e285872012097c7b496db0bba1a7c77c81a9041a078433d853324fe46443eb817d2455097e74b80450062097c77c856d0c5605c40db840503c2486c288934f1ebd10160db91ac87a3245cb2843c98b0e4ecc40f80d5116a4f021dbc6552ffe0ece2c383a98e4e03521c9d7ff1ef10d060219234867f412c09e43159f1e079c15a430b850e0c4a17dc78b28750b06196873316d50ae619996e882f7037c8c4413d8ad21a144a44111865e0ae205cc5dd0d3a17f2047c0b9011e161c8048111027a0cd4394817b1ca24664721832b0902240caec873314b105ee1608110827b0cd40758e2d0372465a088d15f1c6e389408887291a19044671683cf022206ec72e4111866a005c72b868b1a8615ac39493ff08a622dc19590571c865e3401f827f0d8250e4088908a811f02e4bf880b922be161c80480b9011e04f431582fb1aa23cac0288ebf0e520c2c1c587b91e3a0d1c23b8e8d02f65d3c2ac8fa70b7d0bee09e8341088e3afc04b8eeb00a236846d2838b068e0d5417d93ff056a22d40cf881f007a4ecc059817b0a9a0ea217dcda700a21a0c342817b0e665bb4299967d05f65a9215ac60d0ad64ffcbd388b7116a140c28090cf22e618fc80587b50725023e2c39009017204f434593ff116e433c82b8315011e5ea478084810d164ffc45b90cf062a023cbd48f012dae16e482b87292f1a1b0445a836d02f6365c00b8f0707160d1c01e8ef11d1a0cfc13f82b50bc60f7c86843158d164ffc45a8017068200f40eb97850166153418a838b2f520db41a38f0702f60ea694f927e862b1a2c9ff88b50e5215ac75d858b034a45cc4f9842f07320c521c9c7b10e8104f68af813c843b15aca21940900a24a0479b413d8e5215ac00b8fb3027a0a240cb80450616510cbff88b720ae12046ea8f73043a3de2185c56b0e52065c02280511e561204481867f103e22f405b94090e6607841858f36832f3afc76a832b08a504f67d987290ad604f40df838b068e0114394856b05d206d478e94432ffe22d47aa881f0c4a459c0f08197004249fa1c5c045071504f600b8ec91b123afc76c8ed5007e0cfca2181b10f7222dc23b90571dbe5e3413f86c128724554088c2e5042e044409e91ca87171ca42b59319274e148c413881f122e22d4b28944328121b3c028943b1e6d) (q (ReplayFast.packedGroup 6 0x132c3f987cd0e3e1b5447e890111f6220447589291d2a1a3c3c7865511fe552c5508542841b080c2b5808f0dea005c39783670b0e083407e839300660b646168d851cd636248b28cc521120a4c69a881b0d061ebc362834b10ce245ca2b859d09961fcc3e688ff0e3e1b5447e88fb110224a474a878f17090836101808f0dea1cbc1068e8b006211a4844420d811e080c37a820d045a3aac26a808f05b2160c2b5872f06ce161c9dc95c5116a22e41a3880d09ba5f641398e76845b02d4116420d806601842c1856b011e1bd4397833e840708bc2b5808f0dea005c3978341040637846ee8ea51e9e3e0c04a803122ca3314844829305b6204c34286370c5e1b0c7dd8f8526ea3cf400985011e0e473410681848683023c37a872f06ce161c07e839305b230b47358edd210e0d021c9ce8b1d9236dc6d984b522c90d062b5872f00660b646168e6b012a459466290891a6a206c409862f069e219c9ba9457263e2672101c56b011e1bd4397858300c2080c7548f5300620cfe8b28cc52f2a422469a881b04df1a0c29187af068e245c8d390350d9e59b2101c0b50ad6080c137808f1d1600c4662868525023d52137c1cd088e023c37a822f0ad60d9c2c382d904de13c419f8523234e4a0406a8eab0d6a5d0c37386090d0a33442dc8a2b05de28a466f8c6b25cd0cfe04782d90ad61cbc1b385872772571445a88b9068e2034b8b97d91d561824004426f811e0b6401986f50ad61cbc1b38587012a459466297952112204c29186370c5e4a048d3937501aa1b9c4eb42038ad6023c1018e9f00623314342826f1ef1080e2b5808f0e5e5d34101867f117a50241378eaa8657034c97243038c4a0faa177c72d21525492160c8bd10ce22dc40a82b7a1560e0416c8e8a855f15846389801015d0a662c183ba84cb3b247a982651ea90a3e342868b1e6d09c62668ebe84df023c396822d00624a0476e981905a23afa116d2811cd504ae35581cf200a17340b89399008204ac138922f004e12ec116425d923e50ec02186cf1fa249bc319404d864a1ee40264255840a0a3c8f481b7088215441374239867e4502115c2c31a7107f610d8fda83f71a7c12e86028293423cb52413f807a04340df926b0a964bdc93e8c91045604fc94d81488373207c9218341123d06762b48f6882df458c2ff413b83724b8205bc5dd0d0101f6020807c811f02dc72580b70bd202dc0b7808f1ece04ec2b58dc50b0e60b49408f69033a3c9c3449407116a035445887a31fd6174436b9571236a3be20cec5871b8a40240c9c0d303a60bba0b7c13b016e023c7b385e90ac205bc7a381932fae163a0c9cecd008a158412a97d71e4d05be2c38ecd008a15846e290090a66064c12a8f2703a60674aaa831b04721b5c638816f262d06762c3982d1d9a01148048dc50326095479386ab03a63da4019856b0ac236fc06a95552d921b04c06969b1206207c46d916703c207f40fd97b90cb6198cab5950318221c7c47f87e905323fdc55e41938b3a163a09dc0b70bd2064c29993bd0bc2176c7f586d70db61b3c9408f69033a0a2474b8dc51b8636fc2c39009305a04ec13f8c3f066e0abca2c413b80623d7c0388293211216c43b387b30275067605b8f47032602dc2f48feb0d9e4a047b485830ad63a5c0188dc31b7e023c2c3982d262a0cb440d8813102a098c14990890b62245c7dd88b7068e1b0c36280130a021c7c9ff84dd0f9e198c77c94cb034e493a0c9c0b70bd2023c7b381930b0e60b476680451d2e00c46e2819d04aa0eac793419d8a6637142c390090b3a3ba418a8f2703c206720c9c587016e03f474b85e9011e064a0ced493035a3d7a0c9cecd1e8e14cc022856b00623d9c2c3982d2f4630a415b82552112333c4098f691e4e207c8b381e10cb6064cbdc91d9182223fc4d2413b8a061404bba40b78276457c05b808f1cb604ec1608e25226e38dc72e86890e524ffcbff88b5001e55e40ce8e2c858302dc0478e5b027644dc00b858f1cad04ee05b813b0417005c72b413b816e023c72d813b0b0e0d741058e36827738647128d430276390c17996c70082455472886c1065e60a40d681a71c6e081c716413b8e5200d41969357199e422429187af2d8638dc3448e5d0b9a02e2061c0df0186249a05bc0b722be02dc047813b0582005c76c42c1802e01140b38729226e0144bff90d71f0904ee05b808f02750a867d98f76827735a476e97f11e6a1ca402297ff1f1617742c0856d0a6649fc19a943b00461b3c09d916724da07849218f0a82771ca4413881f122e22d438f872327fe1f341a386831fca0c4a05bc08f0b0e402405b813b0582161c150830306ba0142181c13b05820a8400b87150062161c1ae87291fd614cc36d93bd0bc20c0c66d8f2a86070cbc84487af0e6641c2150d15b002e00c439486ab01be1c5418184ed03aa0a82181c3031ee50b062c382c105ff0d7479a42c1802e456c7c1413b9d52161c13c80df1ace04ec27681d50d560a8613a96a3041e3e5cb5c420b8d5e082a09dcd671d3e1aac7ff8e7709e63aac06f820b1d4a598c481832b1d161ccc27c97cd2ad20bcc09d420b89f21ccc03093012a92476a05bc08f0b0e402405b83fb04160a8476e8031002e3b642998ebf062a3b7cbb0952d1d750a86105858701f60fec15082ff07265dcc29180452ffe) (ReplayFast.packedGroup 6 0x360c6c386850c125024c0682ef116e22f445a88b90d8a0d3c82b884d10ce00244068481070e609c76a8fb31d76026400a95d880ef023c3978edf1eaa01141a8832109150046035808f002e1cbc2c380af1f0a004401f80771f0651ac8588f730ab61a24a0388bf1096569cac78f0680ef00440578076802301ac00b80af1f0a3d3c0088f83011e005c7a782d9064202c402880d3273102c600b808f0e5e1a24a0382ef117a0d1c43395ef1ee6484c2ac83ac802301ac00b80af1f0a023c19082d90e5e502445e886707020e1c25388b9101a22dc4269057116a1a1430480330ad2005c6f08ddd00220024ba686c5304e3dcc7d98f070a86026400ac2b5002a104414b40af815e3fac035808f06ce161c06a86df185d02be7f586d7011e005c38a872f015e158405c80d308d6074c058819305320f0c0e4815d1ba102e62b080170e2a0294af940af8a663fac36d86cf011e005c38a806b06ce161c05780d50392072c1cf40af8ad6023c39780af01723c7479a832105b20a3c10e82ef116a0d1c458865c81734ef42e8808f0e5e1a24a0388bd116a219c458957107a20d1c32e8f531e160aec15040af8ad6023c7c58df51bf23cdc7aa828f2cae0c8416c810905de3c341a78099034a0ad2039c2d900e501ae001806b011e02bc299943b2502163c17d86cf031a3612057c06b02d2041c04783670b0e14cc2ee943b017202bc08081fb0a2d02be19c803f171e02bc2a68e8d097e51fa05cc533123e008ca1d85dd007e1b7c373869d017207fc301416980d66064083806b011e1cbc1b38587020214cc2b5825d1dba3afc764868b0642065c19d869d16cd052eb2b81b10a81041e940806b8006041c047801700d63b640a0c14102960c840da4141811e005c6ee872f06ce00fca35814104d6512c19c827f229501ae083808f002e1cbc1b38ed91f063774022919504a20d44026806b10421a0ca068f7320ae1f340e884f10fe61ebcb4e870b06360c843608f4f04fe422c3708eec820f000c86b8585011e005c7c18de31bbe01dc7a783210d3a041c10880d30499041e2b58017011e161c2ad838d2cae3dcc7d9833b1e0e293c2c540778ad6023c00b836700ee034c44394151e0e3dcc0a080990c1a566419c897280ef15ac04780171bc2377439785870ab60e34b2b8f731f663c1c04c825e80d73b642b6808f0b0e156c792965704d9000e047801704060a240018de11bba3a948b2807700d612d476c4077a2ca206c48b867f064e00c400b8ddd1bc21cbc7c285690526081c9b8834b0ece08a42d8871f0a0614043e7977480d7023c00b80031d4a080c144865522ca205445b881b122e219c33f8817064e00c404a80171bba3784397856b2f2a0a4c10393712a4a0d2c1a787af0ece1a0c114871f0f9a52546cf894b129a3c1c47187f30d8e132c28186bb070e0b740358875020e1ffa001c203011e0d9c2c3800301fa01dc735804502d23aac1db8e831cd601140b48b530a463aac2b680971ace35846b1872f06ce46541a88251031a1514a0688210d9e3aa43318659115a25b44bb94810df2114c36097cf04d505a60228b530a46097203bc00304060a24047872f22ca204c40a881f116e01dc0b49195041905a68b28815116e204c40f881b122e19fc1938031002e1cbc2b5829326e24654a9282070ece3afc341834b04520b442ee871f2ea23b7203bc0030406023c8b28815116e204c40f881b122e19fc1938289002e1cbc2b5829326e24654a9287af0ece36146c4868302d2081c1a3834b240208a403b4207864e0a4c8b2881b0cfe4dc43b3891710ce005c3979651070201ce16b82288007023c39783670b0e000c081932d068e01cc74182071d56501c45e8917195e5942103c003011e161c1b38103265a0d1c116807384c64592001c08f002e1c54101872f04de09cc755820f00e6000c003866b1d52081c73b861309aa561a107cd630b3e5f3a039c2730b0e023c1b3826f1d5603543d18d63002e1c54101872f00e6148c8d386cf0db61b9c2f0907f056e0a6c1a3932d2256094c107962f2a250ade04780170e2a09cc2c3836704de3aac06a87a30bc2358c29191a70db641fc35a86cf0ad6160c397806d056e594438f834706de1f34996912b09ba1fcc1298e770f5e26e44dd9618856f244448b9057117a5a74a0487af2d863aa2039c2730b0e023c1b3826f1d5603543d18d630ad6005c38a820305121cbc9dc88b7117a415c48b969d0f5e01cc3418feb0bc21b3c36d80778e3e41fcb354073811e01dc9dc88b720ae5a743b388b9101a22d4030858306ce161c15b82ef00e60d1c00784dd2c7e39da15bc0170e5e0b5c11496e3068e0dbca0590351a421b9468f422984521b52139c22d04df15ac0308583011e1cbc0189165064e5e546629089103609bc131420d9d7e501c76f4203811e1bd400b872f06ce161c2b5820302060834752814b1e9e01440189165198a34d416c86891036205c1a38f8510ce20342c294570196090c0219826841b15ac37a872f041a0e4c01982d9185a39ac75f8cc52f2a165416886890a463b5476e83151dbd083637a872f265a0d1c16094c30a46469c36796511222246440a8869056d080e117856b011e1bd400b872f040618ac1068ea502963d3c0189165198a42241498d351036204c34187af0d8a0d2c433891728ae))))) (q (q (q (ReplayFast.packedGroup 6 0x424028806b065e56a47b9404d802e01347b1405b8d520a2a026c01100060bf400b8f4f26ae0f64ac140118006016c026849f00220134052812900b50046026800300b6127c0088093009a016c057800301a2055a057c00305f243148ce811f240d00460268093014a0ecc02d80b9027a000c057815f093e005c7c880110c3904f6026959300b502e605c80a500b6024c026813d07665ffc02195b1000504f600b8003093e3db205cc04d012602be2c3800301123104028404d814a024c1d9805b009a02e40a08587000602240a58017027a005c0579407116a0c842b48587000602240ae80d10c1e059c0088f7306763ecc4b9854282bb3b740cb8fb30a4a3e3c75d414b800601443078ebe82830134049805b1d9a519c001413d80063b243078f4e815f000c76f860f1f09013605280930766016c09e804d015e05040af8141280e22d4bff800f06da55e47d98efc8283161c00180890282151479a41418006161c0448f26815f0134001845700b5013609e80a501260ecc2b680b9009a1a242c988b50ada02bc1b68f66809b161c00180891e4e368479a804d1e5504f605280930766016c09e856d0b0e000c0448f551bea3da479b832102823e2c30a94428283115c001413d814a024c1d9805b1ef215b405a8587000602246fd8df51ed23cdc151801109a2005c7c58f8506a209ac95e86c10a4a5b248da409380b63094001405b814a000c6b18eab0ad2024c7418689027a0ecc74b9407002e22f445a8ea5122e22c402d853700ee39ac9de91a70ba21b3c36d95710e4639dc1a389230ba504f60498e830d12000c06d8e6b0da607c439493ff2ffe22d4007881f06da58fc9c88ea91cee0d1ca128e9f027a5f84745413d80061b4c29b82fd078104a62c3800306ce02243978051002e3e1409e81670252004406895cd1ee504f6397858700060d9c0448051280e22fc42588bd10ce1a2400b946b1ee643d4ad383471e0e071c17440f1807609fc1b08dc90895029605c80f101490046345872f002102962c3800301120294942805102ce04f439780171d4a378cae48129802e3b640948466827b071400140f18006309407841298ace15b476c4109a27a000a078c003250a1b4a05cc14d000502c600b8f728127000c2c3808901e2000c2c380930111023e159940680d71c342b6890d0cfe207445e9345014208d42c94015a27a0222001c00304160054001808f0ad602c472e806b1c4a057c05781291c6d01ae001801500d6484471b406b80c2160c2c380b1011e0d9c0018e5d01aa4f6c2e8856b0e5e1a24a0388b7117a22d482b8867122e22c4ab88e2d0172386426e832719924dc41a3806b27e502e600a80030162397434480610b06161c047836701aa4f6c2e8856b0e5e501c45a88b12ae238b430f88b720ae15841e781c7064a5a743d786508163023c00180b11c4a0d4400a872f1dd209740f085232d7502c600a86190b02000c2b58d3f1a86023c39783670b0e02c470c9717064e0d1c05c836106c6067c0848699227e08443e685e50b5e440c392881520ae246498a969b10d2390c360838107ae455c16a83888213386471b8103034207f471640b1802a4f7c2c7406b8ece02c200ac003002a38942b6808f1cb601ac3458e370d0a3974b6d8e2d0c1a16b412e88b52a0d00560018e5b00d61a1472e85dd0b021a2c71b808f0e5e01849b6963b0a42148c00a406b8006396c0358e25011e15b49b988b5117a219c48b881f0ada000c69e8d41011e012c02685ad1c3218341e7406b8006396c08480031cba15a4035808f0e5e04f4069866b198a386209ec0031cba15a4047872f06ce161c7ed932d03c20d1c06a87a30ba204f411c88e10a46245cb2491a6821301840018e5b00d6023c397832b1c32421c72880610656161c04783672e2e0d1c0018e190ad602e479e801e80d7023c0018e370e5e01ac2fc8e1880d7023c0018e371a8215ac9ff9657116e22d441a806b079d041e0d48ff51c5902e60478327092a0284291881b234e245c59a40b1811e005c193872f07020dfcb28406b834a01aa057c8bd116a245c03bc81f0cd101ae2b5809929ee0ad40f39170802b0d1c36796e280230c940a540098fce1282001c00300d6005c00880091f0a023c00b8ed90e5e15140a08f828013002401f8011011e0d9c2c38339055e023c1b38009002201ac00a8d9b2d9e01141448533002e1cbc05897ff232a063412883510a8a503441086cf0d0637cc79a87cd20ae02bc7bb832509123f14b4e82d700ed02c604783670012004403580151b365b3c02285330e5e37ec6fa8f8b031a09441a8838b009a503436786831ef21f34057c1d109e21fcc77690910a8e175a03bc7670451005601f808f06ce161c19c8015055e3b7200ac27f06723b7c047872f06ce161c3429409116e22d482b974d1daa3ecc75d95d9002a01dc0e886b51dda1b84515407782021494112896c802b023c3979409116e415cba696011da900260478009189e01ac00880150ac201dc047872f008a5ffc6dc8db51e3a1aa48ca818d06a2074ca0688210d9e55543e690571f721b04386870b052a1ebc84d4015811e313c132400980d6004403b85331d92002476e80150d1209c200ac561011e3b241908d891b0a5494c0688b70d82415cb64969d0f5e07649ca4009811e1cbc16c80330642) (q (ReplayFast.packedGroup 6 0x4e749cd909288ef03dc095446f8a9645ba1b6d2f106da204a235c54b278511a639a915c88cf0cbc7e74465ad0e5224b7c4463838a375c0e34461a32a087222bc2630f7215e4315809b016a01a48b080fb16761c644b48b3d0b121f743d08b331ff218b459844558e8a1d44221858c88a705449f04029887658dc014443984c63cacbde8e5088631c14b6b442d83c217c2212c32327e910469b180132c7d103e395838329361c92004c1a5182a306c3f68008880f58d40e9429584c60a5409cc1b1064a04e214ac26303fa0a5408482d907d5100e0fe84018212074c16c8049304d0fee01e809280670b64019880d109e4694bec4139ae9a1ee426883eb12120b5486f813921890fae395974d09a24d0a1e0c57703e20f04a6841138bb6044a1ecc1a123610f46917816518a50f3ebde8088862b5c446fb857704d10b1604d81e3062a0b120b1cf271df2058c7b343cd835e0b121e4c3671c222dcc84197fd1a7e46c42b98dde87874c548558e42861342ac6d680a084d3368c69f8df704d237ba12dcb690c8106ae02290f1085e062c12d8105035612ac1314225843a071405a81c7075207c417382632aba13440e885cd299207640b482250872068c5f1868317da1fa432642e7838a071c0f8821d016a075c173810906423ecc0b48225288a07440d2833b17b90b9e05a95cd06860b9c080429d8b9a1a520cac17503820a740ca413f861204fa126c14d04990f0634388e48777085ca5a43b78ba245d2151c4d10f7211c2147c28f054507fe04481fe820f041c050438b80624c4c8b28ef8850f093c5cd83b717c5065608681c126924ad421d8195296e1d3c1438f3b098a0e2a1dbc151048608f21d9c61f0386043493e8b29121635349bf83448713075c01e8388875b2d2c59f837b168d08f65d78c9b047a2fa21d5c1690056074a1cfc5c90f810e6e05a8308872740940504391aa5a098a1c6ce4f01d2083a1c5d13507710e2619d8c02832b04340e0843b256a2fac203840103290dfe46d807686e304047f48140851f079414743038afa0c0a1a0d72d1eed0cfe0b68351064e1e7a19ec031008a459c90d8821034220546148ef0862b026c0d781e286130ccc21d933d0382156495a8317003a0ccc086933d2e0a56e40e0843b0ab2189c1ac8195296e0c5c20392c085fb3ecc13142fb889a208496942f9811207f204fcded1be2027c7b342f58e621242178c72702310bbeba687b92da101de2bc807685cf0bd437542d187ea0b42053c137014d0b7e2bb861684ab38ec12a410b8842042a061c7ab018504661b3811885bb0a0c90542db87e2100a089c62702250b461f6842c83eb33d40fa425b8aee096a160c08907990aee2bc85ac856f01c485542b5827a316439586c1210e4f1c13141458352051498941998c520662159c1a901450abe7258d3d1a82027a156cda51b42027c79342a983c242e416342a3858e080a150c7170a290a6e6db8db3013e3d1a14cc32f01450a4e44490e6851f07c40af428b8e6a5392139cc4f1e3d000e00182de84e3000ca9c426f80060ab2136c0031e7d09ae001938e84cb000c6a3426380063dd212fc0031ad509760018e0c84a7000c6ff4251800636aa126c0031c3908e60018e0e846b000c348422d8006149a114c0030a5508760018f64841f000c7b7420d80063aca105c0031c15081e0018f928407000c7a041ff8006399a0fec0031cb107ee0018de483cf000c6f441d380063e020e8c0031f0d071e0018f88838b000c79941b580063b6a0cec0031bcd065e0018dea8327000c7b8416d80063ca20b4c0031e11059e0018d9882bf000c78b415d800638ba0abc0031df5053e0018e5e8297000c70041418006399209ec0031c9904a60018d488213000c7a840d180063d7205cc0031c8902c60018f20815f000c7ad40a580063a3a049c0031d4d023e0018e98810b000c772406b80063b42028c31723a200b2026d7e52229005e2ef8217029d00463938f2e8007004404d80030b0e01ac1b38089079a005c001801100d60c9c3978051250a15aca6e804d102a22dca03814d1f15014600b801100d60c9c39780030ad653740a68166809b005c008806b064e000c907935d28ee13647a94017802201ac026808500060154ad88587000601ac1b3808900a24a1479b85690a6a0044026808500aa160c28e86cf1b42369400b83270e5e01a478e8035241e11fc40d89170a522284ac185b10e3e1b1436185010f9e201a042c0170b0e000c1b380890136186c76c406b809a004400180690b0e021403592850a6a023c06d94d7305a4ef47b4819d1e4e0dc4a0385d10d1222d4458957100e9023e00197e11d99021602680110006161c1c8806b250a021406d982d01123da40478f26810b01ac0019285009a0e440088ecd1dbe042475f868905cd01ae02680170006021476c404d80220134001806b012602d404d83670b0e0292049c3670e5e0c9c2b685870006022402894dd02ce02d404d80ff02ea593c05882a906121652035c0b50022026c02683670b0e000c04480ff07a6004400b8f4f006a013400893e9002e37746f084b4809b004405a809b0006161c026809300d6029604480ff0679024e2c3800300d6022402680111e4e3d1c98a8815116e60b4a03816c80d7000cb8d804d8bd20134008801700060bc4a1586c10e52) (ReplayFast.packedGroup 6 0x115ca0240758002026c05a80fb006201142bc80072e1e098c13694050f720cbc14c91b10e4e1e7c40d881703c20d1c1a98889101a52fca76842f08e2132c1da82d500de08dc12880a6803f007c050404d88e211cc26780a710e601bc42a829118d9010e29c869b0afa1774822970d0609007636785ba80030004b8d81230001005e03883cf0329004635887f680030074bde853b016a05d400b94f308be00047b18011244a06540b1401180020074bde801729e63d8c793853b201a016403480711ebe00ac03a8011210d000600e853b002e4034021800100d23f444108827102a415c433891706a215e471f83270e564c549b894ff057a51bc1709485081d005e00e86b1003a14ec0ba8cf52c9a0b5471f80011ed24a147b1801d2f7a12b40b18017009902b629d86a72c99007604d80b5011203fc10e81c507a60d440e980ad1f8100060008089038a007400080890caa118c056c821102a02b40d081af02d2489c0e840ad81360a341608108803b0874000c6552f7a15dc0038069003a0c9c00081f1268a19fc433891706a21cac71f8c5926e201dca7f946f0ece204c15e86b9262a0b8442b86c680030c9c03480391b42369425a8e3f18b20ab498a80a105aa1b040008f1d211a0b8c7e8401d9e4e01a400e86130d1a5fbc7af97e710263d9c98a964f1e8d007603a8ef90c120db446c8687006a16e40888f472a563d7a003c0b9016a026c05880b9015e007405697bf1dd6173431580070af202d40688d950a3e365c8d8833d033e0a7c13f83db2b5204b4a74816505c902b6094801d0e6e1ac405c8007015e0114056811309de476c3fb864f0bf623fc98681311026207ca8482de826300c461490ab013a0c6c0cf96ed296e0bcc13b8ef482273cac3668f76815b007405c831502521cdc3588007006201142bc8447065e42ac40d8813102e19fc40f880d22ce0b7c0f0810d015a06443f796b70e8a1d4447f9696815b5a1c29c87370d621ebc78187110d825be437982d505e60bac05686dd00de1fdc08981510a0a4f82094c01d0e6e1ac405c8007015e00c4022857902523de419790ab0f3e206c4098817068e19fc40f880d22ce078409880d104d237ec22a84670d8214e4b7c819105aa3fe4889806e826302bc7864129815e3c341cd80b9803a1adc00e80af025204c40b68129017202bc77f81b7021a47dc00e86b302e253e43ec815f000e04a40578eff021a47dc315801d006215e47af80710f7250140d9879f0e324f847fc8c8282db007409480af000e1adc304817102da3d7c15b87b9036620647ea825a82db3be40afc46f267904c677c97bf1ecd04ae018804510162084bb241138b8e044a094c007008a00c465d40fd805a0b341b240d19e1a5efc7c540af800e00c405780fd1ef203448ca8fbd23e9034607e80d11ed103f606880af000e4ecc4108815056d034600380d12766208440a803127b207dc00e80af030215e405a80fd08ee1a341ec8f2a81fb099c14c8f7681a3007435b8007015e0344409881f0af2459c0c080b50a4903462f78f7881731adc00e40af8172001c0578813103e4ecc8ca8f688173007400380af1026207c94a93b320c23cda057ccdb003a02bc003803103021adc162809c815f001c0188045197602bc003803126263d9a057c0af016a026c058c0f92d0e0072057c2f5003b02c400380d12766208440a801d19b604aa00ec01d02d2001c05880b900624ecc9ec8821088a02ba05cc0b1000e00c405c80d127b2074205cc0b1000e02d42e680d12766208440a8835017210bc9c0826307b60cdcad481db09320e3c74240d1803a05a205cc04103ee184c0c58187020a067c0d3813107b6098a058c0fd1042205405c82070162034400e815f000e00c402281291976064a094c5cd04720974094835706b248e49cf812ba702098a094c23904ba456437f9381013a098c0cf839f18ad03f605c82070b9a02c4068801d000e15e48b0919522ce0d1c0c9828f22b2073c35592ac817302c4068801d02be001c01885792626204c40f9161232a0d1c0c9974f085e0512058c01d02be001c2bc80b50162098c0d383292b86204c40f826b22cd02c60038289003a15e405882070172113c8b340b983c2575c14740b1800e00740af80310af24c4c0d488132362207c0f0828f232a05c40e68487032500760e380070af202d405c801d021a173415483d116ae0104410881528c6098c8d88d29035a02c200ec09b016a1aac0de861f021a173485c812b24fa588c956825901fa007422891da8173074400386cd0172098c0e280b50136001c3668579036646c40f08031013a204c40f9195025206dc2bc91b103c245e2094c0fd080a05b205cc0070d9a15e405c833f013602d407e818881730e6c35a84ef033653f4b8283992d51012e1b3826502520ad425a93150171001e0fe804b0af2397472b8439000e0abc1b697471cb5001e04b8001000e48a48a788211c5a22b4bdf911a8873012c72b852d1cba38dcb5082af006a390c00380011c6e05c469e8d411c96453c25a83271fa238b4050956d05c70b8c21c404b809e13fc04b8e5d009638dc8a792291c5a2084bdf911b267d012e72e804f09fe012c72d97bf229e38b2025cd3d1a8213fc2bc80970c124f74456885f1042244402586b71c9511ee2de87c90b9a076c956817120a2))) (q (ReplayFast.packedGroup 6 0x3aac2e8912100e23a0a031c3f307fe018c283406580ca1b6c5cb40718d661cc4492907f23ba193c8ed854d2ad2130c84a98212d25007600385390002386c00380b51c323a5c7528c4f06ee3f44745860d0c12208473b8eab20ae007434d974d01f216ac9f88e9e809b110418680fc800f010c00397f10099013e34e8074809b07140058169009a00f400380b5027e49ac027869d214d013e0278006809b06fc0b4800b8016003c2bc80710015001e10e83510af2013400392f903c202ec41090572e9a0bf2003c04d043a3ecc131974d000e04d4481837f0405013603b821d06a215e40b4804d038e00740e2407782d2087403b882120ae01e4ba682630caa0b9a03cc21d00ee208482b80792e9a098a03cc171007a072c19d80b30a9a022410e807903fa06ac084407786a24654894920902ba0224163400b8c1a15e417d8589001620e4b95400781125d34481881f11b60aec03b919520d644a4815860703fe053c0f087cd000d01e662782f8809b0134007807180264902027c043066a01c41318135201206c43dc85790c4a18ac01e92f924b204340df927d00f2085c22180ab068e0d5c1ca8449009e48e495788210b723fe48678c4d174e090cb6b4079866a189490f803d24b204340df927d088649ac03c854d240a0b7491c4079a1a20c2c3ad40758e6607ba038cfb30085013e93992f8809b079422686f680870004049401d8086007417c913d03f9012e0228070803b0114021801d0002024c34f85470a96012c33e91470f9a0134027821d305a01c61a8940c809f03ac27c813a809b074c27f8001012615e40b4844d1042118407590848097010c00e819d0d3e429c109820902d2012c0e985dd0a660522025c60d0002024c04b933f10425fc42304043803a1a7c00097bd0abe386402286b71d2e0d443958043281a18343e68e770412317200ec001003a012c04992d70439012e000801d1eb21adc74b401d86ce0f3c7fa8001003a3d6470c8e770c1a010e000818d06ee1b3c752852d287500761b3800101260be40e58eed189e0422003c581016d000600e80430002001c30c904f0f5e34140cf829d00960cbc026809d00623942026c01d0086000400386191a0a067c82787af00960cbc14e807110260a2c00080070a4614b4b588f7280970004003857d0142206c33f870f0e4e5c22021c00103fa0004003801d0d2617340218579043a012c409881f22ce078402690b902d2079483a81c4809b20544098001000e079c0fd86930b9a18642bc85230a66074c438935302560cb42a397570755012e8558c29065e0424b638262808715e41a883270f3e0004003801d0c3207f41938d05209e067c3d7802f81423edc9b8401d803a0004003802f1c96396c6a08d3d096a316419386c1020e0c249e383c2805f00740008043000e026c05a8045006232ec04f8dc11b8a487c025829b005e434402682b72e1e0e2a026c001008a00c465d809f0af2001c04d80b51026207c8b08347212a10bcb43814520ba03e2025c045006232ec00080070136025c05a93152d0e204c07c8ff530323be47d48f62808700740218045006232ec10e4043803a00040a0804b027900be29c869b0d965a2c0b884648057010c2a5915c803b0004003802f0e6a457434d90a7003a01346f7854d2e0214e490f804f00f2029c00080070d3615f439a915d0a9619e42e890a71bde010c2bc8e5b1ea63e0c0228c29065a00ac4098f0b113201d2053c4c90cea1a6c29c87352e0245742a6921f214e013c05380af85d60b741d09698814f48e489140798002001c017873522ba152c34d857d0cee17741e485df0a720e5cb80854d214e01e416e83a10fed01e61188f2f073a5d7c7cb404f8e6a09fc198804105e601e48ac96b31cc60b74b8c86cb0d9240441eb844b072d013600e802f0d6e3cd2017c1d1003b007400081fd000200bc02697e71c59013635b80011c6d00be00080070d3615f431290a5077615e435b85390e6a16842a680a7005e013c04e804d0372204a017cd3f005e00d4721810d2fca0cc417991591cc60f5c22440a7835e06cc251404f809e13fc00080070d3615f42bc809d2436204c0f0889921b6174403ac5150d9e189434d857d0cfa1cd429c83bb0b7652fa026c0011cad007600e804d0002001c7fa8031012e05a430693131026581cc0c81d2809b1adc00ec075003a029c2bc83cd2362078401882771026207c00080070d3601341998579103e458444c8001000e15f40188045012e13fcb0390db0c1a174439a96c70a2a3bc438b832d211218bc68540a78af200c413b8813103e45841e691b103c2226400080070d3615f40228097009a13fcb0390db0c1a17440578f00809b0004003869b0afa029c94a804d1e61029e34d857d1e0e0136296846b228d007600080070d3615f401880450af21894b8780a7236202740f08813297e603c33c881f113217448b08737016215e48d881eb00620274409881f22c20d541a98001000e18940f086790ba210bc40b880d1036222433f867d301e011400e8de11bba3dcc3dc832f009a119a00ec579113200040038625077601149a985150a460072058c0311e563cc4057c2a12809029eb8781af03663caa03ac001013602d407d80310af201d413b8813103e45841a382b9006209dc409881f103a0f3404d826303be) (q (ReplayFast.packedGroup 6 0x2240e2826309a2029404983230342065c02a8039082a0f2c056810907be0f5c9c090d10852206c1499094815b021406d8089038a098c26880a501260c8c0d08289051a206c444847508da1ebc2178c572755027e191808501b602240e2819700aa00e420a904d03c207a404f81c681570f5487c8024813f027ca8b40a7810a036c10e40a5a8ce021204fc05506c60d84142409786460292046c1c307662cba042c0010369019e0e28067043901de7f1809280e30d741534067a2be0d72031c35d040501662c280cd0196078492e802107260f5495440578d3a08440b8936a808b0004b038ed8805f0c9c0174005800a011402b80011da6538c10740578002011406d9711010901160008141000a393c7138045006f038c1d840059cb600140e880372cf2012a01bc1d10e5600dc0258f5321c60d1c29e872b1d523f8c90782d5103619fcb408fc48097000476e40378002519c0428d8b1b1a4fdc76b80370046016402b804b0e6214c4074853d0b4a2e242a98f2f00c64452025c001010a13440254063896e0e3c18c403780020214897819f1dae03a429e8037011a022c16a815100c616a434182611d8613441c395ff0495018e00087310109012ebde8ec2808b1ac40a040438afe035c2af85a6800f102422c8d38800b000418d8005000e02147da83271cdd001e193831b03a23ed45f7842121c6434c6b7832501e23a8a002c0010282389c18d83270642387c7f88e4680030114021855f0002001400397fb1f15011600080708087019c000c001008600147558f610125010e86b8045000a012c0218f7903ba44bc72e4043809601140218367000a39741e785311e6e03647c2404b800a071a022c043000a01147bc83250e560d448ca804b1042209c3e6905710ce43d41c184cb00ee080c355806280ef010c00280451ef20c9461682d5031a1b3c03ac53900f10116a358043000a313c7aa4043814e011419a804325f6011600080450086023c0028f611d39011600080450125016e1db85fc808b00140008eab008615742344043812e019a002c00500ea46544138867189e0d4402d804500863d642af80071e6a3d4c61e834080b7173402181d9013e011600283670caa01d40218069016a01c401e8fe90b9a1aa408081712e86588cacb85fe808701d400280010e560d448ca882710ce010c0338cdb1d3e43d429c84cd1d0500160008077012601dc0538075008a19540038001016a3aa42e697bf08ee15741548e771d06184ca688821104620d44068cdb0e6e3a7c9da81a31d4a061c183842f000a14e449293e10aa6016c0a896b308f25a42053c07700023a5a03bc0770016025a04fc6a7228a437204bc0771f96001c7b3407780e235a410e407580ea025c03b8007013e0504612820e813f025c03b803d00ea07647f4809f01ce087204fc56124d604f204bc07700ea3f2c04b81d9225e392a04bc0771f9601d4003838d2d0d01de03a8007000201dc04b8e9b2e22387a04bc077000202b470c4077800e0004126820c80eb000403a8e19029a019a03ac367000e02d403b809700ea0dc204bc3670caa0f3c112407780160d443958f5900ee0b1c2bb80071cb63ed4074971506360b5495f40778abe001cbdf944f01d2396a03ac36705f101c600381d080cf001c0008ea880c741cc3f9404d8e621fda008d1451249002e0ec87312e61001e00380111f96013403a8071000e00442af8135001601dc62780631ef2019c61e8ef680f31cc437d406780ea013409a807100c6019c7bc4077800e00442af97fb009a01d4005813500e200447bc8fb3000e00449fb8e3280eb018c7b48071809a01c403a81bb1ebd01d60038389002101c600386b1009a07c4894882906a21a1c304807114de1622038c0070d621824026868703e244a44148655045e02d40388a070b1101c6262928d06c9019e7d9801080c7001c2be90dd0021013e2af981a809b00440268f59000d0136033804d000e00442af804f2ff63c8a027c06300ce001c02780110abe313cbfd8e3c80cf1824026804f000e00442af86b10e6214bc031837704e638e2031cf27000e3f2c008404d80220ce413f804d00ce0c4a026c06304fe001c008855f1dda0ce401f80ef016a019c18b818f0099019e00380110abe310a031c007002202d40278da7003709fc2af8eed067203bc6cd803f187a018c86680671d1a4854bd990c50562006c1b282cd0555019e86887010596171c08791e725b2051c2ed806707fa43dc5f3406398865f02027c011000e007607496868023001c35880112e22013c00080b51ac6359c74b85790e620d4409a8e9f00c63aac942816b2cfa5e9488a8fd1003a209c367891729fd018e39586090d0e07c457785f6809f001c00897bd00023a0a00ec7312fb5004600e80070d6e00047418011009e00047554011803a001c39a8063000218240dd83c100223a7a027c001003a358c003802b003a001c39a85390d362d9485380011ac6013c2be854b00e23e5c37d97030d7a1534b8086b7016a088c82283970cf23cbc3e985d90eb61b2c05740718bbe1df4a5a402b8e6a14e434d8b65214e013c2be854b07763e5c37d97030d7a1534b80802b021a3cbc0768041015d00463e684ef0021007600e80638002386200ec007003a0194296857b197e00046b18e9700c60634367943b0a32) (ReplayFast.packedGroup 6 0x1902014c3250439002602c81c50026024c07e821d0202098c08c802900120c8408495e707b61bb4862402983ae02040fe82d505b204241a183db0925002602c81c7038a03f407f816903d2087401481d1034a1a1c0808263075215d48b897f7034a004c04981d707f60204042834706760ba400480b317ea0f54ace4029838a004c049805901fa00a4080c21d0752071c07f816903d202040fe801307f6024c19284d12aba07440ec92fb02020e1c16c8339021104060d181e90c2621844328835108e06147ab960a81ff004c049939302a255940e8821d038e18ec17e40598026024c0428059010503f6042801300e7457c04940598026024c042890500b2075c03940d58026024a041d15f043901ce02c81c50026024c040829503b2074202cc059038a004c0498081052a07442b0925e80b31cac0e2816900b201cc009809301fa0352028c8b31072020c01f82e904fe02fc02840fda88215341a18085032e0674851825724720afa06ac1d102d2183404c801301260424190808103fa0b640e8869d06762f8460d89db17ea1ebc3ed93090dce308438d8c1880e7004cac2809280b3004c04981a503460744014c26307f651b2009c0850102026c009821d0052071c03981c5020601640cf81a1111605a2039c013043a02040fe803101aa01cc13140d5810a00a402b81c680e70354039881a81ab0c8c05191f501fa05a2039c91710ce19fc009821d0646035401481c7010207f40428813113203fc0b481a702021a643e6982d1f8a00bc39283810e421d9c2b880728203004c10e974d03a103fe01481c70d4a021496485d10b0a1894a3e8211010207f40cb819d2db612e40e991b90092148c92340d58026087404081fd22ca206c33f8813013600a40e38085068e5c5c0e98031012a1cacb0393710c0e1ebc06a81d1280a18c4306826300b205a479e81c481ab00a40e38013043a021434b864d0c92067c2a68059038a58ec34c81d5037a008c88240778caa148428d86e501a900a6009821d010207f48b2881b0cfe204c1938031012a079c0fd802902d2184c03b80ff03a204042ba93711f8a45c443c81450ece1ec40fc85030a0245aa080c21d077e459207fc013043a01640e286ab043a02040fe8ce122c901de0b48197033a02140cf81a10352069c0e281d104c61aac828962108f611741ea95d70c96428c83440298026087432a83a9010207f407f8029038a06bc0d6839103a100a604d8085040a03f41319639005204241a382d900ed03fe009821d010207f48b2881b0cfe01640e280ff037a1aac65e864c81ff02141028655043a074435a974d26e2098c3d78029033213c4acf8cc681fb02140d9889703a1004e04d808500260d740e2401381fa05a404280df0202098c19781a72702204c07f8fbb010a58fcb31801312e6074c216924e8203021406f80fd02d202040fe8031033a13b427981c7020240140e841018c2615d404a808503524c4c4099607080e45c207ec09b010a0d7407e81c481ff5b7c0e340fd832e021406f825480cf019c04240fb81360d740424059864e026c04081fd2b8608bc1b3810300b20064020810905b202341a3872b1fbd02364098095010a4cb406581d30b0a13fc17881c70b2a098c9318cdb03a1016604d808103fa570c40d88670cfe204c1178367020600c40428e55305a3f14360805904fe4f1c13184d12e9a43d42ca81d1068e0b54046932d2b5648ec0b481d307ae104407d96f1038d01661b3808103fa570c40b880d305a0214117809b0206395440d8867102602540cb819d02120b64a2b85950702098c1a3932d03a61004b0381510486562c02c8cdb04e2074207dc197033a021492e88c5038e598c0b4400180023b1a078c001040103ae0008d7c81d300046c340e780023612072c0011d7503660008ec481a3000471140bb80023b2205cc0011d7d02de0008e6a816b000476a40b180023892057c0011d9902b60008e288157000476f40a780023b6204fc0011b0501ae000806a811345f40c181d1020a4892040c08501b602240e2808500aa029404080ab01b602240a681df022e098c053809f0646043401c8175025e0f2c0348005033e1344137881b1032219c444884708da11d43cd81c7085e134419181df0302067c34383a3049607840f981ed2a9e10d42a88883019e20b41a3815b08360df2055c08103b6027c040819f014e021402a81970216042401a831f051a206c4098851015a05a401c8175015e592c05540af810a036c04481c5012a0154016810501224d8c0e340ad814e02040cf80a5013e021406d8089032e042c084828d1036245c33f8813063e07140ce8069000a025402a982d1f8a1b0429f80ad015e0d1c1b1807702fe0b5430295bb0d3a1b3cbf581c6815f22c412381c70aea1a1c32e93dd03a502b6042805506c20a0c17682d30db6091c0e993dd038d02ae13d922d2799027e0528092812301a400292850c1a581c0e94081810a015401c95bf082a488c013810f032e02040ba812d07ba43440554081814a024c04280db0112071491881690342029c0cb9223021e0414013805500721054adf806904c60c8c268809f000a02b4096815102e643e4ad58081015e0424146881310323eec4239251048a02440e340af84c605a4049808501b603949c086c1305a419a056c08501b6)))) (q (q (ReplayFast.packedGroup 6 0x1acc0fe405b83fa5c1c05840538d6207f2028c55f0afe086c8808303061e0332027c57f01ae4d6a01bc1c9006e45740e480372e02014c29c854d009e0fe41f683c7078a01449be807880a7038c0734051806e0724b8085390abe152c3ac83f90dba4ddc2ee82a52089013e01b869b039215f41fc8b71250a14ec2d08f2f00fe01ec83e40378d62013c6e0803701cd013e35883f70eaa1f640e4804f0afe010c29c97090b5203846b181c91bde368c0d7977d005d013e027836707ee1ac43aa87d903920fb4026819100a6353a027c3110d620fdc3aa87d903921d2c026819109e21f2a01fc095038e074c31c821c806b15f42c28084803b1ac4026401b810a002e0058035003600fc190801d05b20fac1c480b4803b007401a801b007e0c84395800b0abe0e2406890812ff602b201fcfcb015d006e01f805101de00fc027801d01d6006a027c04f007e01467e580d8807f0e2401a800b017604e405a4033864200ca005c00b009500d67ac80b8803b0074042403380666072015c32507d5005e2ae855f0a96012c05b8017036606a405a933d01c9005e00b80b901e602c42af80b701ee02bc8b2881b0cfe1574025859b0b32009e05b802709e25d3405a4017802e039c2af80b70aba012c2cd8599045e00d434380ab007e02c407c92f310323f5402893e10b721904306802b01c901463d787b92e3a02d201fc55f016e03d405783270142204c2ae804b006a1a1c0559285014e00ee04a84df005d00d62af80b70aba012c2cd8599006a1ebc3dc80b5007603d405783270ff21cacaee8c64807708bcb8e80f8806b005c2af80b70aba012c2cb8599006a02c497988191faa441c321403581ea02bc19380a110323f545b48642802f157c05b855d0096005c0558609006a05c405c8687007647240188175016100ee2ae804b002e02ac304855f016e16642cd817101721a1c08880b5006a05443d787f9099613bc12580af108a0c9c8ef4035835e05c405c401782e2157c05b855d009600d401d84cb017206bc0a881e10976525c1228845102a4bcca3b80b101ea005a01dc0350abe157402581710b36165c2cc854b0a8e451c33c80a70bda05d42b880b9016e02c407c92f300920e9c409889900b500d60b880b90abe02dc04a855d0096166c2cc854b006a02bc07a80b125e6204c0f7803b01ca525c3069147008900ee073802a806b157c05b855d009605c405c81af0b36166419380a1005b206c33f8027997a1fe2012d54d029500862238349063a023a004c0210212009c049802d187a00840848027012600b40e280ff03a21534ae680a9004a074c27f857100120d0c042890502d202640d2860d00a1002601281d309fe009c04981c5001216e4010810901fe074401695cd0a96065c0ce8085038e1a1c2e785c7006a05a4b1f8132806b00fc08692f72b7202f41404025804e024c0e280090b72008408480ff03a200b401295cd0152152c2a3803f010a065c0ce9281038e1a1c01a956702d2043497b9181268d00d60e3808500c2234445880770ba217b4b39956d02d100b60138093010a020c0108109004e024c07f81c503a20a5485a8084804f071401381fd005a4bcc07f81d0805b00242dc81c510323f5401681d30b9a02140e895412502071a016c1c5001200d401680852f220c9c10e4035835e03f2016c02d006a0872016c021021200b413183db038a009c0fe809b00120d9c081833716522d740908b1b02aa2db201ac0fb038900b60e2809b010a00b41ae821c805b071401381fd0012109440d867f2e9a03f2013c0210212002404281c501b6015401d821d006a098c191827f077200b40b4811b305a4e042ca881b05aa009a01ac085032e042a013d2df21c10086010802586ce019a010c21d01020084049833b014a07f416c8289038a0c8497d80931f6605a419d8447010a07440d283fb03ae2fd405990a3060230741ea893b181d008610e8081001207140cb819d010a00d418f81010146206c4338021068e0d84012982d0706132c013814302d1009e18f8101006a028c01787af010a0d844098095032e067420881c70122076c34b9617024a0f5492e8286804b00841a3821d038a0c7c0408101006a028c40d886703fa0b643958380804308740e2831f0102040401a80a310323f5440b880d1036219c14480090b7202140108559305a00940308055080607f4a2b933d048605a42e692e903a1009601085590aa608740e2831f0102040401a80a31026026c04a8009032e067404280cb02064cf40b48411038e123c048402181020714144821d063e040401a80a3102e203401080250632009cb998813013602240fe810305b20232044c095032e0674042814302d210440e380912a2e076c60b4025843a071418f8081020200d405188131f76026c042842f087605a4a9b81c70b0a032c067810303c20222010c21d010a008400c802300c201541898319004a100c24190d8820306840d781692a5a0742040c08100cd03fe2e680088103002404080fd8b9a0742040c263010205a430681c5036200242dc82ee810302040428905038a071c3438263001216e4218408184c60c7400485b9038a02140498035035a028c40d881911123f542e681d102f2071c04081692bf610bc1514081838a074418e81ad006a028c40c8fd5001216e430680598f72) (q (ReplayFast.packedGroup 6 0x1ac49f18737002e14ba019c8a1045900be7fc91110ff100a610f94b4804f15f411087d72a5d007e1f884271e5d000e00f8029000602ba00fc01f004d008600b980a803f000c0108f59016e459440d867f003d009e00180212f7a02c200fc0210d46007c0018731004d00a635b8020803f007c7b080218006021200fc0030095006601880048007006401b800280330674001c02900060844352962b216e161411786550bbe5b8401785ed0bd64f940698019003e00843c98931125624cc49a88a7203a23ac8108235193e2ebc01d822900da3214c1086ed1946014466b8c9b00a6108c6498f99191a0d1422384830065014e1158408807700a401785ed042200643528655045e161485b962b0006177cb7085eb003e00843c9893311d608d45d78c9f126a408449888a7045201b464298210076014627b8c451a7100ee3528211045e335c64d95690ff21f4c6bd8447090a00ce26b84a5192d008632a8585042242dc352962b000600a42ef96e1005e17b42f58019003e4f94069822f194e2ed411a88e911de21b4452902100a241fc66b8c9d00420c042118c95006655a43fc87d30eea191c3e58447090a135c2528c98806708bc3768ca91f32323c1a28087090632ac2598c9880433284643806d0451007e117840b003e08d4474892d00422ed4028841b082e41fc1808cd28043107494193390f1e107c20c8bb10ebe2ea45d58bad07c22eda00fcbaf083e329a00cc2110d4a58ac2c28029005e17b42ef822f0caa006420583e307ca03c442088ef046a007c2739102803f007c692841f17a1007e20b841917ad006610886a52c561614014802f0bda4f9406985df2dc20064001822f0caa00ec3c98933126a200c4759021046a007c6ae8bd109524c8c26d84470066008404b403b84221a94b158585005200bc2f685df045e195401d8053003e3492029cbd7026e12a4078883f105a056201dc2110d4a58ac2c280290bbe014483f803a80a30fc41fe9102807700a401785ed0caa08bc11a88e7107a23a4416803b01e212a40ac8bd2807700a401785ed0d4a1954117823511de4084108962b0b0a4f9406996e100060fa409b8bd30f52136c2238325068a2f12019c345178100be014801904221a94b158585006617cc01793e4806700a4352860502fa177c00c82112c5643e4a8e802f81a60352014d2810076006410886a5005258ac33d87d70b0a34e4301852309ee335cb1d805f02de008c33c8621216e07f4b709065000600cc01786e90de21afc28287f8807700a410886a50cf6161433c8621000642dc01d8c45254a464437486f10dde1fe47dc850480770844352962b0b0a00a433c86210c46006485b81fd2dc2000c95291910b9e148c3ad803b1f7200ce360821d0066042201dc6a50422161433c86210c4658ac014867b0fae551495285cf0eb600ec36c935f19ae00be09382d080530844352867b0fae1614b1584b880330844352962b0b0a0384a8e93e500324bfc263802f0cf5006607086a5042258ac9d78585086d000e10886a52c561614001801901c200dc9f2802f28fa00a2017c5f319e500a60708211275e458a00cc19d0032000c01485ed0ba20844352962b216e16149f280d301be001410e809303a615c404a832722ca012440d88130cfe2264b038fc52a7e145430386c1005d00ee27384f726be34e200fc4e7003d00be3678523296a51f40b040298bba000a00fc4f72205006600c80612dc203548648887087a098c0e9821d03a205a401487b909fe15c4b16401986560352001c2110d4a58ac2c29351260a19e433d854b0c0e1f5c0018019003e0cac97280e101a9007e02f816e803342dc0e48ce303fa059c10580990032018400f825304be00c450f93128033010420a4003805e084435293052dc2006497280e1216e0cac2c286790c0e4d4402b85b904c6000c01d82ef041900ee2dc81fd0006074401882630646028c40c8fd500b100be10886a5260a5b8400c92e501c242dc0fe832b0b72161433c860726a2023c1078157006206a404e88191faa190402b87b904c5006635282110b0a19e42a5867b0fae007c01186230c0e419498293512c56006424e83188033017c0118019017e00bc18b91c5078a51448e9402f866e00bc67181c90fc64f940908274805f16e41318003043a0bbc0e8401f8032034c9d8400580ee001400f81fd016200bc70c80d700760144716860d0132016c725974d00fe240a01dc1fd005e38642af80b101ae007c03b800500b6392c72e872b064a420471b806700f64d52017c077000a007c02d84331c95007e03b800500b6392c0fe80b11ca2007c07080d71c6e38640d7808300761cac017832700a6342c3d7848d18c900ee0fe80b1003e035c70c805b1c960c9c05881fd003e038471b8077000a1a1c72e97e91cae035c70c81af00b6392ca3b803b102501feb0397e91cad007e03b800500b6392c0fe80b100f6020472e80891c320254193808d19e601fc71b8091102647a400f409180ee001402d8e4b0162236c9ee86651cad01fe19380950d0e01fa046c05b1c960c9c04a8077000a3974304857501621a0c0338e3728ee204c45893dd287a395a044c07b03fa02c42bf855f00a6168a040c1fd010216a4041c73103f9020635081fc80ff51dc4c78f1480f714e40fe407783fa15749b380b080cf) (ReplayFast.packedGroup 6 0x64000402d8136176c35880370e62012cbb54009801a000435884cb00121cc40218e83064e00b485540058066001201cc033000100d601a864506f6116a01accb5195a0dcc6594005807200f401a8004809b0044000404b8dae0272020cbd117aa0dec5dd40078082105426382c3000d012603e956d04fa48e201fcbc3177e0dec5dc402180d2016a002c021000900f60ba8004807314f4002403580720012019c059000900be019851280531bd40064027af9e0032012c0572975008602a808a803f39dc74181a503c5000e01a89250a96009c29c8731013e000c3e984e3009a1efc00f806280375be40004013ad0e0002006c00d00da004c03d400d80f65a1c03d803b00ee015c0398059000a025401288990c5601c400d800d00ba581c024857127ba181c306806f0d3601ac05085d10a2a1b3c025869b014a00c401485390e62009c3e9807900a610ac21393e100420704017400d80f600ec03b805700e6016400292f310323f54423803d00de1cc4006403d813e01ea006c1af2a82533c2dc86b10019009603d8813004a01cc01e803b00b201dc9798004807b5a1c03d402580f6006602b9686802f157c00840158002004e2ae801180622492004c00501120006000801103a500060049743002614cc04d85db01221b5c3678003007a006401980110002173c00b819d00f6071c0e8875b0aea005448897eb0e3e0d1c3e68085014e01443f985630825005603d8015000a205482b91652e9a024c1fd802504c500f60048003015100960289416802300240088013802600f4041401381261734009401180f6005400280030a16009400881d0804b05c400184ff03a2024c0e380510396021c304856f02d202649a7959904c50046008803e8003009400040a980220ea2029c053000100a60148000805f0044017404f809e0002013c0270001010e0218000800f001c00040a7a06a0002052cd9f0001028e69c800081434b24000409fafd2000204ed1a70001026e9de8000812f553400040919fd60002047d2810001023689580008113538c0004087910e0002042d32d0001020e85880008103033c000407f817e000202fc05f000101ee008821c80ef004474b407380223c9a038c0111b8901be0088f6880db00447b3406b80223be2033c0c50001018e00884fa80c300441a2405d80223d8a02dc0110601016606e800080ab0154000405781c20002028c0d30001012e10d8000808f085400040458182000201dc0d7000100ce2c18000806315fc000401980c20002008c0110d6e00ca008c0010066456c0088001006604240cb80c28023074c01d800100320cb4144803301be036c0028031002205a49cc966303a2204c159403b8066000c0e3403380121cd4019401b806e402200cc0190e6a000400d801901c643ea00dc019003600ce00080e30afe5c04b7d854d0002038c2bf801106b63f24066802300ba558418c401b8e6a00660398000802f00042fa97c48023000400b86a90022037c10281bd22ed00460088008802f00040088033002e006494080708033006400080110066005c1ae8915054d0066000803b043208540f08011002e00cc13c80c100c6006c304800100c61ccc00c836720123e5c06d800500620d742ba82a71fd614cc36d93bd09ea5e642e883af0d0619bc18d91ff11b900ee00080110066005c1ae96f5054d00ce0bd800080370bfc000401980025e440124017a2be0002008c7350002038c48a800101c615fc00b80110002038c01b857f05b614e4b9d83f50e861d3cb8982f71655005e000805d042a0322008c00101c615fc1af82190199003e5908b1f06f62c62005c3270779000600580850d624f442dc808500165c44bde801b016e14e40008017015e02e400780aa801b114cb3f400b801a00060258011010a5efc2e686a70aba14e4019800b0032336c356843f0e624f842a9857b228a06442fe8115023a067c3d78001127a02743ab881b01da19fcb33400186365f040004033829a012a008c0850b9a1a9c2ae80b703b20042010c287049e08f411f82411759005e042857d0e621a8400b400f864e170a005c0850d36002c29c87350041002e00580031869003600780330036003400780ab000600ec61a806a8077006c05b80fb001e02ac39886a10a72008200bc5a9002e1682010c0210b5100ce05580030171003600d80b7000a00c404a9165064e1cac84390891036204c40b87b50f6219fc4338851101a1c34023805120ee515c16c86c307020d3c0748057052e003484f806f082e0114019803b10e6243c450860b00b101168b2881b10ce1caca2b82d9102e2034018806f082e427c1938381069e19fc38686c310a242243d887b51026421c04a84d7008a224430588a500b3581c11640578062103402b80331001015e20684d7112221b43b74051803602ec05b800522ca206c193872b0cfe1c343609087278e02d2023c34b05ae0e0201dc4d30ffa00ce0a98046801f006c05b800500620254304857500764594193872b2112206c40987b50f6219fc48b960724c61c34b428503001e1404019809f2ee900ce8b2881b10a20c9c83b803323e10116018907728ae0b64403806f0702223420b834f09ad00ee002801b016e02bc01d92f3010a1adc05c403b815e00ec0424033900e00ca01dc0b71026182404a80450a5a))) (q (ReplayFast.packedGroup 5 0x23c017803305aa0d1c00d808d212a01142608443044d0056010803b0079003e006800f006e002e8b283271036219c395800b005e1b0416a801a801300240244003802a007a000c003000100960128000808b0024b464043809e0002020c075000100fe00481f4807b4fbc0004005800a0922003c007010100ee2af8000806f00547544035800a0912019c005070500c60028384805f00141c3402d8e620002011c5390001008601d8000803b14b400040178d620002008c00100120194296802d09c213ac017400f802e0002004c0370001001e0188000800b000439886b10012132c00684d1000a05dc3fb87f90f42001c1b9800f0066108c00882431a3224ec6894011979624ec5e3400f801a001c1bd83790d62132c00287f90fee1e840bb800909a25aa40078011048208ec010801d173a00d401f401d884624ec00e4021976a0114591401d9756011458e4011801e05dc1f7800909a201045eb842312762f32007c3ef0012134412182370082108c0078045194e24ec649400f972624ec5bf4007800a05dc00486b1000e003c121823700a1003e0048bd5164208ec0228bb2800f1ac426580050ff21fdc3d081770012003426880330042108c1218bcf12762f62002c4cb003a132c007800500a6002400684d10d62010c3d080110992001c01e837906e6008c68c8ced127635c468940238012090c0118cf1177a24ec08f8ce8807b001c00484d1008600841218023007a0dac68d8bc91276047c68a403d9a222f0c49d811f19ed008e00a8037045e125c88f81df008e14e45954021801213446968d1712760dac68e8d711a15001e00480071ae2008401182411a2e0dac685402398620dac60d402180120de41b98c0d048233b2003c00909a200841b98007127634641208c32800f001c00440218012008449d8d1d048230e2010c02100110046265800f000a1ac4b54803700620204051802309864d64008402198f2090469640079a26090461140058d625aa4002803105865a1c00e802100fe0114003400f80a6003426586b12d5200dc00487f70f4200cc2638041048208ec121803d009601140338055001d012e0048241047600f401b84cb075a012c03f805587ce0b2491c403d89962c9c0228bed06f62f6a01ac01500a900ce00a8009001a1ac4265803d0482143c019803500ab125c88f96f880670dd4019404b8012090c11d804a80a71ac4063404b97660dec5d440418082012c1bd805197220114652404b990a01145ac4041806e002426582370466010491c805f05920f9c600837b18c900f601e837b06e632da01ecd1706de3372019c36b06f232e2004c0090033) (q (ReplayFast.packedGroup 3 0x3a2c36786c10d7a017c1fe82cf000e078400a80010362000c0048e9e8003008c012802d00863a0c00b8035000a0544343803f00023aaa00ac00d0e5621144249057122e3f141b487228017002c0064011801a004400a801900163a0a008c0150022007c422881522ca1cac00e401f803e004604b8011002a009a00fc72b003e005400ec22f012e003c0168011002e00843438aef15da342c030801d24c6217a010c0970022023c117800f1ef25d34015890d05b221a400e8e92803f023c3958097001e45940d7881b0cfe219c017803305aa0d1c04681e1000a1a1c008801b069a3de200ec04d0a9a007404d85db0bc2) (ReplayFast.packedGroup 2 0x2600e4008800b005a008c0218ea509fe0094741804d0a9600340078571000200ac74f800310c2113499e8e768007002c01680230086003c00680251d0600040158e9f0e5601342a6802f00620e9401440018022002c016802300863a942b880251d06359c006800f05aa0b64020801b1e5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40475 : (runProg 6 (evenMask 217) (s40475,get4 s40475 0) p40475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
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
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h34 h38 h54 h55 h74 h85 h98 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z749,Z4212,Z749,Z749⟩,⟨(R u91 Z1389 91),Z5081,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6572,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z184,Z3591,Z184,Z184⟩,⟨(R u65 Z866 65),Z4432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,(R Z5191 u124 124),Z1533,Z1533⟩,⟨Z2434,Z6935,Z2434,Z2434⟩⟩,⟨⟨Z404,Z3791,Z404,Z404⟩,⟨Z1036,Z4688,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5462,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7343 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z618,(R Z4009 u8 8),Z618,Z618⟩,⟨(R Z1224 u8 8),(R Z4834 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1995 101),Z6128,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7733 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,Z4271,Z770,Z770⟩,⟨(R u91 Z1421 91),Z5101,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6726,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3652,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z920,(R Z4503 u124 124),Z920,Z920⟩,⟨Z1552,(R Z5274 u124 124),Z1552,Z1552⟩,⟨(R u128 Z2469 128),Z6983,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u74 Z498 74),Z3839,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u54 Z1108 54),(R Z4747 u8 8),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1817,Z5733,Z1817,Z1817⟩,⟨(R u55 (R Z2828 u53 53) 55),Z7403,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨Z673,(R Z4044 u8 8),Z673,Z673⟩,⟨Z1241,Z4910,Z1241,Z1241⟩,⟨Z2058,(R (R Z6309 u34 34) u98 98),Z2058,Z2058⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3467,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z793,Z4316,Z793,Z793⟩,⟨(R u85 Z1487 85),Z5134,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2354 u38 38),Z6795,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z334,Z3707,Z334,Z334⟩,⟨(R u91 Z964 91),Z4556,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),(R Z5349 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z7074,Z2541,Z2541⟩⟩,⟨⟨(R u91 Z546 91),Z3876,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1135,(R Z4770 u8 8),Z1135,Z1135⟩,⟨(R u37 Z1879 37),(R (R Z5991 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),Z7463,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4088,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4959,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R Z6454 u34 34) u98 98),(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z816,Z4368,Z816,Z816⟩,⟨Z1514,Z5172,Z1514,Z1514⟩,⟨Z2390,Z6850,Z2390,Z2390⟩⟩,⟨⟨Z388,Z3755,Z388,Z388⟩,⟨(R Z1013 u52 52),Z4636,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1636 128),Z5401,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2676 116),Z7139,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u74 Z592 74),(R Z3962 u124 124),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u85 Z1186 85),(R Z4802 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1940 101),(R (R Z6061 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2948 57),Z7634,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,⟨Z1355,Z5061,Z1355,Z1355⟩,⟨(R u108 Z2205 108),(R (R Z6535 u34 34) u98 98),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z754,Z4228,Z754,Z754⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),Z6584,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z188,Z3603,Z188,Z188⟩,⟨Z883,Z4452,Z883,Z883⟩,⟨Z1538,Z5206,Z1538,Z1538⟩,⟨Z2444,Z6948,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z424 1),Z3814,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1075 85),Z4704,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5487,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 Z2771 54),(R (R Z7354 u34 34) u98 98),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z643,(R Z4017 u8 8),Z643,Z643⟩,⟨Z1228,(R Z4855 u8 8),Z1228,Z1228⟩,⟨Z2016,(R (R Z6132 u34 34) u98 98),Z2016,Z2016⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7743 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,Z4285,Z774,Z774⟩,⟨(R u91 Z1426 91),Z5106,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6743,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z288,Z3658,Z288,Z288⟩,⟨Z927,Z4516,Z927,Z927⟩,⟨(R u27 Z1559 27),(R Z5300 u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z6995 u34 34) u98 98),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R u74 Z506 74),Z3858,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1112,(R Z4753 u8 8),Z1112,Z1112⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z5805,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨(R u55 (R u54 Z2862 54) 55),Z7426,(R u55 (R u54 Z2862 54) 55),(R u55 (R u54 Z2862 54) 55)⟩⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,⟨Z1246,Z4921,Z1246,Z1246⟩,⟨Z2062,Z6318,Z2062,Z2062⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3473,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z801 u8 8),Z4332,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1501,Z5141,Z1501,Z1501⟩,⟨Z2376,Z6818,Z2376,Z2376⟩⟩,⟨⟨(R Z348 u69 69),Z3718,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z973 91),Z4572,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z5356,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),(R (R Z7085 u34 34) u98 98),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1154,(R Z4777 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1890 101),Z5999,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),Z7504,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z707,Z4104,Z707,Z707⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4975,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2150 74),Z6470,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3203⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨Z820,Z4384,Z820,Z820⟩,⟨Z1519,Z5176,Z1519,Z1519⟩,⟨Z2398,Z6885,Z2398,Z2398⟩⟩,⟨⟨Z392,Z3760,Z392,Z392⟩,⟨(R u116 Z1019 116),Z4652,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1644,Z5418,Z1644,Z1644⟩,⟨(R u116 Z2683 116),Z7296,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u108 Z598 108),(R Z3979 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1202,(R Z4807 u8 8),Z1202,Z1202⟩,⟨(R u37 Z1960 37),Z6066,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2952 57),(R (R Z7647 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z728,Z4156,Z728,Z728⟩,⟨(R u27 Z1372 27),Z5066,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2250 108),(R (R Z6539 u34 34) u98 98),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z759,(R Z4244 u124 124),Z759,Z759⟩,⟨(R u27 Z1397 27),Z5090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z6654,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z192,Z3616,Z192,Z192⟩,⟨Z898,Z4468,Z898,Z898⟩,⟨Z1543,Z5221,Z1543,Z1543⟩,⟨(R (R Z2460 u44 44) u64 64),Z6953,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4716,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1787,(R Z5503 u124 124),Z1787,Z1787⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7364,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨Z656,(R Z4024 u8 8),Z656,Z656⟩,⟨Z1233,(R Z4885 u8 8),Z1233,Z1233⟩,⟨(R (R Z2034 u8 8) u38 38),Z6246,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7782,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z4296,Z778,Z778⟩,⟨(R Z1469 u21 21),Z5111,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2339,Z6773,Z2339,Z2339⟩⟩,⟨⟨(R Z297 u69 69),Z3668,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z932,Z4532,Z932,Z932⟩,⟨(R u27 Z1570 27),Z5315,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7004,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u74 Z510 74),Z3862,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1122 85),(R Z4759 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7444 u34 34) u98 98),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z687,Z4064,Z687,Z687⟩,⟨Z1250,Z4931,Z1250,Z1250⟩,⟨(R u57 Z2076 57),Z6358,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z807,Z4344,Z807,Z807⟩,⟨Z1505,Z5159,Z1505,Z1505⟩,⟨Z2380,(R (R Z6829 u34 34) u98 98),Z2380,Z2380⟩⟩,⟨⟨Z380,Z3742,Z380,Z380⟩,⟨(R u91 Z982 91),Z4588,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,Z5366,Z1620,Z1620⟩,⟨(R u55 Z2606 55),Z7110,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u55 Z1158 55),(R Z4785 u8 8),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1895 101),Z6030,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2939 121),(R (R Z7523 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,Z4116,Z711,Z711⟩,⟨(R Z1331 u10 10),Z5005,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2170,(R (R Z6494 u34 34) u98 98),Z2170,Z2170⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3570,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z825,Z4396,Z825,Z825⟩,⟨Z1524,(R Z5180 u124 124),Z1524,Z1524⟩,⟨Z2406,Z6896,Z2406,Z2406⟩⟩,⟨⟨Z396,Z3775,Z396,Z396⟩,⟨Z1027,Z4660,Z1027,Z1027⟩,⟨(R u128 Z1648 128),(R Z5428 u124 124),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2692 116),(R (R Z7310 u34 34) u98 98),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z3988 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1208,(R Z4812 u8 8),Z1208,Z1208⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6082,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u57 Z2956 57),Z7662,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z733,Z4172,Z733,Z733⟩,⟨(R u91 Z1380 91),Z5071,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),(R (R Z6547 u34 34) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z4256,Z764,Z764⟩,⟨(R u27 Z1401 27),Z5097,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R (R Z6721 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z906,Z4488,Z906,Z906⟩,⟨Z1547,(R Z5255 u124 124),Z1547,Z1547⟩,⟨Z2465,Z6974,Z2465,Z2465⟩⟩,⟨⟨(R u74 Z491 74),Z3825,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4735 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1812,(R Z5569 u124 124),Z1812,Z1812⟩,⟨(R u55 Z2815 55),Z7383,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4035 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1237,(R Z4892 u8 8),Z1237,Z1237⟩,⟨Z2052,Z6262,Z2052,Z2052⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3449,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z784,(R Z4303 u124 124),Z784,Z784⟩,⟨Z1476,Z5123,Z1476,Z1476⟩,⟨Z2348,Z6784,Z2348,Z2348⟩⟩,⟨⟨(R Z323 u8 8),Z3691,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z936,(R Z4544 u124 124),Z936,Z936⟩,⟨(R u91 Z1584 91),Z5336,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7057,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1127 85),(R (R Z4765 u8 8) u124 124),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5982,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2915 57),Z7453,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z699,Z4077,Z699,Z699⟩,⟨Z1254,Z4937,Z1254,Z1254⟩,⟨Z2117,(R (R Z6364 u34 34) u98 98),Z2117,Z2117⟩,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z811,Z4355,Z811,Z811⟩,⟨Z1510,Z5164,Z1510,Z1510⟩,⟨Z2385,(R (R Z6840 u34 34) u98 98),Z2385,Z2385⟩⟩,⟨⟨Z384,Z3749,Z384,Z384⟩,⟨Z1001,Z4608,Z1001,Z1001⟩,⟨(R Z1630 u64 64),Z5383,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2624 116),(R (R Z7128 u34 34) u98 98),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3930,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u85 Z1176 85),(R Z4792 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z6044,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2943 121),Z7533,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4128,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1348,(R Z5051 u124 124),Z1348,Z1348⟩,⟨(R u108 Z2197 108),Z6510,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨Z172,Z3577,Z172,Z172⟩,⟨Z829,Z4416,Z829,Z829⟩,⟨Z1528,(R Z5187 u124 124),Z1528,Z1528⟩,⟨Z2430,Z6923,Z2430,Z2430⟩⟩,⟨⟨Z400,Z3783,Z400,Z400⟩,⟨(R u116 Z1031 116),Z4672,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1652 128),Z5441,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7333 u34 34) u98 98),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z608,(R Z3996 u8 8),Z608,Z608⟩,⟨Z1216,(R Z4822 u8 8),Z1216,Z1216⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6114,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u121 Z2980 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z740,Z4184,Z740,Z740⟩,⟨(R u91 Z1384 91),Z5075,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),(R (R Z6551 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z751,Z4216,Z751,Z751⟩,⟨(R u91 Z1390 91),Z5082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6577,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨Z185,Z3593,Z185,Z185⟩,⟨(R u85 (R u65 Z868 65) 85),Z4436,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1534,Z5192,Z1534,Z1534⟩,⟨Z2435,(R (R Z6936 u34 34) u98 98),Z2435,Z2435⟩⟩,⟨⟨Z405,Z3810,Z405,Z405⟩,⟨(R u85 Z1070 85),Z4692,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5474,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u54 Z2764 54),Z7344,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z639,(R Z4012 u8 8),Z639,Z639⟩,⟨(R Z1225 u8 8),(R Z4845 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1997 101),(R (R Z6129 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7735 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,Z4272,Z771,Z771⟩,⟨(R u91 Z1422 91),Z5102,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6737,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3653,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z922,(R Z4504 u124 124),Z922,Z922⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨Z2470,Z6986,Z2470,Z2470⟩⟩,⟨⟨(R u74 Z499 74),Z3840,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1109,(R (R Z4748 u8 8) u124 124),Z1109,Z1109⟩,⟨Z1818,Z5734,Z1818,Z1818⟩,⟨(R u55 (R Z2829 u53 53) 55),Z7406,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z674,(R Z4045 u8 8),Z674,Z674⟩,⟨Z1242,Z4914,Z1242,Z1242⟩,⟨Z2059,(R (R Z6310 u34 34) u98 98),Z2059,Z2059⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z796,Z4320,Z796,Z796⟩,⟨(R u85 Z1493 85),(R Z5135 u124 124),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2355 u38 38),(R (R Z6796 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z335,Z3708,Z335,Z335⟩,⟨(R u91 Z967 91),Z4560,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z5350,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u54 Z2548 54),Z7076,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R u91 Z548 91),Z3878,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1138,(R Z4771 u8 8),Z1138,Z1138⟩,⟨(R u37 Z1881 37),(R (R Z5992 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),Z7474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4092,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4962,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R Z6455 u34 34) u98 98),(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z817,Z4372,Z817,Z817⟩,⟨Z1515,Z5173,Z1515,Z1515⟩,⟨Z2392,Z6851,Z2392,Z2392⟩⟩,⟨⟨Z389,Z3756,Z389,Z389⟩,⟨(R Z1014 u52 52),(R Z4640 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1640,(R Z5415 u124 124),Z1640,Z1640⟩,⟨(R u116 Z2677 116),Z7140,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z593 74),Z3966,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1188 85),(R Z4804 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1957 u98 98) u118 118),(R (R Z6062 u34 34) u98 98),(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,⟨(R u57 Z2949 57),(R (R Z7643 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z725,Z4144,Z725,Z725⟩,⟨(R u27 Z1363 27),Z5062,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,(R (R Z6536 u34 34) u98 98),Z2207,Z2207⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z755,Z4236,Z755,Z755⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R u37 Z2281 37),Z6606,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z189,Z3613,Z189,Z189⟩,⟨Z887,Z4456,Z887,Z887⟩,⟨Z1539,Z5214,Z1539,Z1539⟩,⟨Z2450,(R (R Z6949 u34 34) u98 98),Z2450,Z2450⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3816,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1077 85),Z4708,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),(R (R Z7356 u34 34) u98 98),(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z644,(R Z4020 u8 8),Z644,Z644⟩,⟨Z1229,(R Z4869 u8 8),Z1229,Z1229⟩,⟨Z2028,Z6146,Z2028,Z2028⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7754 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z775,Z4287,Z775,Z775⟩,⟨(R u91 Z1428 91),Z5107,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z6764,Z2329,Z2329⟩⟩,⟨⟨(R Z294 u69 69),Z3661,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z929,Z4520,Z929,Z929⟩,⟨(R u27 Z1560 27),(R Z5310 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2474 108),(R (R Z6996 u34 34) u98 98),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u74 Z507 74),Z3859,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u54 Z1113 54),(R Z4754 u8 8),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z5841,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R u55 (R u54 Z2863 54) 55),(R (R Z7434 u34 34) u98 98),(R u55 (R u54 Z2863 54) 55),(R u55 (R u54 Z2863 54) 55)⟩⟩,⟨⟨Z681,Z4056,Z681,Z681⟩,⟨Z1247,Z4924,Z1247,Z1247⟩,⟨Z2063,Z6319,Z2063,Z2063⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z803 u8 8),Z4336,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1502,Z5144,Z1502,Z1502⟩,⟨Z2377,(R (R Z6819 u34 34) u98 98),Z2377,Z2377⟩⟩,⟨⟨(R Z349 u69 69),Z3719,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z977 91),Z4576,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,(R Z5360 u124 124),Z1606,Z1606⟩,⟨(R u116 Z2582 116),Z7090,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3882,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u55 Z1155 55),(R Z4780 u8 8),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1891 101),Z6006,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),Z7506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4107,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1307,(R Z4976 u124 124),Z1307,Z1307⟩,⟨(R u108 Z2155 108),Z6472,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨Z151,Z3564,Z151,Z151⟩,⟨Z822,Z4388,Z822,Z822⟩,⟨Z1520,Z5177,Z1520,Z1520⟩,⟨Z2401,(R (R Z6891 u34 34) u98 98),Z2401,Z2401⟩⟩,⟨⟨Z393,Z3762,Z393,Z393⟩,⟨(R u116 Z1022 116),Z4656,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1645 128),Z5420,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2685 116),(R (R Z7297 u34 34) u98 98),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3980 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1203,(R Z4809 u8 8),Z1203,Z1203⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6070,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u57 Z2953 57),Z7652,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z729,Z4163,Z729,Z729⟩,⟨(R u27 Z1377 27),Z5067,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),(R (R Z6540 u34 34) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z760,Z4248,Z760,Z760⟩,⟨(R u27 Z1398 27),Z5093,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6656,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z193,Z3618,Z193,Z193⟩,⟨Z899,Z4472,Z899,Z899⟩,⟨Z1544,Z5240,Z1544,Z1544⟩,⟨(R u108 Z2462 108),Z6954,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u65 Z450 65),Z3822,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4720,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7365,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z660,(R Z4028 u8 8),Z660,Z660⟩,⟨Z1234,(R (R Z4886 u8 8) u124 124),Z1234,Z1234⟩,⟨(R (R Z2035 u8 8) u38 38),Z6250,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7803,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,Z4299,Z780,Z780⟩,⟨Z1470,(R Z5112 u124 124),Z1470,Z1470⟩,⟨Z2341,Z6774,Z2341,Z2341⟩⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z933,Z4536,Z933,Z933⟩,⟨(R u27 Z1571 27),Z5316,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2479 108),Z7010,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u74 Z511 74),Z3863,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1123 85),(R Z4761 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5966,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7445 u34 34) u98 98),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z691,Z4068,Z691,Z691⟩,⟨Z1251,Z4933,Z1251,Z1251⟩,⟨(R u57 Z2083 57),(R (R Z6361 u34 34) u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z808,Z4348,Z808,Z808⟩,⟨Z1506,Z5161,Z1506,Z1506⟩,⟨Z2381,Z6830,Z2381,Z2381⟩⟩,⟨⟨Z381,Z3743,Z381,Z381⟩,⟨Z985,Z4596,Z985,Z985⟩,⟨Z1623,(R Z5370 u124 124),Z1623,Z1623⟩,⟨(R u55 Z2613 55),Z7112,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z570,Z3914,Z570,Z570⟩,⟨(R u55 Z1167 55),(R Z4786 u8 8),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1896 101),Z6032,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2940 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,Z4120,Z712,Z712⟩,⟨Z1344,(R Z5009 u124 124),Z1344,Z1344⟩,⟨Z2181,(R (R Z6495 u34 34) u98 98),Z2181,Z2181⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3572,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z826,Z4404,Z826,Z826⟩,⟨Z1525,Z5181,Z1525,Z1525⟩,⟨Z2418,Z6917,Z2418,Z2418⟩⟩,⟨⟨Z397,Z3776,Z397,Z397⟩,⟨(R u116 Z1028 116),(R Z4661 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1649,Z5431,Z1649,Z1649⟩,⟨(R (R u116 Z2694 116) u124 124),Z7312,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3991 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1210,(R Z4813 u8 8),Z1210,Z1210⟩,⟨(R u37 Z1971 37),Z6084,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),(R (R Z7688 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z734,Z4175,Z734,Z734⟩,⟨(R u91 Z1381 91),Z5072,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),(R (R Z6548 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,Z4264,Z765,Z765⟩,⟨(R u27 Z1402 27),Z5098,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6722,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z911,Z4492,Z911,Z911⟩,⟨Z1548,Z5261,Z1548,Z1548⟩,⟨(R u108 Z2466 108),Z6976,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u74 Z495 74),Z3830,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1095,(R Z4736 u8 8),Z1095,Z1095⟩,⟨Z1813,(R Z5581 u124 124),Z1813,Z1813⟩,⟨(R u55 Z2823 55),Z7399,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4036 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1238,Z4904,Z1238,Z1238⟩,⟨Z2053,Z6270,Z2053,Z2053⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z787,(R Z4304 u124 124),Z787,Z787⟩,⟨(R u85 Z1481 85),Z5129,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2350 u38 38),Z6787,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3692,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z5340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2497 57),(R (R Z7058 u34 34) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3873,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1129 85),(R Z4766 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z1862 108),Z5986,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2917 57),Z7455,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4945,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2138 u34 34) u44 44),Z6378,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z812,Z4356,Z812,Z812⟩,⟨Z1511,Z5165,Z1511,Z1511⟩,⟨Z2386,(R (R Z6842 u34 34) u98 98),Z2386,Z2386⟩⟩,⟨⟨Z385,Z3750,Z385,Z385⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨(R Z1631 u64 64),Z5388,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2630 116),(R (R Z7129 u34 34) u98 98),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3934,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1177 85),(R Z4795 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6054,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2945 121),Z7540,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4131,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u74 Z1350 74),Z5057,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2198 108),Z6512,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z173,Z3578,Z173,Z173⟩,⟨Z830,Z4420,Z830,Z830⟩,⟨Z1529,Z5188,Z1529,Z1529⟩,⟨Z2431,Z6924,Z2431,Z2431⟩⟩,⟨⟨Z401,Z3784,Z401,Z401⟩,⟨(R u116 Z1033 116),Z4676,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1653,Z5443,Z1653,Z1653⟩,⟨(R (R u116 Z2698 116) u124 124),Z7335,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4000 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1219,(R (R Z4823 u8 8) u124 124),Z1219,Z1219⟩,⟨(R u101 Z1985 101),Z6122,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2981 121),Z7697,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z742,Z4188,Z742,Z742⟩,⟨(R u91 Z1385 91),Z5076,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),(R (R Z6552 u34 34) u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,Z4224,Z752,Z752⟩,⟨(R u91 Z1391 91),Z5084,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6579,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩⟩,⟨⟨Z186,Z3596,Z186,Z186⟩,⟨(R u65 Z872 65),Z4444,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1536,Z5201,Z1536,Z1536⟩,⟨Z2437,Z6937,Z2437,Z2437⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R u85 Z1072 85),Z4696,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5479,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 Z2766 54),Z7347,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z640,(R Z4013 u8 8),Z640,Z640⟩,⟨(R Z1226 u8 8),(R (R Z4846 u8 8) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1999 101),(R (R Z6130 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7736 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,Z4276,Z772,Z772⟩,⟨(R u91 Z1423 91),Z5103,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R (R Z6738 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z285,Z3654,Z285,Z285⟩,⟨Z924,Z4508,Z924,Z924⟩,⟨(R u27 Z1554 27),Z5294,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 Z2471 128),(R (R Z6992 u34 34) u98 98),(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R u74 Z501 74),Z3841,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u54 Z1110 54),(R Z4751 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1825,(R Z5735 u124 124),Z1825,Z1825⟩,⟨(R u55 (R Z2830 u53 53) 55),Z7423,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z675,(R Z4047 u8 8),Z675,Z675⟩,⟨Z1243,Z4917,Z1243,Z1243⟩,⟨Z2060,(R (R Z6311 u34 34) u98 98),Z2060,Z2060⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z798 u8 8),Z4324,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1496,Z5136,Z1496,Z1496⟩,⟨Z2371,Z6798,Z2371,Z2371⟩⟩,⟨⟨Z343,Z3713,Z343,Z343⟩,⟨(R u91 Z970 91),Z4564,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z5351,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2559 54),Z7083,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1147 u118 118),(R Z4772 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z5994,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,⟨(R u121 Z2931 121),Z7501,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z705,Z4096,Z705,Z705⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4963 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),(R (R Z6456 u34 34) u98 98),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3548,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z4376,Z818,Z818⟩,⟨Z1516,Z5174,Z1516,Z1516⟩,⟨Z2394,Z6857,Z2394,Z2394⟩⟩,⟨⟨Z390,Z3757,Z390,Z390⟩,⟨Z1016,Z4644,Z1016,Z1016⟩,⟨(R u128 Z1641 128),(R Z5416 u124 124),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2679 116),Z7146,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3970,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1199 u119 119),(R Z4805 u8 8),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1958,(R (R Z6063 u34 34) u98 98),Z1958,Z1958⟩,⟨(R u57 Z2950 57),(R (R Z7644 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,Z4148,Z726,Z726⟩,⟨(R u27 Z1365 27),Z5064,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,(R (R Z6537 u34 34) u98 98),Z2214,Z2214⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z757,Z4239,Z757,Z757⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6610,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z190,Z3614,Z190,Z190⟩,⟨Z894,(R Z4460 u124 124),Z894,Z894⟩,⟨Z1540,Z5215,Z1540,Z1540⟩,⟨(R (R Z2456 u44 44) u64 64),Z6950,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3817,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1079 85),(R Z4711 u124 124),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1773,Z5492,Z1773,Z1773⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),(R (R Z7357 u34 34) u98 98),(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨Z647,(R Z4021 u8 8),Z647,Z647⟩,⟨Z1230,(R Z4870 u8 8),Z1230,Z1230⟩,⟨(R Z2032 u38 38),Z6148,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7770,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3434,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z776,Z4288,Z776,Z776⟩,⟨(R Z1446 u124 124),Z5108,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2330,(R (R Z6769 u34 34) u98 98),Z2330,Z2330⟩⟩,⟨⟨(R Z295 u69 69),Z3663,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z930,Z4524,Z930,Z930⟩,⟨(R u27 Z1565 27),Z5313,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 Z2475 128),Z7001,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u74 Z508 74),Z3860,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u54 Z1114 54),(R Z4756 u8 8),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u108 Z1849 108),(R Z5847 u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u55 Z2869 55),Z7435,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z685,Z4060,Z685,Z685⟩,⟨Z1248,Z4926,Z1248,Z1248⟩,⟨(R u57 Z2067 57),Z6328,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3155⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z805,Z4340,Z805,Z805⟩,⟨Z1503,Z5146,Z1503,Z1503⟩,⟨Z2378,Z6821,Z2378,Z2378⟩⟩,⟨⟨(R Z350 u69 69),Z3722,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z979 91),(R Z4580 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1614,Z5361,Z1614,Z1614⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7108 u34 34) u98 98),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R u91 Z558 91),Z3883,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1156,(R Z4782 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1892 101),Z6008,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4108,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1329,Z4984,Z1329,Z1329⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6474,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,Z3211⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z823,Z4392,Z823,Z823⟩,⟨Z1521,Z5178,Z1521,Z1521⟩,⟨Z2403,Z6893,Z2403,Z2403⟩⟩,⟨⟨Z394,Z3763,Z394,Z394⟩,⟨(R u116 Z1025 116),Z4657,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,Z5424,Z1646,Z1646⟩,⟨(R u116 Z2686 116),Z7298,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3983 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1205,(R (R Z4810 u8 8) u124 124),Z1205,Z1205⟩,⟨(R u37 Z1962 37),Z6078,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2954 57),Z7655,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z731,Z4164,Z731,Z731⟩,⟨(R u91 Z1378 91),Z5069,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),(R (R Z6545 u34 34) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,Z4252,Z761,Z761⟩,⟨(R u27 Z1399 27),Z5095,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z6713,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z901,Z4476,Z901,Z901⟩,⟨Z1545,(R Z5244 u124 124),Z1545,Z1545⟩,⟨Z2463,Z6971,Z2463,Z2463⟩⟩,⟨⟨(R u74 Z486 74),Z3823,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4724 u124 124),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1791,Z5517,Z1791,Z1791⟩,⟨(R u55 Z2811 55),Z7371,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4032 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1235,(R Z4887 u8 8),Z1235,Z1235⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6254 u34 34) u98 98),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z781,Z4300,Z781,Z781⟩,⟨(R Z1473 u21 21),Z5113,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2342,Z6782,Z2342,Z2342⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨Z934,Z4539,Z934,Z934⟩,⟨(R u27 Z1572 27),Z5323,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7022,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R u85 Z1124 85),(R Z4762 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z1853 108),Z5970,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2904 116),(R (R Z7447 u34 34) u98 98),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z694 u10 10),Z4072,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1252,(R Z4934 u124 124),Z1252,Z1252⟩,⟨(R u121 Z2093 121),(R (R Z6362 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u54 Z3175 54)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z809,Z4352,Z809,Z809⟩,⟨Z1507,(R Z5162 u124 124),Z1507,Z1507⟩,⟨Z2382,Z6833,Z2382,Z2382⟩⟩,⟨⟨Z382,Z3746,Z382,Z382⟩,⟨Z989,Z4600,Z989,Z989⟩,⟨(R Z1628 u64 64),Z5371,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2618 u52 52),(R (R Z7118 u34 34) u98 98),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z582,Z3922,Z582,Z582⟩,⟨(R u55 Z1168 55),(R Z4787 u8 8),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1898 101),Z6038,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2941 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z713,Z4124,Z713,Z713⟩,⟨(R u74 Z1345 74),Z5038,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2188,(R (R Z6496 u34 34) u98 98),Z2188,Z2188⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3574,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z827,Z4408,Z827,Z827⟩,⟨Z1526,Z5182,Z1526,Z1526⟩,⟨Z2427,Z6921,Z2427,Z2427⟩⟩,⟨⟨Z398,Z3780,Z398,Z398⟩,⟨Z1029,(R Z4664 u124 124),Z1029,Z1029⟩,⟨(R u128 Z1650 128),Z5432,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7314,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z3992 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1212,(R Z4814 u8 8),Z1212,Z1212⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6108,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 Z2978 121),(R (R Z7689 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,Z4176,Z737,Z737⟩,⟨(R u91 Z1382 91),Z5073,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2260 108),(R (R Z6549 u34 34) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z766,Z4268,Z766,Z766⟩,⟨(R u27 Z1403 27),(R Z5099 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6723,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z914,Z4496,Z914,Z914⟩,⟨Z1549,(R Z5265 u124 124),Z1549,Z1549⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6977,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u74 Z496 74),Z3833,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1106,(R Z4738 u8 8),Z1106,Z1106⟩,⟨Z1814,Z5634,Z1814,Z1814⟩,⟨(R u55 Z2824 55),(R (R Z7401 u34 34) u98 98),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4039 u8 8) u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1239,Z4905,Z1239,Z1239⟩,⟨Z2055,Z6304,Z2055,Z2055⟩,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3460,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z789,Z4308,Z789,Z789⟩,⟨(R u85 Z1482 85),Z5131,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2351 u38 38),Z6788,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z331,Z3694,Z331,Z331⟩,⟨(R u27 Z945 27),Z4551,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1586 91),Z5341,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z7060,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3874,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1132,(R Z4767 u8 8),Z1132,Z1132⟩,⟨(R u116 Z1863 116),(R (R Z5989 u34 34) u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2924 57),Z7456,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4952,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2139 u10 10) u34 34) u44 44),Z6380,(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z2139 u10 10) u34 34) u44 44)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3515,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z814,(R Z4360 u124 124),Z814,Z814⟩,⟨Z1512,(R Z5169 u124 124),Z1512,Z1512⟩,⟨Z2388,(R (R Z6843 u34 34) u98 98),Z2388,Z2388⟩⟩,⟨⟨Z386,Z3752,Z386,Z386⟩,⟨Z1006,Z4620,Z1006,Z1006⟩,⟨(R Z1632 u64 64),Z5399,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2646 u119 119),(R (R Z7131 u34 34) u98 98),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z590 u44 44),Z3946,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1180,(R Z4800 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1933 101),Z6058,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨Z717,Z4132,Z717,Z717⟩,⟨(R u74 Z1352 74),Z5058,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2201 108),(R (R Z6533 u34 34) u98 98),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z176,Z3579,Z176,Z176⟩,⟨(R u65 Z859 65),Z4424,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z5189,Z1531,Z1531⟩,⟨Z2432,Z6926,Z2432,Z2432⟩⟩,⟨⟨Z402,Z3786,Z402,Z402⟩,⟨(R u116 Z1034 116),Z4680,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R (R u116 Z2699 116) u124 124),Z7337,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4004 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1222 u8 8),(R Z4827 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1986 101),Z6124,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2982 121),Z7699,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z744,Z4196,Z744,Z744⟩,⟨(R u91 Z1387 91),Z5077,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6569,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z753,Z4227,Z753,Z753⟩,⟨(R u91 Z1392 91),(R Z5085 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,Z6582,Z2276,Z2276⟩⟩,⟨⟨Z187,Z3602,Z187,Z187⟩,⟨(R u85 (R u65 Z875 65) 85),Z4448,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1537,(R Z5205 u124 124),Z1537,Z1537⟩,⟨Z2439,Z6940,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z417 1),Z3813,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1073 85),(R Z4700 u124 124),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5481,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 Z2768 54),(R (R Z7353 u34 34) u98 98),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨Z642,(R Z4016 u8 8),Z642,Z642⟩,⟨(R Z1227 u8 8),(R Z4853 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2011,(R (R Z6131 u34 34) u98 98),Z2011,Z2011⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7742 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,Z4280,Z773,Z773⟩,⟨(R u91 Z1425 91),Z5104,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6742,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z287,Z3656,Z287,Z287⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨(R u27 Z1558 27),(R Z5295 u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2472 108),(R (R Z6993 u34 34) u98 98),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u74 Z504 74),Z3854,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u54 Z1111 54),(R Z4752 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z5796,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2859,(R (R Z7424 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z679,(R Z4048 u8 8),Z679,Z679⟩,⟨Z1244,Z4919,Z1244,Z1244⟩,⟨Z2061,(R (R Z6312 u34 34) u98 98),Z2061,Z2061⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3472,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z799 u8 8),Z4328,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨Z2374,Z6800,Z2374,Z2374⟩⟩,⟨⟨(R Z347 u69 69),Z3716,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z971 91),Z4568,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z5352,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7084,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1148,(R Z4773 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z5997,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z706,Z4100,Z706,Z706⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4966,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6462,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z139,Z3550,Z139,Z139⟩,⟨Z819,Z4380,Z819,Z819⟩,⟨Z1518,(R Z5175 u124 124),Z1518,Z1518⟩,⟨Z2395,Z6858,Z2395,Z2395⟩⟩,⟨⟨Z391,Z3758,Z391,Z391⟩,⟨Z1018,Z4648,Z1018,Z1018⟩,⟨(R u128 Z1642 128),Z5417,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2680 116),Z7158,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z596,(R Z3976 u8 8),Z596,Z596⟩,⟨Z1201,(R Z4806 u8 8),Z1201,Z1201⟩,⟨(R u37 Z1959 37),(R (R Z6064 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2951 57),(R (R Z7646 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z727,Z4152,Z727,Z727⟩,⟨(R u27 Z1371 27),Z5065,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2222,(R (R Z6538 u34 34) u98 98),Z2222,Z2222⟩,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,Z4240,Z758,Z758⟩,⟨(R u27 Z1396 27),Z5089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2287 37),Z6612,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨Z191,Z3615,Z191,Z191⟩,⟨Z896,Z4464,Z896,Z896⟩,⟨Z1541,(R Z5219 u124 124),Z1541,Z1541⟩,⟨(R (R Z2458 u44 44) u64 64),Z6951,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3818,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1083 85),(R Z4712 u124 124),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1786,Z5493,Z1786,Z1786⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7362,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨Z650,(R Z4023 u8 8),Z650,Z650⟩,⟨Z1232,(R Z4874 u8 8),Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),Z6238,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7771,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨Z777,Z4292,Z777,Z777⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨Z2332,Z6771,Z2332,Z2332⟩⟩,⟨⟨(R Z296 u69 69),Z3666,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z931,Z4528,Z931,Z931⟩,⟨(R u27 Z1566 27),Z5314,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u128 Z2477 128),Z7003,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u74 Z509 74),Z3861,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u54 Z1115 54),(R Z4757 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u116 Z1850 116),Z5954,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u54 Z2875 54),Z7438,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z686,Z4063,Z686,Z686⟩,⟨Z1249,Z4930,Z1249,Z1249⟩,⟨(R u57 Z2070 57),Z6332,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z806,Z4343,Z806,Z806⟩,⟨Z1504,Z5158,Z1504,Z1504⟩,⟨Z2379,Z6823,Z2379,Z2379⟩⟩,⟨⟨(R Z352 u69 69),Z3724,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z980 91),Z4584,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1618,Z5362,Z1618,Z1618⟩,⟨Z2594,Z7109,Z2594,Z2594⟩⟩,⟨⟨Z560,Z3885,Z560,Z560⟩,⟨(R u55 Z1157 55),(R Z4784 u8 8),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1894 101),Z6010,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2936 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4112 u124 124),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1330 u10 10),Z4987,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6493 u34 34) u98 98),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u55 Z3225 55)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3569,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z824,Z4395,Z824,Z824⟩,⟨Z1522,Z5179,Z1522,Z1522⟩,⟨Z2404,Z6895,Z2404,Z2404⟩⟩,⟨⟨Z395,Z3764,Z395,Z395⟩,⟨Z1026,Z4659,Z1026,Z1026⟩,⟨(R u128 Z1647 128),Z5427,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2689 116),Z7301,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3984 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1206,(R Z4811 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1969 37),Z6080,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2955 57),Z7661,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z732,Z4168,Z732,Z732⟩,⟨(R u91 Z1379 91),(R Z5070 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),(R (R Z6546 u34 34) u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z763,Z4255,Z763,Z763⟩,⟨(R u27 Z1400 27),Z5096,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z6719,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z904,Z4484,Z904,Z904⟩,⟨Z1546,Z5251,Z1546,Z1546⟩,⟨(R u128 Z2464 128),(R (R Z6972 u34 34) u98 98),(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u74 Z488 74),Z3824,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4728 u124 124),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1811,Z5568,Z1811,Z1811⟩,⟨(R u55 Z2813 55),Z7372,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4033 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1236,(R Z4890 u8 8),Z1236,Z1236⟩,⟨Z2050,(R (R Z6256 u34 34) u98 98),Z2050,Z2050⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z783,(R Z4301 u124 124),Z783,Z783⟩,⟨(R u85 Z1475 85),Z5114,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2345,(R (R Z6783 u34 34) u98 98),Z2345,Z2345⟩⟩,⟨⟨(R Z322 u8 8),Z3690,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z935,Z4540,Z935,Z935⟩,⟨(R u91 Z1580 91),Z5333,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u128 Z2481 128),Z7056,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1126 85),(R Z4764 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u128 Z2905 128),(R (R Z7448 u34 34) u98 98),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u74 Z698 74),Z4076,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1253,Z4935,Z1253,Z1253⟩,⟨Z2112,(R (R Z6363 u34 34) u98 98),Z2112,Z2112⟩,(R u54 Z3176 54)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3509,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z810,Z4353,Z810,Z810⟩,⟨Z1509,Z5163,Z1509,Z1509⟩,⟨Z2383,(R (R Z6839 u34 34) u98 98),Z2383,Z2383⟩⟩,⟨⟨Z383,Z3747,Z383,Z383⟩,⟨Z995,Z4604,Z995,Z995⟩,⟨(R Z1629 u64 64),Z5372,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2623 116),Z7122,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3926,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u85 Z1175 85),(R Z4788 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),Z6042,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2942 121),Z7531,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4127,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u74 Z1347 74),(R Z5039 u124 124),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2193 u44 44),Z6499,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3575,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z828,(R Z4412 u124 124),Z828,Z828⟩,⟨Z1527,(R Z5184 u124 124),Z1527,Z1527⟩,⟨Z2429,(R (R Z6922 u34 34) u98 98),Z2429,Z2429⟩⟩,⟨⟨Z399,Z3782,Z399,Z399⟩,⟨(R u116 Z1030 116),Z4668,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1651 128),Z5439,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2696 116),Z7315,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z3995 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1214,(R Z4815 u8 8),Z1214,Z1214⟩,⟨(R u37 Z1973 37),Z6110,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),(R (R Z7691 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,(R Z4180 u124 124),Z739,Z739⟩,⟨(R u91 Z1383 91),Z5074,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),(R (R Z6550 u34 34) u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,Z4269,Z768,Z768⟩,⟨(R u27 Z1404 27),Z5100,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6725,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z918,Z4500,Z918,Z918⟩,⟨Z1551,Z5270,Z1551,Z1551⟩,⟨(R u108 Z2468 108),(R (R Z6982 u34 34) u98 98),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u74 Z497 74),Z3835,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1107,(R Z4740 u8 8),Z1107,Z1107⟩,⟨Z1815,Z5710,Z1815,Z1815⟩,⟨(R u55 (R Z2827 u53 53) 55),Z7402,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z671,(R (R Z4040 u8 8) u124 124),Z671,Z671⟩,⟨Z1240,Z4906,Z1240,Z1240⟩,⟨Z2056,Z6308,Z2056,Z2056⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z790,Z4312,Z790,Z790⟩,⟨Z1483,Z5132,Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z6794,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z332,Z3696,Z332,Z332⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z5345,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R (R Z7072 u34 34) u98 98),Z2537,Z2537⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1133,(R Z4768 u8 8),Z1133,Z1133⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z5990 u34 34) u98 98),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2926 57),Z7462,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4084,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4955,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6453 u34 34) u98 98),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z815,Z4364,Z815,Z815⟩,⟨Z1513,Z5171,Z1513,Z1513⟩,⟨Z2389,Z6848,Z2389,Z2389⟩⟩,⟨⟨Z387,Z3754,Z387,Z387⟩,⟨(R Z1011 u52 52),Z4624,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,(R Z5400 u124 124),Z1634,Z1634⟩,⟨(R u116 Z2674 116),(R (R Z7132 u34 34) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3954,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1182,(R Z4801 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z6060,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2947 57),(R (R Z7633 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z721,Z4136,Z721,Z721⟩,⟨(R u74 Z1353 74),Z5059,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2203 108),(R (R Z6534 u34 34) u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z179,Z3589,Z179,Z179⟩,⟨(R u85 (R u65 Z862 65) 85),Z4428,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1532,(R Z5190 u124 124),Z1532,Z1532⟩,⟨Z2433,Z6934,Z2433,Z2433⟩⟩,⟨⟨Z403,Z3789,Z403,Z403⟩,⟨(R u116 Z1035 116),(R Z4684 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5460,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7338,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4008 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1223,(R Z4831 u8 8),Z1223,Z1223⟩,⟨(R u101 Z1988 101),Z6126,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2998 u124 124),Z7700,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z747,Z4200,Z747,Z747⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6570,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40475 ok40475)
