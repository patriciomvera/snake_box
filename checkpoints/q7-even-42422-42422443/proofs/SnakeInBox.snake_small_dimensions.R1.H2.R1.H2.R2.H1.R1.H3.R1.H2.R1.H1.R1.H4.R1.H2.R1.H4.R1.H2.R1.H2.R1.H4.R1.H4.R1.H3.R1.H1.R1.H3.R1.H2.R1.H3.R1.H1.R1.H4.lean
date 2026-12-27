import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 1112485874110955528) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315496973) (lf 8117360102938608271372) (lf 7315496973) (lf 7315496973)) (node (lf 132507192058031) (lf 8560280156475442823248) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10470137988) (lf 7084324429206577840156) (lf 10470137988) (lf 10470137988)) (node (lf 483379) (lf 15839158380) (lf 483379) (lf 483379)) (node (lf 66526963769369) (lf 7305757411287486660628) (lf 66526963769369) (lf 66526963769369)) (lf 7852433461)) (node (node (lf 10268876937) (lf 8855401018067335692328) (lf 10268876937) (lf 10268876937)) (node (lf 1126004373065261234) (lf 5682263782215928414216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101321437) (lf 108862657576996) (lf 15101321437) (lf 15101321437)) (lf 9408965512754617893054)) (node (node (lf 15101075613) (lf 8486511179185817124916) (lf 15101075613) (lf 15101075613)) (node (lf 12953559217) (lf 936823495189987336) (lf 12953559217) (lf 12953559217)) (node (lf 57731139051561) (lf 8117414165925346115632) (lf 57731139051561) (lf 57731139051561)) (lf 3359035))) (node (node (node (lf 89070240841860) (lf 864783491727163403) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926403915789) (lf 806234502648332300) (lf 59926403915789) (lf 59926403915789)) (node (lf 16107962577) (lf 8781541968785162420236) (lf 16107962577) (lf 16107962577)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 8855446047466539712540) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 891816092325429308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 8560289130689348747284) (lf 14698569883) (lf 14698569883)) (lf 2089207)) (node (node (lf 1286173) (lf 9372062974519473537064) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 6936669400828223897608) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971941) (lf 7674737337554715590692) (lf 59930430971941) (lf 59930430971941)) (lf 1144052860462039232)) (node (node (lf 88255274414894044026257412) (lf 9298167925027583557696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125358554284164) (lf 8781650052977196253192) (lf 125358554284164) (lf 125358554284164)) (node (lf 136904835899561) (lf 999895880608448560) (lf 136904835899561) (lf 136904835899561)) (lf 3293511))) (node (node (node (lf 1351813) (lf 6641584554839210524696) (lf 1351813) (lf 1351813)) (node (lf 1062952877763625100) (lf 1112516660705427468) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327672045589) (lf 8560289126291302236172) (lf 64327672045589) (lf 64327672045589)) (lf 132507057856689)) (node (node (lf 99516339626131) (lf 8486276985408123666472) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 114361222496336) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 130852219371546) (lf 139103053766869) (lf 139103053766869)) (lf 17114816747)) (node (node (lf 103914386186389) (lf 7896161321232462676012) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 8707601867903835865096) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229092) (lf 108864268189756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 8412526040113757855876) (lf 8855401042256591503444) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535120453641) (lf 84671790792716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764565946594) (lf 8117459208518689669180) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195229))) (node (node (node (lf 110511187370119) (lf 8486466127796380549144) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703085) (lf 1112485875990003748) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568553853078) (lf 108861583835156) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023651)) (node (node (lf 10671562903) (lf 9297996775047603634216) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1112518865902731368) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 8191246166121964421146) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980484285)) (node (node (lf 14966579355) (lf 9150666019036560490540) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 8191147077034557440008) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 127557308317776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395)) (node (node (lf 57727112224777) (lf 8855473108646722584676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 738667310608580620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135039063399416036) (lf 999907975236354118) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260781)))) (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 8560118005452542083208) (lf 936847137911209992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989319) (lf 8781442889593360089100) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 8707863116264642429008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1294470) (lf 6862999529118679597084) (lf 1294470) (lf 1294470)) (node (lf 1466515) (lf 891809491229130800) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297449857048) (lf 8117459186528457113620) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16712114357)) (node (node (lf 1269787) (lf 8855446054063609479208) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 6936642379230459625480) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305041) (lf 122056797306916) (lf 15101305041) (lf 15101305041)) (lf 17114734785)) (node (node (lf 1008911880251736216) (lf 9298239976024551850036) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953526449) (lf 8707800026287440527368) (lf 12953526449) (lf 12953526449)) (node (lf 66527500509225) (lf 8117459201921619902512) (lf 66527500509225) (lf 66527500509225)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 1134999473395925003) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 806241099718197260) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 8560226075896518934540) (lf 14430150867) (lf 14430150867)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 9297915704756752678942) (lf 10403111059) (lf 10403111059)) (node (lf 466967) (lf 1112510066856788028) (lf 466967) (lf 466967)) (node (lf 53332555816989) (lf 8781695095570539806740) (lf 53332555816989) (lf 53332555816989)) (lf 13872496543863466164280)) (node (node (lf 33537051025421) (lf 6862999537914772619308) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 8117261021547782684680) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676963) (lf 8191291207615796346916) (lf 15906676963) (lf 15906676963)) (lf 3162371)) (node (node (lf 125905692565667) (lf 8855401035659521736776) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848834) (lf 5682263784414951669772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052578913616040) (lf 8191345257408394657840) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 8855193843688383250456) (lf 10134560903) (lf 10134560903)) (node (lf 12819243183) (lf 1071955127001006092) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 8781695091172493295628) (lf 16443482325) (lf 16443482325)) (lf 16175145169)) (node (node (lf 117110136316053) (lf 8264925063722461151272) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023575) (lf 1112511167710609488) (lf 2023575) (lf 2023575)) (node (lf 1135030266232520916) (lf 792718202718519322) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16846119099)) (node (node (lf 12684861589) (lf 8265105209906579554348) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401632412) (lf 108860778528776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273252903) (lf 122058407919676) (lf 57731273252903) (lf 57731273252903)) (lf 3457297)) (node (node (lf 11342766215) (lf 8486511197877514797142) (lf 11342766215) (lf 11342766215)) (node (lf 57730333810761) (lf 7674539165976971395084) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930565189677) (lf 8781541995173441486908) (lf 59930565189677) (lf 59930565189677)) (lf 3342685))) (node (node (node (lf 900803497552822404) (lf 9150593950447406153752) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030849709) (lf 16577331248) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 122055723565076) (lf 48934106603545) (lf 48934106603545)) (lf 2056403)) (node (node (lf 14429708439) (lf 9298023796645367906344) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 6051162634893771505672) (lf 12953526425) (lf 12953526425)) (node (lf 1008928926708973726) (lf 8117504225823265783834) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 139104127525053)) (node (node (lf 14966841503) (lf 8855446057362144362542) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 7305757404690416893960) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 14898937944) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)) (node (node (lf 128104447402149) (lf 9298240003512342544486) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 103363488743436) (lf 745551) (lf 745551)) (node (lf 1135039063399366828) (lf 8707854103567829532742) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 999897532694511624) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223439) (lf 8560136003903971360780) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788341934) (lf 1062970465587003480) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288440841) (lf 9297996768450533867548) (lf 3288440841) (lf 3288440841)) (node (lf 93091568025198314593337364) (lf 936845487502917680) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 936830092259754004) (lf 6376087579) (lf 6376087579)) (lf 16443547861)) (node (node (lf 87421711769747) (lf 8855464068462118993960) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504365) (lf 8117233999950018412552) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 6936768495413189017636) (lf 15369789603) (lf 15369789603)) (lf 16980517089)) (node (node (lf 11208532131) (lf 8855337977568157040698) (lf 11208532131) (lf 11208532131)) (node (lf 680003) (lf 1044909887320686600) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 8781541988576371720240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 1080980466318344203) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 936847138179645452) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 999876089399148556) (lf 14430134419) (lf 14430134419)) (lf 132507192107185)) (node (node (lf 46732801155093) (lf 8855401012569777553438) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 936857582130823238) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726983244) (lf 96767358402586) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1121531563521933496)) (node (node (lf 51129237020685) (lf 9297969755648862617644) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 8781343808202534502408) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906709733) (lf 108863462883376) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 125906229469349) (lf 8855464086054305038408) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200129735) (lf 7305577262904345001996) (lf 126458200129735) (lf 126458200129735)) (node (lf 8255283307) (lf 8560289146082511536176) (lf 8255283307) (lf 8255283307)) (lf 3211601))) (node (node (node (lf 1368199) (lf 8855211858086892765208) (lf 1368199) (lf 1368199)) (node (lf 1071961176731410598) (lf 1112485874916261908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098999269653364884) (lf 7305604288900155785236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8892402629997261095088)) (node (node (lf 7822230220957885309074) (lf 9150395800859894513704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 1062963873282097232) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 8707655920994969059354) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 16980599005)) (node (node (lf 14832607389) (lf 8486511174787770613804) (lf 14832607389) (lf 14832607389)) (node (lf 4362592287) (lf 122054918258696) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777095) (lf 120959567364166) (lf 131407277777095) (lf 131407277777095)) (lf 3227925)) (node (node (lf 11745419399) (lf 8855464093750886432854) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 8559982881516640485388) (lf 14027399367) (lf 14027399367)) (node (lf 110016382146554406048989228) (lf 8781695117560772362300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 6641584557038233780252) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607917) (lf 13960110160) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 7305703368091958116372) (lf 66526426882121) (lf 66526426882121)) (lf 1728691)) (node (node (lf 48929945329673) (lf 8855337967672552390696) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622809) (lf 7305541231908302716936) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 8781587012478017601562) (lf 1843297) (lf 1843297)) (lf 69826438225983)) (node (node (lf 10671595673) (lf 8265006135112823734324) (lf 10671595673) (lf 10671595673)) (node (lf 1441187619047702576) (lf 8560136001704948105224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500755017) (lf 122060555403356) (lf 66527500755017) (lf 66527500755017)) (lf 3260709)) (node (node (lf 101716705222821) (lf 806229004821676040) (lf 101716705222821) (lf 101716705222821)) (node (lf 99740291233317385855844362) (lf 120955675049996) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 69826572574823) (lf 8781650087062056714310) (lf 69826572574823) (lf 69826572574823)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 1080949679992627228) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 1071931485487259656) (lf 59927477755949) (lf 59927477755949)) (node (lf 7584096337) (lf 8117459182130410602508) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 8707863122861712195676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 149536802701320) (lf 8486403079600620503068) (lf 149536802701320) (lf 149536802701320)) (node (lf 101716973625493) (lf 1112510066051481648) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 8707800032884510294036) (lf 14832853147) (lf 14832853147)) (lf 1040503)) (node (node (lf 981871590655615122) (lf 9150620980841263448104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860077) (lf 8781316786604770230280) (lf 68723570860077) (lf 68723570860077)) (node (lf 1053968771944571042) (lf 8117360116132747804708) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 16711950529)) (node (node (lf 29139809902627) (lf 8855392024062220468288) (lf 29139809902627) (lf 29139809902627)) (node (lf 15369674885) (lf 8707854069482969071624) (lf 15369674885) (lf 15369674885)) (node (lf 132506789404873) (lf 8560226095687728234544) (lf 132506789404873) (lf 132506789404873)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1080990361923141643) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 990890333708189708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51133264076883) (lf 8191345237617185357836) (lf 51133264076883) (lf 51133264076883)) (lf 16175194289)) (node (node (lf 83418980840616371454885892) (lf 7084324435803647606824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564851) (lf 1112510067527876678) (lf 1564851) (lf 1564851)) (node (lf 105181121517887267174711324) (lf 10335485978) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8523833403)) (node (node (lf 10537361549) (lf 9371810775139363586092) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 7305649318299359805448) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443613413) (lf 122057602613296) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 8412526040113757855906) (lf 9150666034429723279432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200121478) (lf 8191020978444014092300) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726115) (lf 8781695110963702595632) (lf 15906726115) (lf 15906726115)) (lf 3277139))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 846775146571595802) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 8117306064141126238228) (lf 118211661586583) (lf 118211661586583)) (lf 2007267)) (node (node (lf 2080579607) (lf 7822257249148155150376) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 135804584968280) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 8560136011600552755226) (lf 53332690001951) (lf 53332690001951)) (lf 139105067049149)) (node (node (lf 1288063580369010710) (lf 8486529189186280128556) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8523341855) (lf 7305703361494888349704) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394310) (lf 130855172161606) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375385)) (node (node (lf 1384489) (lf 9371981935014948159574) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 6493992581253686394892) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900350637) (lf 8560226107782356140102) (lf 130307900350637) (lf 130307900350637)) (lf 3309929))) (node (node (node (lf 5167620109) (lf 9150341751067296202780) (lf 5167620109) (lf 5167620109)) (node (lf 1080969475564880040) (lf 16577691740) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332287332377) (lf 8191147083631627206676) (lf 53332287332377) (lf 53332287332377)) (lf 8121131093)) (node (node (lf 10330573028832560988168) (lf 9150539916047970631720) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550665754) (lf 8190984947447971807240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 8560289133987883630618) (lf 53332555800657) (lf 53332555800657)) (lf 17114816703)) (node (node (lf 15100797081) (lf 8265105214304626065460) (lf 15100797081) (lf 15100797081)) (node (lf 12953575601) (lf 8117459179931387346952) (lf 12953575601) (lf 12953575601)) (node (lf 62129454227529) (lf 127558247841886) (lf 62129454227529) (lf 62129454227529)) (lf 3391797)) (node (node (lf 128105521160357) (lf 16577003528) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315529805) (lf 130851279847436) (lf 7315529805) (lf 7315529805)) (node (lf 110620845065368920025317422) (lf 999913472794493008) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 846775145363636232) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465223) (lf 8191147079233580695564) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 8707854109065387671632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11543879812) (lf 7895981168451274506268) (lf 11543879812) (lf 11543879812)) (node (lf 1482931) (lf 15973376110) (lf 1482931) (lf 1482931)) (node (lf 66526426767385) (lf 8117414150532183326740) (lf 66526426767385) (lf 66526426767385)) (lf 16980582645)) (node (node (lf 12416393365) (lf 9150548923247225389096) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 6051198663690790535176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321425) (lf 114360215797796) (lf 15101321425) (lf 15101321425)) (lf 17114833137)) (node (node (lf 15101075609) (lf 9150593965840568942644) (lf 15101075609) (lf 15101075609)) (node (lf 12953559217) (lf 8117504215927661133832) (lf 12953559217) (lf 12953559217)) (node (lf 66528037642313) (lf 8707709976285125509168) (lf 66528037642313) (lf 66528037642313)) (lf 3391803))) (node (node (node (lf 872488965) (lf 864783491928686632) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 1112479277309526028) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429430984) (lf 936825694213242892) (lf 131956429430984) (lf 131956429430984)) (lf 62129722695761)) (node (node (lf 10134659219) (lf 8855473069064303984668) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1112497972228702268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 8707863083279293595668) (lf 16846119067) (lf 16846119067)) (lf 2023655)) (node (node (lf 15944730714125) (lf 9372080988917983051816) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 7305604282303086018568) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132963) (lf 8707755005684329529380) (lf 130307766132963) (lf 130307766132963)) (lf 1144052859925168320)) (node (node (lf 88255274414894044227608580) (lf 8855473088855513284672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15302557828) (lf 8707908112678497615880) (lf 15302557828) (lf 15302557828)) (node (lf 132506789159081) (lf 1044931877553242160) (lf 132506789159081) (lf 132506789159081)) (lf 3342663))) (node (node (node (lf 1105927) (lf 7822176175558769311768) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1062947927746248716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832804051) (lf 8707863078881247084556) (lf 14832804051) (lf 14832804051)) (lf 16175177937)) (node (node (lf 117108525670547) (lf 8855211866882985787432) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023615) (lf 135803645395024) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 6936768489915630878746) (lf 121510733455517) (lf 121510733455517)) (lf 17114816731)) (node (node (lf 121506572230797) (lf 8265096202707324796972) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084401006900703232156) (lf 8781388844198808289288) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 114361826410556) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 3154452519) (lf 9150548947436481200212) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745223) (lf 6493947545257412608012) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 8191246184813662093372) (lf 1941613) (lf 1941613)) (lf 3244381))) (node (node (node (lf 92919001325701) (lf 8855401009271242670104) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477609) (lf 936847139790258212) (lf 4362477609) (lf 4362477609)) (node (lf 9076798001593970114710) (lf 114359142055956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023635)) (node (node (lf 14429659287) (lf 9371783751342576058408) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1112519965682810988) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8707755000186771390490) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980353213)) (node (node (lf 1302679) (lf 8486403089496225153070) (lf 1302679) (lf 1302679)) (node (lf 12819325087) (lf 8560081958509419560968) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 129756331606096) (lf 1908841) (lf 1908841)) (lf 3195163)) (node (node (lf 57727649128457) (lf 9150621013826612281444) (lf 57727649128457) (lf 57727649128457)) (node (lf 647245) (lf 8191093036038052151308) (lf 647245) (lf 647245)) (node (lf 1080994218402152620) (lf 1062958370959065158) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 8560118009301034123400) (lf 1112503466297262088) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731143) (lf 7305757406889440149516) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374758) (lf 8781650092559614853200) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1425542) (lf 7084360458003596869660) (lf 1425542) (lf 1425542)) (node (lf 1482805) (lf 1112497971423395888) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8191246162823429537812) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 50031738724379) (lf 9150593959243499175976) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026797) (lf 7305577260705321746440) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 127554355527716) (lf 1843421) (lf 1843421)) (lf 16980582641)) (node (node (lf 123158188507292) (lf 8265006138411358617658) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581241) (lf 8781587002582412951560) (lf 1581241) (lf 1581241)) (node (lf 108807751488355205487820872) (lf 8191246178216592326704) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 1134999473396146216) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 1112485874379390988) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 8707800028486463782924) (lf 14698586323) (lf 14698586323)) (lf 132507192107241)) (node (node (lf 14161240211) (lf 7895981169550786134046) (lf 14161240211) (lf 14161240211)) (node (lf 516119) (lf 1071960077420576828) (lf 516119) (lf 516119)) (node (lf 68725718605853) (lf 6493992588950267789338) (lf 68725718605853) (lf 68725718605853)) (lf 13872496543863466033208)) (node (node (lf 51129237069837) (lf 7084360466799689891884) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 8191047997842755108872) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681061) (lf 8707800041680603316260) (lf 130307497681061) (lf 130307497681061)) (lf 3227907)) (node (node (lf 99517413531813) (lf 9150548940839411433544) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 81373255860236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 8560280138883256778800) (lf 1925227) (lf 1925227)) (lf 3260747))) (node (node (node (lf 11208302727) (lf 7822194189957278826520) (lf 11208302727) (lf 11208302727)) (node (lf 16040468655) (lf 1071933685114978316) (lf 16040468655) (lf 16040468655)) (node (lf 14832803989) (lf 8781713105571002810380) (lf 14832803989) (lf 14832803989)) (lf 16175145137)) (node (node (lf 117110136348821) (lf 6862999535715749363752) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 1044949469739221043) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329564) (lf 8117360110635189665818) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2072701)) (node (node (lf 14832345237) (lf 8855401020266358947884) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808193998979228) (lf 114358336749576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029808136231) (lf 129754989428796) (lf 61029808136231) (lf 61029808136231)) (lf 3490065)) (node (node (lf 15503532199) (lf 8855446079352376918102) (lf 15503532199) (lf 15503532199)) (node (lf 48933703852041) (lf 693631314334793740) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 1071960072789884988) (lf 68726792429613) (lf 68726792429613)) (lf 3162463))) (node (node (node (lf 900812293645844612) (lf 8855473066865280729112) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849705) (lf 12617932860) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348809) (lf 127553281785876) (lf 53332287348809) (lf 53332287348809)) (lf 2056371)) (node (node (lf 14429642887) (lf 9371810772940340330536) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 76974940848136) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 8191291202118238208026) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9335178535360133824700)) (node (node (lf 14966579355) (lf 7084387492795500675124) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 846751502642413576) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642343) (lf 15570108504) (lf 66528037642343) (lf 66528037642343)) (lf 3359007)) (node (node (lf 97318121824393) (lf 806221308240166920) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 108861046964236) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 8781641079862801956934) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1112511162878771208) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 8781496932788888633356) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 1044957166320730200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435924489) (lf 8265006121918684200988) (lf 5435924489) (lf 5435924489)) (node (lf 93091568007182266614972436) (lf 1112503468981616688) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 8117504222524730900500) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 102815008792731) (lf 9150611973642008690728) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 8191020976244990836744) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 7305703376888051138596) (lf 15772475619) (lf 15772475619)) (lf 16980517057)) (node (node (lf 15235063971) (lf 9298167921729048674362) (lf 15235063971) (lf 15235063971)) (node (lf 15369674953) (lf 1062924286098604040) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404901) (lf 936845485422542896) (lf 132506789404901) (lf 132506789404901)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 1080981565829988363) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 1112503466565697548) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569875) (lf 1044912086343942156) (lf 14698569875) (lf 14698569875)) (lf 16175194345)) (node (node (lf 83417800140907063963435012) (lf 8855473070163815612446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515687) (lf 1112503470458011718) (lf 1515687) (lf 1515687)) (node (lf 105180088500219139439820828) (lf 103364428267546) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 8523849851)) (node (node (lf 51131384569877) (lf 7084387488397454164012) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 90169080578056) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132901) (lf 114361021104176) (lf 130307766132901) (lf 130307766132901)) (lf 3178761)) (node (node (lf 125905424130181) (lf 9150611991234194735176) (lf 125905424130181) (lf 125905424130181)) (node (lf 117661167575174) (lf 7674512144379207122956) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449960547) (lf 8707863098672456384560) (lf 7449960547) (lf 7449960547)) (lf 3244369))) (node (node (node (lf 1630343) (lf 9150359763266782461976) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1112503467102568468) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7674539170375017906196) (lf 1761367) (lf 1761367)) (lf 111830139851395718072385586)) (node (node (lf 7822230218758660702340) (lf 9297969753449839362088) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 1112518864292118608) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 8781442897289941483546) (lf 1826911) (lf 1826911)) (lf 16980598973)) (node (node (lf 103914386137229) (lf 8855446056262632734764) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 127552476479496) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 122059079008326) (lf 128108608413863) (lf 128108608413863)) (lf 3277077)) (node (node (lf 15503581351) (lf 8855473100950141190230) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 8707556834106585333772) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623630434348) (lf 936857580050448454) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3342687))) (node (node (node (lf 106507) (lf 6862945485923151052828) (lf 106507) (lf 106507)) (node (lf 864788446912544936) (lf 16577593424) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526426882073) (lf 7674638249566820237332) (lf 66526426882073) (lf 66526426882073)) (lf 9224480056518695862450)) (node (node (lf 10330428896601853558792) (lf 9150485872852442087464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405299277976) (lf 7674476113383164837896) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051161) (lf 990876586591584282) (lf 53332690051161) (lf 53332690051161)) (lf 14093884496544902529086)) (node (node (lf 12953313437) (lf 9298023803242437673012) (lf 12953313437) (lf 12953313437)) (node (lf 1441187619047669808) (lf 8781496930589865377800) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66527500754985) (lf 127558113624156) (lf 66527500754985) (lf 66527500754985)) (lf 3326245)) (node (node (lf 97318121808009) (lf 806234502379896840) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925339) (lf 122055186694156) (lf 1925339) (lf 1925339)) (node (lf 69826438324327) (lf 8707908146763358076998) (lf 69826438324327) (lf 69826438324327)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 1080950779503951883) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 1071955126732570632) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901350691461298487368) (lf 8191246158425383026700) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946225) (lf 8707908158857985982556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149538950184968) (lf 8486466129995403804700) (lf 149538950184968) (lf 149538950184968)) (node (lf 103915996881045) (lf 1112516663121346608) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070931) (lf 8781587009179482718228) (lf 14967070931) (lf 14967070931)) (lf 974951)) (node (node (lf 981886983952629915) (lf 9371981909726180720680) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860061) (lf 6051225685288554807304) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 8191147092427720228900) (lf 1876069) (lf 1876069)) (lf 16175079617)) (node (node (lf 55528088969251) (lf 8486466149786613104704) (lf 55528088969251) (lf 55528088969251)) (node (lf 15302557896) (lf 8781641045777941495816) (lf 15302557896) (lf 15302557896)) (node (lf 132506789404841) (lf 8707800048277673082928) (lf 132506789404841) (lf 132506789404841)) (lf 3211591))) (node (node (node (lf 1155205) (lf 6346382606463792283672) (lf 1155205) (lf 1155205)) (node (lf 1062952877965025444) (lf 999897532962947084) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132995624981) (lf 8560280119092047478796) (lf 51132995624981) (lf 51132995624981)) (lf 132507191877809)) (node (node (lf 83418980840616371656237060) (lf 7895981175048344272936) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466535) (lf 1062958375723958342) (lf 1466535) (lf 1466535)) (node (lf 105181121531399715324264476) (lf 120956614574106) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 16980599019)) (node (node (lf 12684861595) (lf 8265042159511796252716) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 7674584199774221926408) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 127555160834096) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 8412490009117514285188) (lf 9298239987019668127816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8559955859918876213260) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 8781713125362212110384) (lf 16846266603) (lf 16846266603)) (lf 3227993))) (node (node (node (lf 2751668233) (lf 8855392002071987912728) (lf 2751668233) (lf 2751668233)) (node (lf 4362477615) (lf 936847139119169562) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951430) (lf 8781388850795878055956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007251)) (node (node (lf 5838675991) (lf 7896044225443127574568) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 135805524607064) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 7674737332057157451802) (lf 69825498701855) (lf 69825498701855)) (lf 16980549869)) (node (node (lf 10671579287) (lf 8855464070661142249516) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 7674638242969750470664) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 13959364688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408153)) (node (node (lf 26940786647049) (lf 9150666042126304673878) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638077641) (lf 6936714439023520940044) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639725) (lf 8707800060372300988486) (lf 139104127639725) (lf 139104127639725)) (lf 3178861))) (node (node (node (lf 81000834017453136196747268) (lf 9297915703657241051164) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1080969475564863656) (lf 14899634270) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426865689) (lf 8560081965106489327636) (lf 66526426865689) (lf 66526426865689)) (lf 8121131061)) (node (node (lf 10268893333) (lf 8265105207707556298792) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 8559919828922833928200) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457348696) (lf 8707863086577828479002) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114718431)) (node (node (lf 15101075615) (lf 8486466143189543338036) (lf 15101075615) (lf 15101075615)) (node (lf 1581247) (lf 8191246156226359771144) (lf 1581247) (lf 1581247)) (node (lf 62129454227497) (lf 129757271130206) (lf 62129454227497) (lf 62129454227497)) (lf 3424565)) (node (node (lf 128104447385737) (lf 792708304630841352) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448781) (lf 7305703363693911605260) (lf 5436448781) (lf 5436448781)) (node (lf 110621361578709332567638062) (lf 1044949469739286608) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 8560118009301034123428) (lf 891811141637423112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376005711) (lf 8560081960708442816524) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 8781641085360360095824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11544002701) (lf 9371720694350722990108) (lf 11544002701) (lf 11544002701)) (node (lf 1532083) (lf 16577839214) (lf 1532083) (lf 1532083)) (node (lf 103972048137830297584173128) (lf 8560136008302017871892) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16712114405)) (node (node (lf 12416393353) (lf 8412724196293774934056) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078618) (lf 81372987424776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 11006574628) (lf 1843423) (lf 1843423)) (lf 17114833121)) (node (node (lf 105563720745112) (lf 9298167918430513791028) (lf 105563720745112) (lf 105563720745112)) (node (lf 1581245) (lf 8191291192222633558024) (lf 1581245) (lf 1581245)) (node (lf 66528037642281) (lf 7674737344151785357360) (lf 66528037642281) (lf 66528037642281)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 1116985074618007563) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 12013633548) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 8117504218126684389388) (lf 6107619411) (lf 6107619411)) (lf 62129722695729)) (node (node (lf 10403094675) (lf 9298239962830412316700) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 103366106218556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 8781650059574266019860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023639)) (node (node (lf 33537051025429) (lf 8264925065921484406828) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 7674539163777948139528) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241507) (lf 936838888352776228) (lf 15638241507) (lf 15638241507)) (lf 1144050660901912768)) (node (node (lf 95119098552483) (lf 8265105225299742343240) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 8781695088973470040072) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 1062946276331159600) (lf 136904835670185) (lf 136904835670185)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 7895963151853741735960) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1112518859728715788) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 8781650055176219508748) (lf 121510330785941) (lf 121510330785941)) (lf 16175177905)) (node (node (lf 117110136283283) (lf 9150359772062875484200) (lf 117110136283283) (lf 117110136283283)) (node (lf 1368215) (lf 990906279244038224) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 7305703371390492999706) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 121508719730843) (lf 8855392013067104190508) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 96766150443016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029942616135) (lf 12617187388) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 11342766243) (lf 9150593983432754987092) (lf 11342766243) (lf 11342766243)) (node (lf 48933166964745) (lf 6936669403027247153164) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930667) (lf 8560181066288524214332) (lf 68727060930667) (lf 68727060930667)) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 9150548914451132366872) (lf 110512261243017) (lf 110512261243017)) (node (lf 91882494649641645491191848) (lf 1112519960850972708) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287348821) (lf 9932832788) (lf 53332287348821) (lf 53332287348821)) (lf 2023603)) (node (node (lf 10671546515) (lf 8265006128515753967656) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 5460866824533992112136) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8781541976481743814682) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 1564831) (lf 8265105211006091182126) (lf 1564831) (lf 1564831)) (node (lf 17114325179) (lf 8707655911099364409352) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 130855843250256) (lf 62129454243941) (lf 62129454243941)) (lf 3244315)) (node (node (lf 97318121824421) (lf 9150666049822886068324) (lf 97318121824421) (lf 97318121824421)) (node (lf 745549) (lf 8781388846397831544844) (lf 745549) (lf 745549)) (node (lf 1135039063399415980) (lf 8191345269503022563398) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 8560118009301034107016) (lf 98415418212360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449862223) (lf 846753701665669132) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 8781695128555888640080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1425566) (lf 9297969746852769595420) (lf 1425566) (lf 1425566)) (node (lf 33538661720085) (lf 936845484885434416) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 8707754996888236507156) (lf 6376104027) (lf 6376104027)) (lf 16980549845)) (node (node (lf 85232590831888008332066826) (lf 9298167911833444024360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026781) (lf 7674512142180183867400) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843409) (lf 129753378816036) (lf 1843409) (lf 1843409)) (lf 16980582625)) (node (node (lf 123158188507288) (lf 9298023806540972556346) (lf 123158188507288) (lf 123158188507288)) (node (lf 1581233) (lf 990866690986934280) (lf 1581233) (lf 1581233)) (node (lf 108807456308923179341512744) (lf 8560181059691454447664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 1080969471201902603) (lf 2483200005) (lf 2483200005)) (node (lf 130304812916909) (lf 891811141905858572) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 8781587004781436207116) (lf 14295916691) (lf 14295916691)) (lf 16175194349)) (node (node (lf 7748434236364146507923) (lf 8264916051025648255006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123072213014) (lf 936857579513495603) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 7674584209669826576410) (lf 68725987057693) (lf 68725987057693)) (lf 13872496543862660726840)) (node (node (lf 51131384569883) (lf 8264952087519248678956) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 8559982879317617229832) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789605) (lf 8781587017975575740452) (lf 15369789605) (lf 15369789605)) (lf 3318163)) (node (node (lf 95119098552453) (lf 8855446071655795523656) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 6493920523659648335884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8707854091473201627184) (lf 7449976939) (lf 7449976939)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 7895981166252251250712) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 1112519959240359948) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206549) (lf 6493947549655459119124) (lf 134705007206549) (lf 134705007206549)) (lf 132506789224625)) (node (node (lf 6641530511650192507012) (lf 7084360464600666636328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 1044949474772582480) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520860) (lf 8191147086930162090010) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68726792364093)) (node (node (lf 12684861581) (lf 9371909854331165917228) (lf 12684861581) (lf 12684861581)) (node (lf 4362592315) (lf 9127526408) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777123) (lf 114362497499206) (lf 131407277777123) (lf 131407277777123)) (lf 3178773)) (node (node (lf 11745419427) (lf 9150593984532266614870) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874249) (lf 8117261023746805940236) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623630630988) (lf 8560280145480326545468) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211615))) (node (node (node (lf 7379454317793297612932) (lf 9150620972045170425880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 13289021510) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769431) (lf 129752305074196) (lf 66526963769431) (lf 66526963769431)) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 8412616109902717845544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 6493884492663606050824) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 8560226083593100328986) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 2089087)) (node (node (lf 14966579351) (lf 8264979113515059462196) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 8117414143935113560072) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 15838576728) (lf 62129454243913) (lf 62129454243913)) (lf 3195173)) (node (node (lf 128104984289447) (lf 1112466082901360648) (lf 128104984289447) (lf 128104984289447)) (node (lf 647179) (lf 114358605185036) (lf 647179) (lf 647179)) (node (lf 62129856929895) (lf 8560289158177139441734) (lf 62129856929895) (lf 62129856929895)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 1044933528968298504) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223433) (lf 7674737324360576057356) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 1062971565098647640) (lf 1974385) (lf 1974385))) (node (node (lf 5436219405) (lf 9298023790048298139676) (lf 5436219405) (lf 5436219405)) (node (lf 103916265447589) (lf 96762929242160) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 8191291198819703324692) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 120407194837147) (lf 9371972902526925963304) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 8559955857719852957704) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 7674638258362913259556) (lf 15504007331) (lf 15504007331)) (lf 16712081633)) (node (node (lf 1017911383462019235) (lf 8486403099391829803072) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14295834757) (lf 1071931485487562760) (lf 14295834757) (lf 14295834757)) (node (lf 128108608659657) (lf 8117504237917893689392) (lf 128108608659657) (lf 128108608659657)) (lf 3506497))) (node (node (node (lf 1122437) (lf 1080981565829988419) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 98415686647820) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380739747986) (lf 1062926485121859596) (lf 981902380739747986) (lf 981902380739747986)) (lf 132507192074417)) (node (node (lf 83418980732527781374738436) (lf 6641602578033813061672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515671) (lf 135802974306374) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726983196) (lf 108861986488346) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8389615707)) (node (node (lf 51131384569869) (lf 9297996777246626889772) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138605) (lf 6493992579054663139336) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443580645) (lf 11811881008) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 125906229502117) (lf 8855473093253559795784) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457260597382) (lf 666609716570521612) (lf 126457260597382) (lf 126457260597382)) (node (lf 8255299691) (lf 8781650074967428808752) (lf 8255299691) (lf 8255299691)) (lf 3260753))) (node (node (node (lf 13355901063) (lf 9371720692151699734552) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 990890334245060628) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 8117261028144852451348) (lf 52232775721031) (lf 52232775721031)) (lf 2023669)) (node (node (lf 7822230220957683957892) (lf 9371756729744811786280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 1071971072536854608) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 7305757414586021543962) (lf 69825498701915) (lf 69825498701915)) (lf 139105067180253)) (node (node (lf 8117414155484147122316) (lf 9150593961442522431532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341883) (lf 129751499767816) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 127556637229126) (lf 131407143526599) (lf 131407143526599)) (lf 3293461)) (node (node (lf 15503515783) (lf 9150621006130030886998) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 8781343810401557757964) (lf 13490512009) (lf 13490512009)) (node (lf 110016824868412175078228012) (lf 8117504250012521594950) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375457))) (node (node (node (lf 221195) (lf 7084306414808068325404) (lf 221195) (lf 221195)) (node (lf 1080961229026328744) (lf 2023512) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332287332425) (lf 792714904183635988) (lf 53332287332425) (lf 53332287332425)) (lf 8389599349)) (node (node (lf 10330573028832560988180) (lf 7896161319033439420456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 630578720528236552) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 8191345245313766752282) (lf 53332690051153) (lf 53332690051153)) (lf 14093884496544902398014)) (node (node (lf 15100797085) (lf 8486403092794760036404) (lf 15100797085) (lf 15100797085)) (node (lf 1441187618913452080) (lf 7674737322161552801800) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 57731273269289) (lf 129757136912476) (lf 57731273269289) (lf 57731273269289)) (lf 3211569)) (node (node (lf 128104984289445) (lf 1112479277041090568) (lf 128104984289445) (lf 128104984289445)) (node (lf 1917146) (lf 127552744914956) (lf 1917146) (lf 1917146)) (node (lf 69826438324271) (lf 8781713137456840015942) (lf 69826438324271) (lf 69826438324271)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 837761893560287243) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 1071931486091722760) (lf 33538124849165) (lf 33538124849165)) (node (lf 15034097864) (lf 8560181039900245147660) (lf 15034097864) (lf 15034097864)) (node (lf 62129856913489) (lf 8707908159957497610334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 149538950479880) (lf 8855401011470265925660) (lf 149538950479880) (lf 149538950479880)) (node (lf 6936804533563976614036) (lf 1112518862144634928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 1071938082557329428) (lf 16846151899) (lf 16846151899)) (lf 974935)) (node (node (lf 981886983818403986) (lf 9150666016837537234984) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 84671522357256) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930430972003) (lf 8707655926492527198244) (lf 59930430972003) (lf 59930430972003)) (lf 1144052860462170336)) (node (node (lf 88253503491431971867082756) (lf 8855401031261475225664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14228717700) (lf 8560289124092278980616) (lf 14228717700) (lf 14228717700)) (node (lf 136905372803301) (lf 8781587024572645507120) (lf 136905372803301) (lf 136905372803301)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 8855139800492854706200) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 1112511163147206668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327672078421) (lf 8707854071681992327180) (lf 64327672078421) (lf 64327672078421)) (lf 16175177961)) (node (node (lf 99516071190675) (lf 8264916056523206393896) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466519) (lf 1112518863621029958) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 122056126218266) (lf 123709890978005) (lf 123709890978005)) (lf 16980599003)) (node (node (lf 14832345243) (lf 8486403088396713525292) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971885) (lf 738665111585325064) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906676901) (lf 129754184122416) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 8412526037914533249156) (lf 8265105231896812109908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 8707529812508821061644) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943843) (lf 7674737350748855124028) (lf 16040943843) (lf 16040943843)) (lf 3277145))) (node (node (node (lf 79791760605869319544422404) (lf 9150539907251877609496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 1112503467505221658) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568553951382) (lf 96766955749396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2007219)) (node (node (lf 5838725143) (lf 8264979106917989695528) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 1112518865231642718) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 891797394520850458) (lf 69825364451415) (lf 69825364451415)) (lf 16980549821)) (node (node (lf 1302683) (lf 9150611975841031946284) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 792708307113869320) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 120960238452816) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490073)) (node (node (lf 57727649128485) (lf 9298239994716249522262) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399305) (lf 7305649320498383061004) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823917) (lf 8781587036667273412678) (lf 132507057823917) (lf 132507057823917)) (lf 3195245))) (node (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 16577708126) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 8707655917696434176020) (lf 66526963769417) (lf 66526963769417)) (lf 8389566517)) (node (node (lf 84122774184073) (lf 8412679160297501147176) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393243) (lf 8707493781512778776584) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025212113) (lf 96768029491236) (lf 123710025212113) (lf 123710025212113)) (lf 17114718399)) (node (node (lf 12953297049) (lf 8855401024664405458996) (lf 12953297049) (lf 12953297049)) (node (lf 12953559225) (lf 8707754990291166740488) (lf 12953559225) (lf 12953559225)) (node (lf 66527500738633) (lf 130856782774366) (lf 66527500738633) (lf 66527500738633)) (lf 3506485)) (node (node (lf 101716705222793) (lf 806241099449761800) (lf 101716705222793) (lf 101716705222793)) (node (lf 7315628109) (lf 7674638245168773726220) (lf 7315628109) (lf 7315628109)) (node (lf 110621361578709332299202606) (lf 1071971067906162768) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 8560081976655523119240) (lf 1112497968739041288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449747535) (lf 8707655913298387664908) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8560289163674697580624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11678236806) (lf 8264925057125391384604) (lf 11678236806) (lf 11678236806)) (node (lf 1466531) (lf 891809487940640816) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 7674737328758622568468) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16712114389)) (node (node (lf 828746454143238280) (lf 8486511172588747358248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 6493920521460625080328) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 120957285662756) (lf 15101305041) (lf 15101305041)) (lf 17114800369)) (node (node (lf 123155906789528) (lf 8855473082258443518004) (lf 123155906789528) (lf 123155906789528)) (node (lf 12953526449) (lf 8560226073697495678984) (lf 12953526449) (lf 12953526449)) (node (lf 62129453998121) (lf 891809489148756016) (lf 62129453998121) (lf 62129453998121)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 1116985074618228776) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 16577036300) (lf 97318390243469) (lf 97318390243469)) (node (lf 102157552558725185994768402) (lf 8191291194421656813580) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 62129722499121)) (node (node (lf 14161191059) (lf 6641584558137745408030) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 990895284127760444) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 8707908119275567382548) (lf 1810525) (lf 1810525)) (lf 66527500640313)) (node (node (lf 51129237069845) (lf 9371729710346070769708) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 693629115311538184) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474425509) (lf 8117504231320823922724) (lf 128108474425509) (lf 128108474425509)) (lf 1135043461647171776)) (node (node (lf 125905424130211) (lf 8486466154184659615816) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 8781713103371979554824) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579048063144) (lf 1071953475720118320) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195211))) (node (node (node (lf 1122439) (lf 8264898033328603856920) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1071933684510515212) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 8707908114877520871436) (lf 14295916693) (lf 14295916693)) (lf 132507057660081)) (node (node (lf 99516071190661) (lf 9371720700947792756776) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 999913478498795600) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 7674638252865355120666) (lf 139103053717661) (lf 139103053717661)) (lf 16846250171)) (node (node (lf 10537312397) (lf 9150539918246993887276) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697948) (lf 103363220307976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029942616103) (lf 120958896275516) (lf 61029942616103) (lf 61029942616103)) (lf 3440913)) (node (node (lf 11745435815) (lf 8855473099850629562452) (lf 11745435815) (lf 11745435815)) (node (lf 57729259986953) (lf 7305604284502109274124) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 8707755018878469062716) (lf 62129722712109) (lf 62129722712109)) (lf 3293533))) (node (node (node (lf 756688309476966532) (lf 8486511163792654336024) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524526761) (lf 12013928496) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882133) (lf 120956211920916) (lf 66526426882133) (lf 66526426882133)) (lf 2056419)) (node (node (lf 14429642899) (lf 9150449844055423057960) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 5682227753418909384712) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 936833390794637338) (lf 122610245099679) (lf 122610245099679)) (lf 139104664395965)) (node (node (lf 1826975) (lf 8855401021365870575662) (lf 1826975) (lf 1826975)) (node (lf 12819226783) (lf 8781442887394336833544) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 14764703832) (lf 66527500755045) (lf 66527500755045)) (lf 3277083)) (node (node (lf 92919941079177) (lf 9150666050922397696102) (lf 92919941079177) (lf 92919941079177)) (node (lf 876621) (lf 96766418878476) (lf 876621) (lf 876621)) (node (lf 1135037413930598572) (lf 8560280150977884684358) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 990890333439754248) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8117414146134136815628) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 8781713142954398154832) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11678236806) (lf 7084387479601361141788) (lf 11678236806) (lf 11678236806)) (node (lf 93091568025198314593337380) (lf 936847140595564592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 8781541973183208931348) (lf 6241869851) (lf 6241869851)) (lf 16980549813)) (node (node (lf 85232590957988797898440714) (lf 8486529186987256873000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 666607517547266056) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 130852890460196) (lf 15504023779) (lf 15504023779)) (lf 16980582593)) (node (node (lf 123158188490904) (lf 8486403096093294919738) (lf 123158188490904) (lf 123158188490904)) (node (lf 581699) (lf 999873890375893000) (lf 581699) (lf 581699)) (node (lf 108807751488355205487591464) (lf 8707755012281399296048) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 1080973869248479299) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 1112497969007476748) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 990868890010189836) (lf 14698602707) (lf 14698602707)) (lf 132507192107217)) (node (node (lf 1220629) (lf 9371720695450234617886) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 936857586157355078) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 8117306067439661121562) (lf 68725718556701) (lf 68725718556701)) (lf 16712016057)) (node (node (lf 33537050976269) (lf 8855247897879028072492) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919622172) (lf 8707556831907562078216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081112293) (lf 103365904662576) (lf 134706081112293) (lf 134706081112293)) (lf 3514795)) (node (node (lf 125905692598437) (lf 8486529204579442917448) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 6936642381429482881036) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 8781641067768174051376) (lf 7315742819) (lf 7315742819)) (lf 3178833))) (node (node (node (lf 1237127) (lf 8264916047727113371672) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 12013699092) (lf 16040583343) (lf 16040583343)) (node (lf 16443416725) (lf 6936669407425293664276) (lf 16443416725) (lf 16443416725)) (lf 16174948529)) (node (node (lf 7822122132367603810436) (lf 8264952085320225423400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 1112516665268830288) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 8560081968405024210970) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 14020088513050675216444)) (node (node (lf 14832345229) (lf 8412724198492798189612) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 120955406614536) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 13288276038) (lf 128108608643271) (lf 128108608643271)) (lf 3195157)) (node (node (lf 15503515811) (lf 9298167937122211463254) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745161) (lf 8191048000041778364428) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 8707854098070271393852) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277151))) (node (node (node (lf 900812294652502150) (lf 6346436651858344083484) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 16577511494) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348761) (lf 130851816718356) (lf 53332287348761) (lf 53332287348761)) (lf 1859763)) (node (node (lf 1253401) (lf 8486403086197690269736) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 6936606350433440595976) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 8707800036183045177370) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 69827243663455)) (node (node (lf 14966841503) (lf 9297996781644673400884) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047702584) (lf 8191201120230085984264) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129454243881) (lf 15972810840) (lf 62129454243881) (lf 62129454243881)) (lf 3227941)) (node (node (lf 128104447402121) (lf 806225706286743560) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 9395961868) (lf 876635) (lf 876635)) (node (lf 69826572574827) (lf 8707863110767084290118) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 1112516660436992008) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965257) (lf 891789697939456012) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 8560289170271767347292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219401) (lf 7896107269240841109532) (lf 5436219401) (lf 5436219401)) (node (lf 103916265447573) (lf 135801497911344) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 8560226080294565445652) (lf 16846135515) (lf 16846135515)) (lf 991351)) (node (node (lf 837756402579759250) (lf 8855473075661373751336) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064438813) (lf 8707529810309797806088) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772442787) (lf 792723700276658212) (lf 15772442787) (lf 15772442787)) (lf 16712081601)) (node (node (lf 1351717) (lf 8855337980866691924032) (lf 1351717) (lf 1351717)) (node (lf 15369576581) (lf 8191345235418162102280) (lf 15369576581) (lf 15369576581)) (node (lf 128108608659625) (lf 8191291214212866113584) (lf 128108608659625) (lf 128108608659625)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 1080987063388209219) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 135799081992204) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 1071933684510818316) (lf 1744981) (lf 1744981)) (lf 16175194321)) (node (node (lf 83418980840616371656237074) (lf 6862963506918730334248) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023609) (lf 990900781685899334) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715726917660) (lf 114359544709146) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8389615675)) (node (node (lf 10537361557) (lf 9298023798844391161900) (lf 10537361557) (lf 10537361557)) (node (lf 106115557138589) (lf 6936714436824497684488) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638241445) (lf 120958090969136) (lf 15638241445) (lf 15638241445)) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 9150620998433449492552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 8117234002149041668108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040960235) (lf 8707908134668730171440) (lf 16040960235) (lf 16040960235)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 7896161310237346398232) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 1112485875318915098) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 7674584206371291693076) (lf 52232641372183) (lf 52232641372183)) (lf 2056437)) (node (node (lf 7822230220957885309060) (lf 7084387486198430908456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 1112519963803762768) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 8117414153830718210074) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 1302559) (lf 9371954890327439704108) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 129755660517446) (lf 131407143297191) (lf 131407143297191)) (lf 3326229)) (node (node (lf 8486285992611741450374) (lf 9298194958719975735382) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 90169349013516) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016824881924623227781164) (lf 8191291226307494019142) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3514795))) (node (node (node (lf 1155085) (lf 8264898035527627112476) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 14765416540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 8117360107336654782484) (lf 66526963769429) (lf 66526963769429)) (lf 8121131109)) (node (node (lf 84628054252196339615170568) (lf 8265096200508301541416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11585104751533025091634) (lf 8117197971152999383048) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690018385) (lf 8560280126788628873242) (lf 53332690018385) (lf 53332690018385)) (lf 17114816735)) (node (node (lf 12953313433) (lf 8855337974269622157364) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 891787498916200456) (lf 12953575613) (lf 12953575613)) (node (lf 66528037642341) (lf 130856648556636) (lf 66528037642341) (lf 66528037642341)) (lf 3244337)) (node (node (lf 101716168319113) (lf 12013600776) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241787981) (lf 129751768203276) (lf 6241787981) (lf 6241787981)) (node (lf 110621361578709332567834702) (lf 990906273405534288) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 837761894164414504) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 1112473779751305228) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107839688) (lf 8707754992490189996044) (lf 16107839688) (lf 16107839688)) (node (lf 62129856913457) (lf 8781713156148537688168) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 9298122869240100470812) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1112519961656279088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 8560280123490093989908) (lf 14967070875) (lf 14967070875)) (lf 2040055)) (node (node (lf 981886983952621714) (lf 9298275998224501112872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 6493947543058389352456) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745951333) (lf 8707709969688055742500) (lf 64328745951333) (lf 64328745951333)) (lf 1144052860462170304)) (node (node (lf 88255274378863047984037892) (lf 8855446067257749012544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302459524) (lf 8707863076682223829000) (lf 15302459524) (lf 15302459524)) (node (lf 132506789388457) (lf 990888681219489840) (lf 132506789388457) (lf 132506789388457)) (lf 3260743))) (node (node (node (lf 1220741) (lf 6346436649659320827928) (lf 1220741) (lf 1220741)) (node (lf 1062952877965025420) (lf 1044933529236733964) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51133264076821) (lf 8781641047976964751372) (lf 51133264076821) (lf 51133264076821)) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 8412490009113151242280) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564839) (lf 1071965574978715718) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 129752707727386) (lf 139103322218715) (lf 139103322218715)) (lf 16980598971)) (node (node (lf 86322065875085) (lf 8855337969871575646252) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 8191093033839028895752) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547813) (lf 130853695766576) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 8412526040113556504708) (lf 8486466160781729382484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8781316788803793485836) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846282987) (lf 891816086218522684) (lf 16846282987) (lf 16846282987)) (lf 3178845))) (node (node (node (lf 92919001325703) (lf 8265105198911463276568) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477613) (lf 12013830180) (lf 4362477613) (lf 4362477613)) (node (lf 1108003719927611542) (lf 103364025614356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056439)) (node (node (lf 10268893331) (lf 9150422822457658785832) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 1112519964743286878) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8117459189826991996954) (lf 69825364418591) (lf 69825364418591)) (lf 16980484317)) (node (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 8117360100739585015816) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 122059750096976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522841)) (node (node (lf 57728185999397) (lf 8855473106447699329120) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 7674584201973245181964) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590573) (lf 990900775847395398) (lf 139104127590573) (lf 139104127590573)) (lf 3244397))) (node (node (node (lf 94568470126724) (lf 6862963500321660567580) (lf 94568470126724) (lf 94568470126724)) (node (lf 434227) (lf 16577790056) (lf 434227) (lf 434227)) (node (lf 53332287234073) (lf 8781442893991406600212) (lf 53332287234073) (lf 53332287234073)) (lf 7852564533)) (node (node (lf 10268893321) (lf 8486466136592473571368) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221082) (lf 8781280757807751200776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321437) (lf 103365099356196) (lf 15101321437) (lf 15101321437)) (lf 17114587327)) (node (node (lf 15100780697) (lf 8412724202890844700724) (lf 15100780697) (lf 15100780697)) (node (lf 12953559225) (lf 8781541966586139164680) (lf 12953559225) (lf 12953559225)) (node (lf 66527500738601) (lf 130857453863016) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 128105521225897) (lf 792708309194244104) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241755149) (lf 792710506137124876) (lf 6241755149) (lf 6241755149)) (node (lf 132507192090799) (lf 8191345275000580702288) (lf 132507192090799) (lf 132507192090799)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p24138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e260b387889bb7376c3668dd48ec3307c3668c1887db0a2c1f68df11a990fb676e86cb07da0fa41f184930a0213342648121029604f421b8e85182a321c66d802901421d8403d4e8582ce3b3c04a809715e11d8639d873f10061fd43b08751021e0c5405c4e739d660b2c35787269be310147664dc7812a307a6a0c1bd05320b2a66eccb51bba10346eb4cb5880e10146f847e38fb2320409081270102335400b81611d911f16284841c8f13141475c4071806604140fb80708eeb196433386ea8d071a0c37546bf8d7e0c02208c43f1b7d0a2e6a087e3051604841298ee6851710443f18e4d05161dd46a6803b02ba059c670840d010205d477184208eeb0fac1f483e31db2022400a833319c6337c2e987e10fb21fac62887c5097210fc66e433382720202145c7e31c9a0a2c0ab87d907d60f8c6ab85d30fb6200c3b08e8518c10a2e3f18e4d1d9e02240468015003a0914041828b0fc610446a687d90112010c7678e4d06da098c286841d031a0eec65a428b84a60fac1f1823b1692355c2e987dd0fc220143f587750f12099419981d903c60a2c0de85371aa932d60778cb499cb238418488d2996b0fac1f18d570ba61f74402873516923184012805c8fc710441f583e3196a371c5518aa1181636f410d80910ba62da40238ecf0116055c0b3816502ba058c6e18cd5081a1f8c091812b1b9204846408dc1049a00c40808509059639cc0c74cb5882232d4778816702ba3ba42068ce517d604d40948cdf19b63bde2848e929de332d4767808900362fac0908091026a04a45bc8e6b164532d676e8ef102ae05745f58cb507d60f8c3f185d31aad3bd6023808a8fc70fb41f483e30fb61f8c40187d10ec21d0c086800500f53bce2068c1b01222dea778cecf169202445f54eef8a1a3a4a742c3ed07d23a12776c50d08413bae080806899cb30840948ce49dd3306c0948ce09dcf0204772c085007208ea771c63719c939361078211043239346914ee18a06108276fc7eb0f113b7610c8217183d1d163c687448823104420281671aa53b3604a8c1a8f8320143e04411880e3b342084edb809e117a76ccec5002a022276bc7e11c8e12da76ac49309d53b366a082191aad10461f583e31d9a174c3f087eb0f8a104404a809707d20f8c044808d1d9e006c00a8051009e2bc45bf8a0516d2281c762824f16f20b2c25884b7026610dc0908b0b0206033a769c03b0a6e0e7a768c0a51cd53b3e02380889d9b025c044804716f93b2e0528ec9893e0462763c6fb1b913b160a780809d871a9435084ee9d830aec337855a9d7f18d43064ebd8496022a75dc09f019d1d9e3f587669d731bec27546dd8da61b743394eb7809a0f541da4eb59d321f1a759c37b07160b2a758c289050e0082757ce250ba53ab608280689d5730e427c8c309d5313e45c74ea78aa20f4c1da4ea58e4e180c3904ea382ce13a2750c03f08960e7274fc16302ca0b2a74ec035073d3a6e200802900f638942e84e998fa21f8a74bc0e708b93a56177820a85ff0a1417f4e938c6e1082748c4470ce53a3e324842086c7140426642ff86c60bfa746c7f50e6d3a2e21b84c89ce70b9c033480f9ce6203a17cc8050fb90a0614082f89d131e3c743c811101d3a16050810c9d071e643ed4e81821a39fe713873a9cfb10a422f4e7b8f96200c3d7477b8ffa1dea73cc0b105211e0640887809cef148c3394e75947e024c50a4bcd826a32123ffc13317990a4613f829081ef1ffc07b433985060ce416f868f054139ce40887f69ce30a14362830499071e4c3fdc7fd0ff51ffe39787fe854b0a0c1524c4f85060b7c15047f1989e04ac64147318e621fc43294e6f8ef21d6a3bfc50f0ab91de64058778855b1cc43bf82ac8ebb074c300855e8e5f1cbc3ae429f85060a7a151c283054539b669e822117cd214e1118d2e85ef0a0417b40df81be041a425c85308ee212a0ebc19103ad1d4e3f587529cd7126408c429d85060a7243ac875119a0c4c46b4e6985ae0b444664e678d4a038c214845c9ccb1a7c342885c9cc71a2c3758e618cce150272fc28505fd396634f8e589c671a34375434f869e0dcc1568e330f1d23e634f88f89cbb1a8c0e785150ab5396e32b866908a1396617786870d61395e0a5844b0995395605281189ca7053c728c03b0101393e176820a8fb3051c01bc03701010de61c4837905951cb639687d8846b08d4726c0390105240e01d839e90d300ec0414865844e020a106c1cb0abd081e10382b30419217617786b090b3216442e886508ca21a247cc2f10d61217e42f89031216119447c485f90be23ec23388f690bf11b423b88f490b3215c42f846710b1215e236847710ad392e0e9850f0ab506ce044808b00d601a4074836705da06ca724c7411c8f1fac3e24e45885619ca721c5b707e9390608080cc9c7f191c2104e3d892e0fd271dc6cd0ba90806100806a9c7301ac0348e3785da08123ccc8030f3138d630d85d09c6720443bf4e3183e601aa717c1fb00d524f62a2893c9c5b191c20f4e2b8a7a178a714c0ff0595389e40187609c4b1f8c3e887428edf1cfc3fa876e855714842e842a985520aac1b741b38d46072c16541a7834e06cc0104e2383a615822b2c56513ce15ec48c45658aca15a448e4e218396156a0f6c0e308b906b60ff81ed059506960d281ad0041) (q (ReplayFast.packedGroup 6 0x14f474e4f2d845e21a2795c0410a7a0e8a794c3650d8a1c0273bc52f1ced3c9e287855a9e4b3b1c1fa4f238112013c1654f218852117278fc5b70c62178a78ec02f01053c6e2db862b0bc51af635e83f49c5304147144f0b891a3c2a78cc4e30f9e1e7a78bc0cb05411cce3cc87329e2b190429885e29e2710b40564f118142049c0864f0f81420432786c6c30ce53c2e27984b29e131a442a04f07805a068c05c851b086e0e8a40ac6f30ca62052782c20f10d1149e0c985269e0704dc72a4f018d92023412483009df7013477d4ec18322008274dc38d0c7209e274bc131005201ea740c3ef096d1fbe09b87ee9bc714b429f867299bb00d40268f00996b389c247810d00221caa554c0a1021d215e2a2828e90230a3c405c5f910131fb43d04805806607cc033480382f2033a3fec03f08960e8a3fac4910f9503ee07d81030595149e293854d0a311fce125808c8fdf029406747eb892a125c29686728aa315441da41fd80a63a9a0f5c1eb03fa0b2a3f3c05301111f5e0fa827a8367011c0d947d180e63a6a3e5c0291d011bd610c8aa88d57120442b46978d2e1aaa356c6970d591aa634b86a88de71a6437a43ad8d321bca087c075021d0ea61c783a8851f0e3c1d6410d80ea043213fc27f051d0a4e13f829287570e3c1d5407b80e601ea3cbc1371bc51afe14286be8f1b33742018cb48f0f1e5c3c3475f8f2e1d7a329c7fd0ca51dce3c687728ed31e343b447578f1a1d5a3d3c8050f4d1db6402876c8e971f5c3a547498fde1d223dec80b10111e0e40587828ed720443b5478b8fa21e2a213c7eb084d1eee3f587bc80271fd400947b98fea1eea3cec7f50f391cae401872a8e53200c39447ad90061f9a3d5c8030f95194e3f98652884f1ee421343f18f560fc23d4c7a907e11e9e3d383f08f4b1eb41f8472b8f4a0fc2009c72b00251ca639480129cd310c474b475d8d461d723bfc6a30efd0b6e16d8e6890bb1a7c42e4e4b8d46392a106c6a304190c1614283048e031a8438046b18d3e1ac2056c28901590a8614182a08abb1a8c2ae4e238d46388a2b0c6a30ac1156635185589c431a8c710455b8d46156a2afc6a30abd0656143819483db1a940f6445b8d4a116a231c6a508c51176352845c88c31a9423046658cca3b02732c5a11cc91f3e3f587ce9d0301cc09180a11d0201ea780c3d500d53bfe02084491dfb14fc1d14ec7892e3b1a77dc3d500d13be60ae8ece9de7091c16547ed8fa21fb2778c5250a6a19ca774c3e11d413b9e1f0839e8eef05743bb8e6a9d47124c2808ea2833301740cc80b29dcb092c3064ee38092012c16545fb8b5a17ea76ec5450b153b6e0a78ed9805e020239cc78d0e712aee2638aba9daf141c2104ed18d9a12da0e0c1f9059506e60e0801903713b2e028824d01151a2e34586ea9d9310ac2524ec7892a19ca66eccdd0812102c7054eb99d6a1752101c20305951a0e39186830e491d8e40287629bdf127c0b58dee9553086c5f4473d900a1cf2037c04700dd2a9e5538aa905953a4e0d782069c9b01041cf4def8eee04626f5cdeb187204b45e74deb825204d467a4de382ba3b42671c6cd0ba51e26023803100cd1bf637e824f0c1d0f8e1f583e907c61b346714303850a0c0a180c2850601099613284090806378c13284090806357c132840308163594044804f0a0a1bec3c48de989da379e24d845f8d4a117a6f1c1671abd37160488bec9b8710a43394aa38c662a8a6dec51b0b21338e76b85d295471abc38f4aa18d9a35723f1c01d03751f7608f877780360222303c60707e910461ef8ea08667146c2e8426584ca2a8c55087dd19c637042868dbd181610743ec84210776320431b8649082237246e2840d1b86059c3f18ecf01122da400a804300a2013c01281e306663acc66a818d014203bc3bb4dbd8a1a108431b8dc9081a370c0b38ecf01222da2671c7dd04ca094c6718e851815338e3e2809107ba2da23eec2651b7a10146e185050fb932262598ab98f821ec23eec2651b7a101c2028dc31d8e372455181670f120224276849b1db51d860b58eca8a071f7440287b087db0254605428b8a063a4a132c3ed0a1a0a2c55c83ed0ec2108420e83bb04ca37a431b86491bea37cc2068def00760f740408b7d1bc604840f181670fb204e40448c8d19c6010c21f802501e202843bbc05d016a1d3e39a8737900a1d3a132c3bb1c9a1b3431b86491bd6379c2068eb900760f740408b791bbe04840f18167028e04e4044808d1912337c0218245004a03c4050805d0e6a1cdc40287f50e9e1ddc059832104c91d861458ab907da3b643b08ec908393b661458ab907da1b3476c8de5081a3a4c6f54ed985162ae4366876102ce3b3c0488b789573394c55c4ec987ba02445be4abb9576132255cc3ed0a0e0fb455c84210c6e3b243e24ecd838e0942764c3dd1de630840488b7e9d8700fc1d14abb8892110c73e47518fea1d4255cc3ed05161b2c27e84930992124c27e8167156f3b0c274808908523b6a1f6cd4d0516101c20283ed1d721b2c0b3808d011201440278ab70d9a2af455d8ec91be92ade0b38ab7157237ac764ceb3049e141437d8721031a0bc41654eb99bca1b346f743ed87da094c742c14f1dca3b121b1c49306c539f66ed83f49be31a9473e4ddb8b7e16f433943ed85160fb43b080951bb5) (ReplayFast.packedGroup 6 0xa3a2e6c6cb0b9940761e8841ea03714a429c90199d8e132280bc35b04a14056044818d009e0144759501381d21172808c15d0fcd403e1e8839ca01b1a34228500b82ce1f9a804c6e10bd13e7624984ff1f3903d616780f4a00f05ac08f401f80760e8a00cc01f0032034a802c05307653d9600a8f64a007007c0de4e7f8b820fd249ac035074524a623d86790d2d22061da845e8653378c191c04107450c5e1918329062e25aa43ec929125621f41848880925724a41868313125523ce11189348b07160c479856b11dd043e0508029021e39fc03d493388ba0ee2494c87f12520c7c499500194ce29c404b89f69fff085c4298d3c9b070a141418d829ffb214c5f3493b9ffa254c20b893a9ffb105420c893e9fef3fdc5fd4cff82a20d2249bc22119fd24d610e8d0c92633ff449b8931061224d27fecffd12660c544954ffd861e0c8449449cd819227327fdc0190101175e1c2818a8b9f173c1f385d69ff3052c225803f01a93e360a886e309a1360e0a883850dc60d1a0d1c1dd051a068a68fc62d1f95148e2918ec69a3b039c0104d1188aa26925edc5550771184e35186a10c25273634a82a28fab088c1108d10869f0d3c6c1821d1a390d3e10b82131a3d095e74387d48387095c0e1834e938b10043e5457b880a13dc20d45798af215ea4e1c21b042a08645ed49b787e6246631685e0833319ec0cc45878f02201a2c1c5850ade26da2b6c56d0b06161c48c49bd8d461a84305405580aa0ed24d9c03d019926c61de83c11721216622a84f7077a2692355c8590d5626c42378469138926c64e1847913991aae23d86ab08e626f2476c5950efd160601e80d1019e0a0c7c6457991da16042c3857912251606476891d0b022792476c5830b1215f4488457b91da15ec4d8857f137115ee2bd8585136523b647888f30aee23b27fbcc0308aa2ffa7fac5ad080e1caa086c12b091e04327f9c48d080a1e9a7f8c06900d6071c71b4f8b805e3e2a757c4011d5e01ea735c13d1cd53fbe0238068836700d40d94fed820a3bca788c48f1e213fae21f8f0a9fd30e140c74fe78ed21f227f2c73b00f53f8e0818387031d3f860ae80889fbf0acc0834fdd852e03327edc04507553f660238ebc90bb169442e4fd78c023f560e9855a8d7b008475881cd05951aee35d86bc8aa3005400e81be849f093c0b2808c87b30f6402685509fa7399472c83a088b319b416284590ac13f4635c82809f9f014c0454fcd86a60dba07ac0b101e939ee202841b1cf613827e5c5b70bc93e6e24983f48c6301047cd460d8c6218327d0c38f1f413f2627a841a9f8f15147e2c58d1f871cb43d04fc186d61c027dfc20f00f53ef62d586cb0bc93e9601c8ec49ee31cac3ed85d29e6b16dc2f04dcf8c6a3cd2274c49309d136fe1f985e29b0304f424c84ca9903013c1bc4865889e3a42009cb471f4a350c00983f707f221947298d8090cb394c6e740139f4a1f647d28d430026320472980251b8239446df84f9087e048409c80f110ca3352009cfa51a860eec01d80131ca1219624780a11ee1004e0908045071e317c6a288651d8a009407881391a8e32cc27c843f091e004c3e184b28ec304dc3b043f187e23eee72384b09f731a7c2d34f4b8bd2178c35d8f4a9f4b3e945a343398c8214c42f481f51f720ce40dc4fb983ea08a413d4f1b8a623c6a7dbc16701113e967d28d429f0b3c2c2468f849f6b1b7c28584cd07e617827d9c66d0b813ec6020853707453ebe2648fad8b7616e47d5c449088619ca7d4cc0d01e22eba7d3c0f101693e960498be89f471cac3d74dcf9e5a373a3b9c7730fc93e8642b85ad0f513e7e37d84ec90cb34bc4328cfe9f3b1b7c2644f9b8a7a3b9a35fc6bf023d3e663ce87b29f2f3af402882729f2b123c3d34f9382ce1fca139c7f304963a7c1c381f104e53e462db860e9f1f07dc0f381a51f1b028c165416d82da02227b0c49d09363e1a3d2ce990f493a3624e83f48f531e743d446a987be3d820a1c02f028602020ccc2d10d51004e05080751d1a1d440cc80129f1708bc0414f89894612847c3c5290a7219ca7c2ce4707e106ce02681b29f0711d423283aa9f0314dc0de4f7f88aa26a27bec03b10c93dee1ea8ea083670f540d94f7988aa25227bbc74500f53dd607484609c6b16b471a420383de080a7b9c40d0e5506ce1d981b307693bce0448ef301153dc625980b50eaf1d5c3e44f6f849a093c165416f82da05bc1654ef386ce3bca718c033008e38c27b6c43108bd3dae24583f49ed3124c26448578816215a7b3c3650d8a0c027b2c01d03791b9605080b4889b1b9422684ce886b10d43394f638a7a1ff23b2c7510ec93d862988e9c9ebf11547a74f5d9d3e062a7adc545134d3d6617382049eaf059c7674f5588aa3c2c7a28f4e9ea73b2c74f8ece9ea3142c2664f4f881615141d44f4d8b763d2e2dc86729e931a5414f4f47806a14f411481f3074606e40dd8695003a019c080810505413d163ce87c29e8711541d54f419d8e19cc2dd83f49e7318ac2db85331e713cfe2ad8f3d8cda117221ac0a708693cee00f81ba81af14f472640d181ae005c0684f398a4e3cca79bc4a10ce53cd63f9824b1d9605940b18e9f035a0e1c13c4f338bc23c963728f249e0705747814f0f82463c3a77dc0351df507ae0f580669e631b7c2f04f2f87aa))) (q (ReplayFast.packedGroup 6 0x1ea8adc38122b5459e34f86a10e490386070818ea2cb2adc39d40e181c2062a8b1c50b09a313440c790530e4d458622a90b4a2bf16b430c85d2a2bb16b430c85d0a2b7089413d42d3826a0b4a89fc6491dad051624c8145099943be14d90ee9ed313f47b4502781262d9a051c45b0cb610a4051902702920a7a7f2c123227e3f928acc9cb030626728abc73d0f6215ea8aac04721823d4a8a9c14b09a1454620490c69c5f011c717514f8c361894706514d83260082069c28301a51bce0e9855e89f717bc27042578de6095c27d5139880e44e28a5c09316c945261098d22a28f088467e4d0d842634328a2cfcf03a642828a1c38b031d450614b80d0a27f1034863513d81e2049c05a513b8c0618242d351398b5a17e289bceb50b9d44d6044801b019a0b7c0c2513385320342281c503083544c66d58d890a8a36ba897c6a50d4213b2896c2190d9a173a101c2031c5201ba895c5450b1944a60a4829b01a1449e366812d096d3f262028fc89cd7057473551258f6615ea891c23d069544864848263133d447e73483b8a18300cc08290c0a23b071c102511b808a3d0a88cc5ad1ee5445e2d6840b0e5544562d6840b0f4d444e10c86cd1ee144460928aa8a21f064c28c505180ea4142886c6cd0b5a174a885c075219144260f18c46a20f13c420d51058dd61c7a881c16b0fcd41462478ff483d307a420d42c185824142880ce990b9d43fe1418287037943f620184051b150cee15a820481fb06ac170833b0539028e01880fd0146033a87dc1f703ce0b2a076c0fd014603b287cc6230c3236e270fc6210c52387a87bc36104a143d61b4835b0e41338e10c8ce28fbb05ac3ee50f39cd200827b8c5ad0c363dc2878c00f017107a67fa87ae838307a40e050ef814a05044d950c780ea431a850c7e721423f3a876c04700663ac2875c249011a0d7413b4f3b802e3cea874c283050e06fa873c4e7077105b6027816ca1cb123c09584b6a1c70fcc2f24ef380a23bca870c0530fce058c77950df8d461a9402983b8a1a708a4320853303ea3ee40dc828321a54376094812f1601436e1248165010d4366247848d1655435e203840316fd434e869824704923c8c86ac38703fe09ea869c08b011a09d40278165035943460808788a19f1a8c1dc5057845a415a866c5e107e61322865c4070c3a106a864c405218f124439550c583721544135808aa187123c2468cea823b0a24142811c8eef04f43bb50c183ee019a79bc4a31e6d3bae0238eeaa17f0fcc2f350bd82ce0232836c5451015419622f84eea0bb1a4c14f4f239d3e3c8a7ffc34502260d2a7dcc6a31f713c660a480fb030932d6374815106c50b4e1118f18834700b40d141c385a6070a55bc075196924ae3f38ab6875710241d54317862e24aa087c123021d3fd61fc8ff4867f0cfc82e41698a0a05a24d8c3bf1361214e1838ffe8fab086c3ea45838436214a2b6c56d0b0524de1118936884f193c76b43918722109a813c031204d0d4e1a9906c9fa30d548324f8d8a163e3274bc3551fa1313e1ff8e96866f0cdc62750bb80760e724e6c2e3139916f60718df08a4f16f42934e698d4a39a285cc49907e942de24c813d099907ee0fd806ea16b123427147ef806204043f750b38a1e165c71050b18a02132a03fc03b00fd42be1ea8e9ca15b0f7474e50ab892e3e1a80fc4030782407a0afc13b05f6057c08b50a982c2127c09d8118a14f13f421050a589e21072775c0311dd520160808804a1473b3c77a90a186ce0942717c0331c5d427e0b28202840300d41ef8200a13b10fc259509b8272394205ec0bd004142660d6827aa12f1cc440386cea12b0ff43e082f909660fbc2e844bd888612f473e509387b6424629b8e4ca11f0e3c24684090e5542361e38fa0a11700fc7735089806a0f541ce50878852116a842c0471d9e00d41ee841d02f201a2841c50909993dce2468f72a1030efc42b507f878e215a83ec5ad0c2e174283dc06b0b3e408283cc0a5022d3b0602b8ec09e8710247a15077826204bc5b6467f8d6e1b3a148c67f052124a616e8928a0c30d5483050758d0e2172839c67d052141c61108d02a0df188c602506d8d661bca835c34720d30d8418247d78c961f5a3b7c6cf0f7a1fe20d0c76f0341419e37184cca0cb1ae4379506385c21a4c0d882a2a0c31ae426d86f2a0b71a2482d505f814202e282ec0cb098e396c719505b85ca1ac282cc2e50d120a7a627c6950196313a82bc6e90bc94156200807aa0a71a1c47c41698dfe05a42755051858a0942827c0690b46019a373c6e70ce5411e2499046a09b045c04682fb04a1412e0298020a09323e40c7504789fa13aa118c0390462020a822c0530fce0ecc0ab845309c5410e389818ea0830b8c14e503f832a00827f9c3f71fe540f621f8486a0772ae425b503984963f3a81bc21d00f53e8e7d1841a8fc700543f15035803a39741da50338816407a405c40b1016407a818c50f0ab140be02e874f01651cce399805ca05b0054041415b829a08ac03f40a98152056c08c502b85c20a72814c149070a0d2a813c0a301fa034a812c1750fcd408e01a83a09e331b342d68eae81930b8c06481069d7f092c75f463f8c7e107a11bc6e90a1205442f384cd0a7614ac7634085846e02121d5c3c5008a115478c83aaa0430f7c74e501f808a) (q (ReplayFast.packedGroup 6 0x4522686c21b1a19474e14182e11d3d474608081490309473e4048f558c2e15142d6840b0bf11f561e18f54869f1f541a751cda37e09428e5c2bd0ce2117288ec26b22393cf68028053076a107c3f3808b01d23cf47eb51c986fa063a302c60503a6144a21acec708693d4636f8f50a38f146c00f4e9b84963a6a8e2cfad07e942ce02683b5216601aa858c44b2161054e00a80571e4e0e7a01bc153006d470e02890f7011947062d683fd0c36338a872c6870d6105ae0b584ea9fbf42bc78490889d031f9c20e84e5200924961ff90e4811f011c0474515839e14542ae45d59d021752051c0a308c1223e343887d88521142149c2cf01620a4a18bc87d062e223c444830b1115223e18e8311111d23266078baf024e2f1212ac925117a0954464492584b2097449241118b721462072c2c51fbd030e072811101863c4a8dfc08b06ce02228dec6b905ed46ee0a38ed8886310c407380aca37301040fa8770a36f014c1da51b3850a0a240ae8137022d14ce141853323552a0681f8a81012627da540d03f150246cc2079000a36b28a404b89eaa3673cb48d8c2b9055e0af415d91829c8300c47204533845207d429981b8957f101c55f4085829a0212825c2870512412a7cdc5b71f3546be1028066a34b0a14141822b234946b609c8ed8a3570aec15781bf235608a410551ab850e0a0c29e81bca3531974338853708a2007a8d3c53107a60e7a8d2c3810685468e533821314bd018e380871c80bf018c02f8020a34314c42f051938dc2178218fc31f11953e0601d8eb081a700fc22580d2837f0a1c141853d037d1dc614382831f0107ce0f9877094df0f4c537460d849616dc30647dd893e1f72879c895062a223a33fc67d0cfd40fe0239192823b126408e503580a640141da8e690aa640fa7fac3cd079630ca006c05300192dbe5b78b6c801b401481a90f2801300240068ff4a33f0ff43ed87bf0ba212cc28d84370741467629685c0a3371b8c6a1519987a642428cbc45d0cd23eca289c5130ab5449622e90ab8cd21702009c51b0026240a846c4f908353dae7b5872a8a5f000403d45238a5e148a83fcfb91e9923ce47987a09fb33a843fe853707c13f161f089029f170fdc7f987b11f913dde0a18b329e8f1e643a64f3b87c20e72741c3a50c6139561f08e4c8faf08943eb4e318dbe43322e6c51b0b992b7624a90aa95b70f04892911a950b011483f44ff9d8e13fc264872308861bdc3394a7d85de082253ac2f5023d29be298839a90af0114205908c900b3ddc3f24733871e12343d4911a8de3151430b83c703c214847e290328d4f0f1c02281e10e66215a347c8571d0617421b9c13305871b3425d4201891a0eaa0f5c68f0549050e7ec8143150a07aa0a1c1eb21be29bc0a18f5703d6011c353837304023df41618ae115b62b748c583fb14890b0e0a181f3008e20140f586630cbe19541618f2b045214f47a384511e760e043748e6b060a33fa353c37307f23d5c0f586a70de229f21b9c1431eae07ac86f8e31008e016410083dd06e527667a68e5482873f640f58a8503d6437c35186a5008e0164100919702863d5c1b989d9146e28bc5208a3d08aa151430e918b13a60fe43228a4493b307ac86f8a6f03d6276453a4a7f8e5a163a53acf5714f927660f5805921be011c10091971eae0dcc1fd86a70de3462c53a46a783d6011c1008a7e86e71a8434f86a30d4a094c5598acf15921514561845513aa276404e86a70de21d2c3ca838d06e6266a0a1c035008e08040f586630cc2195416382c91f1639442a08195003e00840618451028602b28cbc047040207ac330865507ba42b47168540a32b04c46278e491fd507ae02381eb232700d47585191825240da8c7c4671e9d40de0159036a30f19148c3518d87f6462a0f5c047006a07ac0444fed875217b42bd41eb808e436c0b18fed03d51f4e72e81951e7a0ee23b4c7690fa5462e1df861d224a3d7e1e18f5e89bb13742fb51258f3a4492895c3bf2255462629088be81c7038c23041a1825e0a340d0807aa307289c51282caa2f723fc4e9858513a91dc601991828ea71d4c3b8495d880e10146224959a08201ba45fc959117e15cc4ae4cd78246335a62ac15d22f524ce3388665126524de1c6850b031d1fc63f88129026a31521c1c22d070523ce3f685f68dcf047c08c813b06010e0e3228382828b1ba40a246d98dc60512222c6d90dcd033e49b88f2814f111405380ce937315b44dc89b50ae623c286ed0dd1642048c58448f391e6352a0f2c1f103ca0b2a75dc4b3021a10dc75d4f1f891e12e219cc2290671074635e81d10595255636f850b21991c3e5a3821d1665178e23d847912a9113632085e90bc63c7c13d82750b721c3c71185a6886b113426786d5086942c6249814b2161461e36f850b0e4540261169008a30b0fcc2674e558dd2179a069c28901a505060a08e5487070e0c13d518385060a1c0db47d787061f5a8c0c223168d350601e90ff003a013c6a0517f87ae107a211c4f10845441632a865f0d4244128bec15d023d45ee09d8184a2f3024c50d5177826a04a46745175894a0fd2687c2211a1d45ce0a88346a20344043a151719c8e12e28b7d0510fb5285650b8a150595327e0978dcc979b2f3464f46118d4218428b6c48d096145ae1f784b096df12345b75169825e) (ReplayFast.packedGroup 6 0x1acc33d8199095a1dba08ec10b0ac62a0408e82d704fe0fe430a86cb0e261c0c38585d31046208447588e70fb63a5c0cc90c9101d09fe085811d05ae158c54085c3050a0a0c166828105a206643fc877905b622e4474834704fd0b6e1c287092012248c13f88c68503239c1408709100e45d449042cd850a0a0c38b87070e2a0d1c47588e5059a2a9440384f716d90b5e2b1828505061e143c387fb101a066414087170e160d1c166428191ce1c4c14042cd8e2e1c544548aa511ca13e433f428191ce21e448f871b0cfe12b4485411d8506233443887090e2e1c4c38d88d511a2234c46786b906aa19d425682f70b0e1b3a085c563050a0a0c1b6810b11960d3408e88d3068e1adc17b878310261e441b782db11a21c1c38a8aa511aa233c27b8352823b0d3438887030e16233c46a88d105ae0dbc3c9878f0ff63a1c35684f71fa1042e1b6856315020fe430a82cd063e0d341b787930f1e1e443bd87fb0f023a1c3de819902161b2c381870b0ba6209441389210fb63a5c8648fd082172a041fc8a8f05760ae415782bd050a0a0c1a38aab080e0a04553867f023a20a4415887b14b2042c7b842818b8612a435b907304fe0a04093886e895320a4415887b123e3dc438a84a9121909fe33e827f032e08ea18fc36d0ac62a3c15d82b9055e0af4142828310e60c7c4708347095e2aac5538407095512be1b682850506158c18f834711c20b3428588dd095e1c1c55288e309ee0d4c7448fcc895f142c33582b90e420d8c38044ab850a207440f8a8107f2185415e84ad095612bc7d188dd11b21c542828f2111be2a9423888da863f0b34381870b11c6237c4568fcc861b0a141419061061a0c7a830c285050621c4184887291531c5c38588e886270a1414187090e261c6c49188e111a6247c4868313033221ec3fb81731d0e41844545207850a0a0c466831511ad3396142828319ca0a14141830f0642232a902c5c3150229c2901c3d1120546d62908a20a353146c15d82b9055e0af450a852113e6401e02090fe951f40fc31c8637200125363ec8e531ca221a48d4894c94530a14144848b091e401c52d49fda36a28a4547809313f946d690180952369480e5188091141148060a68e50a3ff0ef420d51fd96be2bb40988b06a3f7012c03551f9999a048c63c51f782ae023a8fac21b1a6d47ce331845099af00cc66b48ab915608545eb4ef3893212540564d0d9a1a22aa66bc1e70fe132161638ef2976f2bb460281e117b10d6635e808a8393071c0e4808a84af1acc26d835904ad2db67438fd0901f203c7e849e59a8604cc0968c5293c72ca457b812916d924766978135025a2f0a464cdeb1a911ffe5e88c11025a30ea3f8c191037515be2b787ff0fe204c466b47ff8ade23222c4c129026a33da2bacc85182204c46e645738d3e1a8438e456d8ae626e42b685710b12245a2b9c9b90ada279c2ba891c8adf15bc2b98ba9025a2eda2b9c1250ffd15be09787f08acb15cc2b289e50ade278a8f8c051011147be0288247010d47ae01482d2818f014404340bd818e02f20e2c1c9038945d63c0900883d30fe40f4513d804a10fc89e51719faa0ee2853c0390101411e02380669ed3114c73648ed8c0609422dfc5bf07e91c167ba89e089fb13f42498167214e411c49587031ed1183e2db8ecb04961834476860f0e0a1782730c46d181907160e28020817f02fc06f4b7787a22dda1b3c6ff06ce13aa4f0c7e723d602224d0c44f003d261632b8e608a2314440ca4913930a0c244d049118cda199c252490f85d61ac22eac7c105f21752399d1710fc1161620487328a2f065433686670a2e45d22bbc1d5011515be2b789128ae715dc2b989110ace245a2b9c57f0ae627822bbc5850ad615dc48751ed8c9e10828f5c0eb08c117667b085d907e918261e8803f073a10743049004a3cf00fc8d34f27a2363d147f54e6d9e221da485a4c838142123c01291e692d710ac73f49579ca221a44a6c14d047522be3ed915e8c1313943f3459b8b3608321bac6091c950dc614182e105950cae2ca8f26854f0dd4153837086330cac18c896a915b320c0cc48ab9cda33f226fc8ab129222b426f89569157253445584d7115d253626c84db12990c761858325063a25ba8f1ca7f0f4101b601a83d5009a01b259bcb37237b076c0f18d0a966f2dc40ee8b3690a7214c8f14533808214ca8d5c041235519fe18a867ea32b0ffc8ca5151871e45428aec3f922b9453e313914ea2bf0fe48af51478436451a70fc6271c3d43e631390f89f930fdc7e450e1a1be4382088c52b022146960a691a48ee301043b841bf808206fa149c681052540261aa91bc836740fc0d94f6d8c8a4022076c04901d9139607484e481cf039c7b64ad195022b42817c025205d08de11982369f43102c7d051e98d820fd288dc3c522351a9e01386a69eb711541e18f5aa3cf10fc84e8757227942761fb84f9213940f6279903ca3cb3b2c1278f22a273186489c4733878a1cca88bc38f222d478e2c18d4a9d5b011c7568f52a3c30f7c76951df847621a2088c1930aaa0442640cebd1d963202753cea7002a469a3d2c3fd0b5a1e9471a51dd8cda1502326c64d07b6107a32cc66d0cb211428edc3d10f89476601f900ea3af0f6c75051d58762015479042e9830e062c174810689cb139479051498436)))) (q (q (ReplayFast.packedGroup 6 0x471a0dfc45507de0f9c1f583bd09ee06fc3e784e10bde17cc2bd8f99075106fe1de845507ce0fac3cf87b51fd906660cc804b0092080a0ccc06900d607bc714414f94ce050c0e1814f14ce06fc15d82b9055e0af45388199012628520ccca6714e22a040df91b90332088452f41f38a8644e20ccca67037e29c48dc81f315020fe412b826d04121d0c3f6826b05ee014c7e783d31d7a0ed41228a830332150c20386190bf1082654083f905060a2403d8093025608247fc8a0e84d7100c1c78a810b860fe40df80730cde19ac39d826b1f2617040cc8f6a84d71cec3cc8a8107f227dc53d901f22a2150c2d58ebf0331095e0398285051240443ee826b02ba122c3f981170f1a048403d81990e761cac1c78a6c841327c409189ee83e7008c01589f2829f158c533810b05760abc0a7824b1d7a3f3c00a8eef071a3a6c13b8209035e3b9a0a7c14f0b862a0453881c382163bb20a7ca67029e158c12b81c3037e042c77683bb00e62b4420081f304de09c413e917905ee16b4311840100e60e3c0498fa11f46010c27a8fb7142109f62018abe84e3122c247826b04d909be0498a0e84db024c4f8426b850a0a248be41f3958a07cc514848d158d053e2b182570cca06fc085841f029e14cc568826b14122abc56a83c70a8a185c4da426b8ac619940858623061a26d40498a050a8a286a0f9ca09155e215c56a414f8ac61994085865d05760abc104814e8387299c0e181bf02163b5c50680931581070e0e1900b0ce20af422f8ea28387158c13581f3140a28441e181c31d62010c7a1879d0f66109c5048a8107f2188c2bd41f38ac609ac0df81f3084e024c55741c38cde158c15d855d0cba0abc358810b008208244dc81c307c109ae15e80531d7a24ca0f9d1cb037e07cc1358093158d09ae0858ed683e719bc2b182bb074a15741e7865d055e1ac40858455084e0f844d389a90ad626aa0dfc1f304d628c421381f304d628c4085842109e209b41e88a2d07ba27ac02282bd0ce2117c51a865d055e0f6c3588a3f0cde0aec2ae83bb147209bc51d848d1e8611541d587a102ae1fb40468245049629242a28f5522f6290c1048267037d09be0f9826b1462042c77041c387ba0f6c15d82af00820e5c10481c284db07cc135810b083e28c2135c65d0ce200ec5388f2d0fb23df4040826b04da1314228426d82161082135c66f0cba0e8c1ce83db0a8107ce0f9826b144907ce0f98035007627ac00a8a8107f23af47db826f149107ce0f9826d236109be30c8a3b15b628d2136ca810b8619ac32e88691d8a1f648d280810dd609c430c826f04da099c85e8a77234a2a04142828314be29ac5278a8314f60a3436687f309ea25bc0ba891284e319ac32e8a810b861bac53b8a5f02160a0c5358a4f051a1b344c4426f9502186474d8a8283e73df451241c38ac6042c337865d05760abc1e886b10aba15920a7c6b10ad9042e0a781c303e6042c10781bf2345053e0e1814e83e70aec15c82af057a07cc8c141c38c9e070a0dbc287050601040db41c3a40a042c78281c314be042c5688221144907ce782810a8387070c085820f03e627da0e1ca7105760ae415782bd1efa024c8c1410b859a070c085864515a1070e085864b038509ae01d904b14d9089e28081671da9070e085864f021609ac1348fcf028609fc0e18a09159a2abc37882d114c610047be8a308387170c547810b04d609a47e7826f04e219940a1827f217a089c73a82db061a0b5c2a28671057a118c13e828505060a044ca88ef134e258c4ba898f044a1a740e1830908ae3522186c3cd077e2812140c5c30cba19bc2a0828105ae15144d742db8216050c13582691f9e0f8216bc2f714590a068d48093236a28fa113c66f0cba089c01d85411dcd09ae085886902860aec15c82af057a09ac1408a15012628fa140ca8f04d6095c0858869028609fc16b89eb145a2a14378879b14420be4140851b22b90b5e54786650216050c13f82d705b60bde0498a0485b70efc49e42d7859a042c0a183e084af0af4029825684d7042c43482cd151e199432e82af159a28c420082d1155e412c7e791b7008209ac1cb8a630d624622168c10b0286282413f85ad0c2a2a14378879b14c60be41998280859b193c08542818082401c13790e884ff2a3c541410b8216190c0a74257a01624ca0a7c14f23620ae454782bb04a23bd4533809113ed053e547866f0cd60aec15c82510b82022c1fa80151d8a0ae454782bb04a20234045801501020454335867102ce1292085c10b05760abc0a7810b04ae167c81f890313f9095e15d82af0b46053e10290ed0415042e81f8a8f02162a042e1865113fa2a042e1894c8217299c085814f207e28220a7c1e303b62b343b88a62823b0a0c1448e408217299c547866b0cba0a0c5388a810b8619442b1810b023a0c1c13f81970502090c0a781470dd6339416692070d9a1c2438b871b02fa05cc52a828d11aa23444678841114e120412b42cd99ca22a418988e885030a1414188b7116a0c2418a88b911520c4a13fc77114bd047608e903f012e280a08ec14d207e27f2085c56315022a3c08e810b033316b4541411d850a0a0c18688750e2e0c4c08e8315063621c208ec2850506232c19688728217158c14282830216047446b88cb10e61c2438b87130e36238c46f88e111ba) (q (ReplayFast.packedGroup 6 0xd861b08198897b1b7c2b984bc90eb2a147e187708b0344cc2c0482b8d9a45ac3ad46d59882310c3548af88a4747c487b44198b6e18ac20c8e43137a20ac29186d490e7050c59e48718b6e3cc22cbc5b70c5626f42cb47eb8c4e1faa10fc1431a75080e10f82028a07007c4d08e90845f08bc281486f8d5230ca002c28d0009212e03a8f948dab1ba42f042ab84420aaa189c393062506ee1148f2b0a7a110c7d685e70daa06ea420c99b0fda096c2fc483ba0562562415c62b1c86148c11c8dbe85570fe431182aa9053123416848278c4e086436686ac904b0ef436248239c86165c24a84971f0e3f12410c48d09ea12da40fc24523ed1b161fb908c8c2318f47984279990209e22cbc5b71c8618ac2918f308a9b1a8c3084503a05a3af220cc5b70c8218344de854d0a050ce620c83388aef04d476845038b6e15dc79944ff8d9a0fe42e983e30a051066114853d211607d422641bb837606e40c986950ce5105609b907885471a5417082a28397072c2cb877e871313c432286df0ae6170c540853d0a5214e42988ec70992112c22183931f5a3e1c82b82a509fe106420a89770712352427b8d44871326ec1908315132e26441c486c5103d13fe2b984ff07121bdc40fc6b10e391a463a890f08bab1a446e145a387fa175205dc6cd0b4502de6ea84f31bad001605d8005016d207604a80931eee33f20eac2e1036241720e7c1cf03aa0082409ca671e4515e62bc877f0ad92046014807900f5203e200907c83e7014c7e7824503e60ee20a9c3d10766054c1d8480da37a36c40f181e11a35201e4a8894f0ad222f23fdc3850e4d0fc624684f307e119de33b80f6866f0cdc39047f99b3236142a28d9c8fd7186460447bd8d3e1a8438f479d856a0b141054793874e37623c8d1cd0115068601681a08f0f0da447644ad82a212b21a9c3f706a51e161678e788f0701341d943dd82862d1a192c3dd16ed0c661928318885f049c641432d885e0cb23c0c10322691df60148fe4834308740d0477b80a235023b8c61d22551dbe34f91048eb70ff4671472f871e44520d1c21103450d961b28e708b7f1d8c554419d8d2a0a92007c00f03390b7624e85be81e7086469940d981b203ca07bc0db05ba11cc07b86968e2b2f245d9812718490c26879830906422242389c42d08a11c0e09790368933126472146cf891e049c84e4487887e03c41e584f9090d1ade3218eec8d673f9c78746ad87fa42ec48184370a3644dc25c468f88162042345c84b08f212044a3416b893e05aa344cda302862e42343c59520610d761ae835b01190ab606c8351055919fe85d86591e1119d62ef868a898f131c71941e9880e07a20d5c1ab205519be2668e5a83a71a8c0e982ca8a2b1454010405d808a03c402e46658cca34345fb46659a1a22aa32ec0350739191e493825b1271183e16282048b47123c096821f226e12da2c3c5b7137a3b1c72145778a46390a231c4cf230a118a2abc16712551506370829b046640a2268c7fd1cae3bfc3f544ab8896454a091c23313b101e603c812309562c72262c7211f82062a256c50b20cd12ae25584c50246050c0978d4314ba296c25681210a16111426844bd9ea218f425e44d19f1a0e14371850b09a23d4424b85410aae1c84343905b0d620d1c15883048aaf3d4424b8cb51f1a0e14371850b1f823ca40c4834719fe08cc4e645418c5a458a268c3850a16297452d84d1031e04147a945338d0e4122268c3850dc6142c32884d0898b050c262450191f21c8227ec7010e41111601a83df20420e74292853508863b1c22284cc898b048c04a8cb0897b148c7da44af82c6427a256c1310956048c6748079165202540a18cca895704c4255812300f2421459444ab80f202bc090908521ba142427e80af1dee1b8c1c290830316063c07084971f82041c17887208953473c7af44638a46178220fc55f0eba15da1f5c643084101e609183eb00f2107c04884271991115e2a288f31509107e03c80930246339a11bcadd217d01e60918093196e02440a780f107d6048c014812f015e01cc090841f079e115c02284fd084e330c8fc911b00f21e8c39c805d03c232ac11b8eef19a508de52b86e321060fcc245823710ae334222bc42723b6331220fc09107d6048c89f8427199d0fae091813107d6024466543eb8262024c0918ce90c9e048c098809319d201dc057856f005240747708cf319be33d407883c5008a3d0c3d1873900ba19340ec8cf722b60784657439b892a125c778839b08920fcc763854f0a3200741da436f868a24c46974353879213e4865434d9ec2390a199c2df05ce06f215fc2bf0562082a196c4e720250c9e3e087a71f7a12da18fc0a1227909be1e8826e863700d485943139f5a3cc2186ce5b003d0bde34a8f1685b7446c7a28f0a85af24fc74988f080af015c2ab83b485a30fdc644841a859b1234785832709610aa6346842b08a10a4e201845509ee138a144cfbb0fc10a1e1ef9090850b13142618aba850716b430b83c30d1d0a0622484bc84ff191c71683d10c1e38fa13ec3db073d09d68a6867284e3022c027827521d60792137ce811e7909b6437805b107503d61498e6f01e9095e16a875b04ad09ae16a877d0ef21cbc12bc791055203ca089c11305fd082634482e5054503ae0758d1c84071b348af41c3886e) (ReplayFast.packedGroup 6 0x1c0e04b8bfa8daf09e45f54115836604542c3c2791a9904562c38edb0fb204521bece43092e0cb4182837c8b0f06cc2c3469d89ea39b2349c30508ba0df672184950b6e2f6c1dc8f411e4a3f5c2f08fcb0d2608e41be91728b0f09e45f58095028634c21ecc3d90b0d0e0e1c18e650e3d1a460ee800f0f61198e733833b88ba0cec036458787aa3bec66e80571c6d10f62db89bd07ea0d3421e4435980a025c57d427984f210d408b8e82886b09e487684350cc514ee246813305a1149e2f086cb11cd09e62938ecb049e045c1d285b707ea09e4042853b0292161c84589fd0a521dfc3298f2301f60a5c06888650d861a72329c60d0d21161e13c853b029200fc2db83f50a4e3b2c08b83a51df23d5c02390d11dd604042c38433040a0b8406886d7072626da29dc279010a194c5f686530b6e0fd413c853b0a4e26cc699469194662a4c0488a0a8ca7149c13c80850b6e0fd429d89e3010a18ae2cb8b448c1b183404b809513d918365a28093145514ee765824f1df23d5c0238ecf207e00d40b1895502a23bcc01081950a22198449a8f231c520a048e442798a4e09e43ec853b0c1a18aa29dc2790a4e1f6429d860d8a4e09e43ec8239007e16dc1fa8ecb022e0e9477c8f57008e161c21986bb1a3d09e63298d030a4e045c76582790c1a194c6a18b4b004e34cc6b083c71ca6357405e803b18c6003c39a805d1ab5194e3298527012e183484d8e530d2232c469b86bf885e34d2348c52718b9194e3068527022e3b2c13c82070ca634bc0608b71077e18a408b83a50c5a0f8447846539ca600ec5a28b3308062c145a98b4f077e0774314800f0f621b145a6460d8a4e3b2c13c860d0c572d2c6e28d328c1b3b2c13c853b8c1a276429d460d812e165e0498be68abb025459a454d929e2bea29dc9ef15d909e62db83f51df23d5c0238ecf006a058c4aa8ef30042144449a84c11db609e2293cecb022e0e942db860d1f261fcc4d5855d02ba160221ec49b074640342f04439887a10e432944a59aba46546af42fd854a1a5429c893483430a3438181a10d221cfa154c02d051a068c3a980b884f308e42f341ada162029a08bc1170a4e08d4354862b0b6e434c4de89fd0a7626241544117822e092c046862b1f220dac129814f0a9a3af402781ad04f1045e08b87d9022e1aa431585b713fa093c7658419137a03ec79186bf052e0df40a480d118aa06140b391a107ea111c36b84a4822f165c84d85970d5218ac2db89fd049e05744de80890036045c35f813b05fa04642508e7723251afe11c8f1a894727ac04b809515c9045e08b811f0276128c25082391cee17a46df86be8b2f18ac4e68e430b6e25bc35490010b2d273631586a90b6e26f44fe853b139a278c4f589ef15da2f0c600842f17fd27be0498b4493d72c1c0498bac93c7025c4ecc09515d5273669986a913732fb44d9c091169526be015802918ad258e4b1887093571834765877f10e1269e0968bc89343356c88d8b4a932f01e40948c528b0f40fc7ab80a721a20adc102453b9e72106221ac8710c5a14ac29d8586814f00d4080814b014e112c3fe845b08692656075846093232b0c560867292ef25dc761498f82ba10524c4d1a11e5625de35d886492eb05346a1496f8a62007c215896e822b0454721496f8a624684806801e85530fd48d082a91e55258e30681cb1d350b3627982cc92b3084c68146fd8b6e26f472180d70a7a3cac1f085e1085640fc34686fd08a1254616282b3009602b435e4433894a145c2198020929f253c0ee8ae88b0324441fa400f8e6e1db4007424d9f120fd2060cb371a5d02f64a8824d170d00f60c9803d0ef645340de80bd018203142c0424d92a22d6c0ee8b3a822b011c77a8ecf005e3b6412681151eae058c4aac517004210cc0564951a37a36640f08d14929f46f45db4947877642444d8493d961204d458841f59dfe094c0a7853d0c62237c11481f50c8241fc78a4939963a04ac4f1493382562c72495cb45042e2d1a493c29b029226ca491ce9f23a106260a883770311248609a8d2e923f2f340988c9e8cc7455432f86628dfb3cac02385b70a7a00cc35d88650c5a1bf40c9914d1c563e3c06281bc8cc745547218f570cc63be4252490d820243ba485d0871e551a762db862d0c151a6634c869d1cf521c6316887091e728dc51a915515e923be51e915491db28ac8aa8aec91d70efc1de8c3291d32bf4522915491cf0fdc27a916c91cb289c8aa48e382920342470c48f224d046e09d82fd0235237e2218f2a802f005c80148dd8b763a3246dc5b9221d236684389ca91af18743148c0891ab1b7c28590e30ae63ebc2f248d39d4637c47ce41458a16051221ac5390a5210d211bc237099d234605081250171089e2498f9302da3a8c11383f508be1b047d948cb87f20fdc61e46118a161842226c1ad089919f618a867d212d18d631a88ca919b112c7c646118a621904129814f071a255430891671f59232e125854d1b9d22f636587c1096122e61e083bd16b922de02391bf033122d634a845080bf00d41ef80471df23b3c81f8ead1dd6058c765806900d6198433180ad032a017a456c4f909fd22ae122808e915329e46b98d6714ee3d5c8aa8d71231635da453cdad046a3462007c02d02660844146800f04220a34783487b85620a7243cc1431605))) (q (ReplayFast.packedGroup 6 0x1c92456d117233d1bf610a821b17bd161e60a914908ff161c6e9417b9a72357c04b809508fe05ec70e8b9f188618a476d8e510fb246b490081b31c3204846518cfb04ca3854489848f11e105ee6af809716a2357c23f86270dfa3b6c3ec91ad2402394409088e110d2083c6a481b31226477c0bd8d7d0b5a35c44568d6882f73b6c33d86751d9e15cc0bd87bc92270f241df8de091c3385c6508cf90366123c6f682651226384a37ec09517e5143e032886b08d211cc4e38e5913cd0b5e16b8902892b143c784447f9abe11fc24a909b199a1f647298c791b52236c5b0842f1b4112566d98c0301262d841ef805f050e06cc6da8d1b1b42362c30c8221077a08f449f447f8dfa357c04a80971ca628ec51e849515f111d66c184ad070a459c1cd446b8a1612b44e1824312a624fc2358475128911ae28584ad0486270c49f895308fe11ac4288e6712951bf66af86fd11c2236c04b8b9e91c31bf46af862724021f6484d8e510242236c16a826511c2025c5cb8b8f16264364489c3bd11e313e4473c43f05a10b5601d83d32096240c85d90050a4a396c16a48e19bca2dec6458ce1085e378246dc8692402478411d46fd9abe236c04a86fc91b7357c01a83df012a40fc51e88b6876b0f4c02983b50a9e466401d9034919716dc7c184b8916b02e4446c7570971125601a83df116d064e3718eff00820e142568f8d0a16125c24a8ec70e4e378c0c9888ba0b639640de488980821aec438c6eb1c663bf233acf1d0d7619d4719801e90930404493482184a6053c1148eff1041208e0888d64904314f446f8f4a9027406c86647ff8736471453745e3a15e0c6c84444e78bc6139a2f4c2390bd11a2e3ff80950d151ffe8138c088f0b47c47914753802a1cd60ba80888e0701e461f812717a91bf604b8af88df7430c2488ce88db7438411690d48daf06fc5f7468b812e2bfa24cc68b09311a4e6a4910b19b10d364b482591211045e1a683f48223045c088468180ee24e22ead077127915e60a190a28ac7158c2bc457787fa15da22bc40b08ad16de1fe88e080bf0a1c02f42d58d4a175206cc2d501b101761e2805c85770aec2db467ba1da4552316c3fb1195182e34087848a5714ac46d45e58ae639ca05dc3fd017507a630c81e887370f4c1cd405d804a0172156c2d505590c6e1c9831a8b6f0b146424587a32a321a281c17f00dd10d6281812b00f2314208ac587026a16da088c111022a10d431686df0df9178e04988e68b6f04b45e34589856e0b1c1054587981633540958dc0818b07dc7718f8e802f005c06288b48aeb059c83244358c5a10d479a455d97f624846c4450398322ec40938bc689cf1cd460a44a183c62fea088cea70221126642785e3128504660ae8118887b350c27b8d48886b14f408a4111822a14f4088427984f2350a088c1151e5e10d43168110886b16dc48c430f8aea247c5dd81331875044635d85b707ea045408889bd0db646ac7228f2a86130c24444888d061e222a219c6a5219d0df6428892f12c2252c33d80f686db350c697809518210c7618e891313250c7618e8321062a262a18ec96d061e25c218cc43501261d4a188c1ed07650b763ff858919b204ac6e6424d849a350a13cc279184a04cc5d94279826a04bc649424da2ee269c612413f827e24c418c89730622263209fc36d063a24c208ac11504f235341be803b027e390c24a849721be412c7c38870845f0c34764801e827f014c1be8f8105ba014c1be8f810076093208ac22f022a10cc13c8a07027e170c540882306f908be1be822f012e0df409f81150866170c54082791516208a219c37d027e170c5408e43092a125c86f803b1f0e394414283a2869b1b2418042dda1be0df4721849b05ba16dc31686fb0c1600ec7c385550a0610f2126d09b093104fe13c813f06fa08bc08a8b49012e34c209fc37d1c8604fc2e18a810b6e014c86f87e7049a139c5ed803b069a10cc21e413f86fa390c2e18a8100a63f3c3f3832d0772180401d813f0933437c0298e430fb2479476582b512a909360298fcf0fce1804873413f8b6e26f472184a1007609341d185e10d1a114409f89bd1e6e15547fd851888330fdc410437d86fa161c20c837d17d910ce4bb85e0883310641be81151695106681c837d012234ca1bec11504f210641be8af111ce0df44b1843286fb3a9c21985c3150240e486f805309323f3c76587e7237e0df47914419883209e4049843312c61c0a20cc4330b862a0420c855d09a610cc24c85c31502014c86f8e432072125c24a8fcf1d961f9c8df81630d263a7a2aec093086640e47cd8097180510ce08a82790866179459c8ae9207215722f2c43304f2024c5ee9039012e2f62219c4330dae04542f29039012a2d123a9c09516c517960498433822a10cc57b86d72072025c60044338ea61b5c02981150b6e3b2c75e843303fa10d2219c09721be014c8df88130ac6402c3f3815d07ea244404b8bc300a646fc7e790df0b862a045ff832d085e40141dc84a31fae00fc07d84330d7617942f08239072605248a047538dae04543a981fd15f51d4e08a86d700a63af48058af909ea10143f38aed0b6e158c0ee8629040e0fd4316890915ea0cb40bc83c90d8a0ee448088490f6e150c2398a7e8daf1b5c08a875291cf02545ac4753812609e45a4473595e2) (q (ReplayFast.packedGroup 6 0x36c03083bb01620192062c193047d02c622a89d1018a08fc81f819280cb24d43fe8dfb15862b046118c91032600a46a1812f20aa1d0c39d87ed0f3223c426e82ea80c305ec034806f03de0a8c06d805900c201940588dd9182a37546e9821b232a252c4ad83030a3e040442880f712c2416c72c81b8816310dc1ec838f0812356c22a883313a2252c2e485cb04360fc4612406580ca30546e9821b12962514181846902022142032cd5b08aa1c944a5406182f601a403781ef0546036c107806100ca37546e980b70606123422380b101ea350a058c10115662abc1c28927002e079c0fb892280cb05ec034806f03de0a8c06d8061041e356c22a89d10162040403290531202276c235857f185102c6034817b00de07bc15180db00c208fc6ad845513a203140588bec818b1a8c34f865d159d02c6183845510c62744107805908d602bc2238149124e0a6c08e801712fa0314167829106ee1de412b899c80c3083c01a80b1020a03fc030810100ca3ac418187931ab624f422a89d11202022c8df856903a6274a058c20f016237546e980b70606123407a91291a8503d65598c150aee1f1c74c91c10cf63772058c0591ab6115423d88631382416c23c897d13961c6438680b1133a0c844ee40db872614fc0d880db01ea083c10d8219036e28cc0c98d4281eb0e4c0d8853f0a5a146c07c80f508aa065c4e0890111f2276c131847722b103d65578c151566142c763840109a2360426480f5190d065e22a8863138211e40cc40f995862b04611850b1d8e10042688d810992324407ac6cb2202204206dc1b1036a1c940cb80591296251446180db10a20404135830281b70b6423480db01f203d43af892f1002416c4948960836b083c0da8101060611ac3c94303982a11fc6ea41b5836a083c28d805906fa1ac41c58303060e02c433c826b88aa356a058c863138225f44ce860b016209aa181cd4304ca15b434f838f0606115443189c112fa267423c832113961c344ee430387b20c0a1bec20f06fa161c33ccc151baa374c8ca88e3190d161e23d8d5a86fb350c132837d0adb30546ea8dd3016e12348968eb50aed0df61ec838f08f62b0c181cc231bee01cc246911305d719ec6fe41b180b2019473281af036224c410d8c1508f6308a151cf751d9d07be037806902f61bf4175830303de08f44a585871bb211546fd41ef8dfa016403281ef126a1ff483a82a30ac6350c121894b06fa24bc14684a48ac7142c37187fa83df019437e80590ada41d40f780af047a256c428894b0cee25820f7c6fd03de158c6148bdf1846148422a89d08cbb276c2b389d28adb1bf411e895b128a21444a584a508d214846fd4563927a08f44ad894b0a421292181c03508c2038c15a82c5009246ba175c6fd00de01a40bd839308fa116c175810100ca0c0c32e42eb88fa116c37e817b0ac60bac181c3031bb237ec7c684550486252a181c5871f1a090a175c17b08fa116c2b189850ada416c34286b105d60ac432e87ef01a205246a182431cc60c0a32ec1ef0f261bf432e893c8adb11f422d86fd02f615b432ec23d0b0f230c4a581dd0949158e37e80591cca158c057823d128a21444b0894b0ae319e407b456d9bb237ec23dc45510c6276c23d89c08ac7399437e805920c624e223ec65b23b901be74e817b00d2250c2b880350a7e01bc071810111f2197423e8451085a15b42b18c288adb086c490447d8a7e23e401a85870ada37646fd850b08aa26a44ed847d13952486228893d085a158e2b681cf0ac51e4e611892108aa27022b8c035129e038c74e8fd3035e072c392893f12be25844a585710f250c0e181813e818f02b40ae80c6929f00d47f7494380d200d448f493d9bf638048ca8c96927308f4498c94510a224bc058837c924330945d9843f1845247e0238ff101150f6620083fd18490c6e84490af10d2337418d81af07b124661038e9306451376204840100e616b42a284dd222d23c6561889d1e9e0a146fe48e19f8e3d7a2d0c72f0f363d7a235c46b1ab5161e3bf81cb23f501a62d083b500d10b563ec82d480d31684034817b11e2394c29b8323086e161c48c8e510fb2048409c88e0923314dc19184370b0e08c46a18d5b22361e6c3e08d5d0da312341fe84f31231161e1188d4316ea1b445c0848d07fa13cc36685870961246636684b091e3255c2d048e19baa374c6438cdb07fa1be618f87571fd51b467298b828b0f161c3df407f841e08644ba807e8ce7399c06645a180d226e20afc15d02be1e043c245878f322682070c50b02a20e1437180e1031e1c9c178810680d3236c03444a59a421154692406987be38bc03441a1825e0682034c4a500d2186c6168a33146200d41ef8eac894b1bf4034817b00be100430d803507be34b46fe8ad715aa00ac2528101193646547028e9d0a160e7428d85250a6a10dc2218ec70ce612b43688d43216e265c0d044a5806a0f7c7f7406987be38bc034446b894a318a0f7c5871ba9066628589ca80d31bf401a83df02f640fc0d9804700d201ac07f80e303de238474e839d0a4a14d42d08443033223c45598ec708d5066656189910a16066475986f891c30f7c775805f03661bf4470891911e2161a48ccdd511e3115411e894a91c337dc6118dd31bfa324424683fd00e6445c39d8c4e8e4b086c5f646f98df2) (ReplayFast.packedGroup 6 0x60e014916881772f9c05d81b507f234bc2c1818301262d7c24686cd09ea04d42bb87c70f7e1f2474c87990e8a2d748af807b16ce00040fe8b5911723d0a0c1c583017606d4697814f07be00d41438eeb1fde090c41d893b030605fc0bc876f062e0d8404740bb836a02ec5f341ed887e14ea05dc4051a5e024c0e78b5f0632123427a86230aee02ec3df83bb077e1eac82284e6839f06cc10f8623036e02ec69b41b787920efc6c341b59a5e36545fe83d9091a1b3409a8583036e06d409a848d07be364c27991950aee31cc3e481010e8a07ec81b8d14836f2ff42c18d2f1b2a04d4366848d07b236640cf81b596b6008c03d87411c8e12dc2798d92833f04d424681b31b0a364c27983c30aee1efc3e487990e8a14bc7a141978f7e16da05dc6cd026a02ea062c23d06ca0d2205ec4090f52446a02bc3bb1f91012e393835f0e39002e0bd805700162b4405e8197018a394c01a819f036a0f7c2089021073a146c29a8525086e421c0258095186a142c42c404b983e2af46918c8d07f63b1c02541b5816e371c04a8c35188e142c27b84550c52272a0cfc059050e025460f8c35188e23a40da850b09ee115462589cb0a8a116c230845913bd03160bd80570016065c0cf80c512ad06c631488e6818b478406281b5036235d20dac6291c3e2b8433d41b1891a39440908869006a10140d181af0343011c033817d02fe44820cfc00b00ae02545fb41978016015c04b8b5481ef1ec47e440bd817a394c05e83b500e202f2062c4f709ea3842038c0c512ad012e256802b0342352a024c0532142451488f8ec08017002c07b8edb001603dc46d800b036205ec02b80f712ae00ec1fc8627080a39443ec823110d2067c0f6851b0a7e06bc0cb87b108360eec85d807100d6140c72d81c308a21ac40258049069a21c433890f50595065e434820f1ca2048411887d907f2189c3e082f9036e073c0da843f032e317a0f6ce510242067c313840507f2240c1dd841b0f621f0400f843703da3c2c0da41ed84620fe431381cf85f21f046a281971acd070e32a91f2836f0fe43139095036b22a46a841b181ee0c6c00540f78016394c0bd8057001603dc4ab8627080a3b4c29b83bb003e10dc04b8e5101f204844148b4e834b13dc27a8dde81ef03dc005805702f6255c31384050462025c7288121169e13d424683e12176209c21b8b6916d60ef416841a39206007c21b83bb05a1067e27b84f51acd03de00580f712ad065e89681c3105503de029800b2332015c313817b21361f647298e5110d21f9c812817302c6025c07c899f04c624240d28f13123102f60d980f6801703dc02b817b017a02540d9800a81eb142c60c400b8c4e08f43328bef00160f7c49f83bd17d5002e1fc8627033215ec3d887af0eda1e645f58bd717ea3d0c0ee8521001600040cf40bd82f6015c07b81b3012a40fc14381a3012a06cc0cb828717de06641fc8627001212445f581b1017a462c5fa40bd987e142c05e80f4836319ec77c8a1e83570ef47bf41a397de06642468008833323ac1e48c1c80130fe4313857b0f5e1e644728beb1e8600245fc419789ee2fba08ec50b187d03e627b84f5171903de4f1805681eb1bd4075c23f12a5036e8de854c81773f2455c841880ff10a43c140698a1605441c2856300c314cc7c640579ac601a402b86251ac1015e05d8e5300ae2d2c05d806100ae01a403f8d4d1ac2078c1e383e105ad035605681c480c3018405d8069018b08c4020909b0fb2014c72888691f9e1f9c8df902502e6058c06281a9004239a405683b90cd20dd434140c5861a08bc34186070e0102f66c183850a16459c0c940bb80ae26e2032ce690ce60352030c05700d201944ab862500c102c61c285630dc6054482d912280cb015c0348207017a019403f88c3240208ea032c06900ae02f410386fd047a230a030cb87012230a202bc06902f60184312914f159e19ec4ab914f016201341ea805700ca0eca058c6251bf6342c614802b042a2b3c566914f1bb202c4700850b016e02ec7a98285020a450a05dc50b1bf611546858215159e2b347c682431282252423c8f53020a213205bd08708b611f449a40b18c4a13cc0588ef919d902c620080730256415439d8741211e391c2e289248147118415a80a280c301a4030806f06360f5402680350e4a02c481183b31cd2399c0368fd3034a24fc4ad896110a215f42418dfa81630f5402683b3009a39a40d38cdc80df0f54026803507663adc73481cf00cb0194214847d204501960f6833a80c300d4034817b00c239443ec91ad1db605344348d4300ca01bc6a680b1003e396c4388d5b08aa2a844ee40b18a7e06bc6b08d5b078611544d489010726098c4ce818102fa243c355406fa10e118400f81a901d501966a18065018a007c72d8e330162129403784551bb2375405b8cdb0a4202ea037cdfb0a4201ba062cd430a36398c03780b1094a11546ea80b70176336a058cd4313ba1b347008d27192607741468901035625f2037cdfb1bee3494648912d0ee6068a032d08708b611f400f406180d205ec03783bb03de0a8c06d8061126a02c403280c508aa3054285821b12a611b4237896120a62142062c9d11296172c10c919b13b901966118dd304360192058c06903de01840588aaf15660312058c20f02f601a403781ef0546))))) (q (q (q (ReplayFast.packedGroup 6 0x7f412f8e0083fb002c0c082570d52356c03f81111046011c01a81e703fa097e30f821e84af01fc6a6421f88aa15144e9821381c611844858067056a183a0fecdd9127a325c22a821704be10fc1308d43070a0a1a03fc3d5211242bc29c807f08a1079e81885590cb20e8a0bec8a3122e05f413189a28303002c35481110202013405181811c1637e46eb8e070c3e15147758789041a143c4e9418180160444080804d01461aa46ad88230f123be410686fb030238046ea861f0a8a11544e941818d5204043c4820d03b23bac1dd8ef9015e01641ff84f30302376466d8aad1562187c09580d903ce07e40e98d2083cf1d0c3a0872d1c8e3c2c21b84671b7a3b0a06cc9cb10c6274c44e854701b1060627983ff071e11540c0861f19da04ac0f3873b0f7e3c2c21b8f2b1a1607e6015821300f5079e20687ab09f6431a0c0c9cb10c6274c34d854b0a8a2b2c676812b113a03660ba818101b1013635483d5211242bc0368f2f009a111c2948e21076e2204162866283a7079c2bc40a3a10e3cac05141b59396274c431889d02ea06042a480d991622674156875901b106ae22a83bd037e064a0d4c455037e20cc0c9c38f091a3e2c7f9879b0f9a0ea42f884e082f7368c6cf8da709ea432a031c087048a1bcc4ef88b309b613642fe88091e9d012e025806280bf0dec0b98ecd010d002e02f800b1a7905e63ec813918fa33442178da4817736946cd84f5180e0fec0398a9d1b1e0e3c22a914b1df2334409580bb1b7606fc8c58f731b6e1efc1ef86cf1dd631f205dc67b0cca08f47678f75129205d444140b78352007a02fc05f001602dc7298d36816f05ec005805f094e02dc038c2d500e102de69984f5091a129c1fc814f016e480472888691a5e048410786cd016212dc3e387bf1c8e3a643cc87b522be3f2431180bb01c2364488d8da681c31f64728920112ae093c7658537003e070c72d8e3323ca0ad41c586af03f22a8c2f2913b02ea023205dcd8d2236368a05bcb451a6612349008d2f0d9a39440908869041e02c427a83f9096e391c3da8fc911b6087c4ab40b18776105c35640998ea20c7a02fc1b507f205ec20280b70016053c1c2805f013203845158aed17fe13dc1e58053016202ec600841b091a1edc3d787ed0f561f9c7e791bf02ae058c0ae84e31786114c21783b903e6128c0e98c0902920a5c0818bdb01a2111c22788650dba39f4364834681c3026405b800b029e0384058c6e3070a142c3de8475032602c2070c0730132017c0da83f902f6101405b800b029e024c3f38b5f01f22d740ab815d091a2c7c09580e1094604363598fea81c305e43f38149007e038408641798c32188c34581fd063104360a4860d11422064168817903d210dc068868b052e4792070c7e70776105c80288a11cd21394401409980be06d41fc817b080a02dc005814f013228ac5768bfb17fe3fdc27b911b15b61e7c31187eb0f761f3c60291e50d5e158c6008487216a128c0ab8149019b00fc3c0409980be05ec0da80b700160384039838507f210140a7860d0126139c5af80f916ba0e3c45c848d03d21a2c765824f23ca02648fe84a31fd610fc8ca87bf05a2171c8474099891a052401f80fb0f020a5c62a80cd02ae2c7c04f82930ed2043202fc1b302f6002c05b81b50356053c02f80eb1801017e0da817b001602dc0d58059070a0c1c0a78bff1fee02643a58795054e095c5d6843f050e188c3f5805f18090a1e4ce90871331095e7fb8a2b23a243447ba84af20de2672121c0ef207906ae0a781ab01d70e1437187bd01d506ae0d98035029e090c12b8d8918ee367c1358dab07be017c7f78daf01c618640d5426b89ee0ef41fc84050c46106c3d88ef90e7a47d44084257806a123427a825707be017c1438fef01c609ac1488d1318e208848ca429189ea1234039838f08aa0ef44d281e902fe31fc098889684d701cc1fc8d8718ea345c6d38131044216b430c88ac84af13d4246804700e601641fc8257043e430413583bb1f921ec43e082cf1ea60a441518c710e5e31fa167ca51152e0a8e098909c84d7087c27a848d00b23fbc071826b052206ac6c68d91036e20bc0f442919b0e1a246d3838f036e07a2135ca690cf5095e69a9147232a3172121c38507f2053c8e890d11dd6058c0b283df04862a646c48d9f1b5643ec8c5806f1b5d090e77583bb070a47440b2816302ba43440ab8243043e212487d8fc9013e295c3d887630219090e2468eeb07760e148e8815d02ae0fe42028d3500de43e47e487af0f560a4c6628d91025616b455b406f870a47440ae90d1008e0524765823d040a022c14b902906861b4c8344065809a0f5401a806f053601941d940e19f1a112c070422f8e76415210ac31f0eca3c3a0fdc149031d06d60058d3281d7142c0a8844500d102de005817b1a6602dc31540bb8c461fac0fe8c04816f02ec2858d33016e0f5402690891df6110c18840b797ce0fe40a78583036a02dc10f80eb1516361c268867b1df213dc6388d91198a20dc0fd40eb8b060fe41c7821509ee03aa10fc62321f22a6c33d42158b062a5c268867b1df231d46d38cc903f716b43be40b78b0606d412180b703f6361c6c684f70c46254a0fdc2430b0634d40f7c4f71ef106d614383df048624ea0c3c50b0f2e04f40ae80df9cd6061c0c5838b01bd) (q (ReplayFast.packedGroup 6 0x18840238d711ace087c6b9405f8d5246ec0178edb03ce08d476c814d05fa04848d6805f015e03ac6a484f5091a1884090891f07760b4421f8d4481d71884075811d9aaa353c6a983c909f207b2075c62101d60ef421f80f509f20b442478cbc81eb13d429d40eb9a0a35ac1468545130d02be63083f718ca31a48c58c6a80bf1aa476c814d0242017c0578d491b92372c6e8848d09ea0ef40d840af9ab2020e6b78d7d1afe0ef427c843f0c5214ea02fc3f70d5200bc0418ed9024246ec11a8c8f194a3274654848d09ea11541de8629034639ec29c85df0dda011c48f81a110ba017c38f40a7809a34cc18d800b0222013476c814d1a8600bc76d91bb046a1aa417e81e71aca35346318d610c3e15144c38063851a340a026c00b0222178c00585c300c62a0402686a9022202bc0538c05180628ac5ff8ff70a161b7c46b84f70325029e2e18a8100b203d436a8a3d0a161b7c07580a7102642dc6a48bb9086e3eb45e781251e62028428d853d05522f8a07ac4a712ba170c54086a9023a18840d28c1d145e305c07a86df09ee0f240d4c813062626b20d2c6210b862a0435481a509ee11540df81a90a8a462c7af83e50f421e7c3f687cf0bf2207c27141a99482142c36f8192834b1aa451b8c33014e142c36f80eb1df22ed44098c0d179610dc7d6812501423cc428d853d05522f8208ec4a70b862a045268c371892047461084f708aa1b7c314819391b2204a057c063009a002c3548111015e06066028c0918062ffc6008bfb02f70fdc8c540af80c6013400580350d5204442e18059015e079c0bd8c310daa311461c8c1b17720f243148545087e26d44e390870726274c023850f00ce414c2b2417b815e0134005811100c6257435480ed0c4205ec60e8bb1182e30640d2843f079212341688ef9086905ee31081110d5200d40f3818108aa05ec2a2821f13a600744ca417b837e115427b88eb0c4225745dd8c3b02f610fc0c990871061060635488eb0c4230cc617854507ee3f2441c87af0dae423a076cc37177e312461f8c2109ee0f2422a843f0c5212347e482d10a761ecc3818c130f720e141218c54815f018c026800b0d5204442e18059020202bc61886d5188a30e460d83c90c520d4c2a28180815f002c0518101009a0444031895d0b862a04354817b0c5203b40578a2f182e30640d283c907ee12341a987b10f6e1ebc3e0872d1dd61e2477c81d9041a2f1c03a81a9035a113c2238f4d035506b6761851b0b22119c239885a835710dc1c98526835320d44e98e7b0be61caa057c6290a8a02bc22a89d3041a1e22057c545077e02bc02c8c2f1f921e243db81d9041a1cb43b8858f13a619dc43540ed820202bc02c8a4d186e292c5238c3f184213dc1e4848d1f9211543d787ab008e1e24149820d02ae06d407680870242071c759818482f731246198c1d1876188427b81990351018e5f6804d8016170c0318a81009a142c36f80eb11aa15cc0fe404d80c6002c01a86a902220254026807f0f1a079c0bd8db51b5236c46d08d8b18f218742a284f90262277c45180470e6905ee039817d036e05ec6c48c711b0e3644246835315720a8a0bdc3fb00e60e3c06c918b1b3e05ec63a848d09ea04c43d88029064e1cf47df40d99b4e31fc6d784f708aa10fc24682a302621efc3e182d10f321ee41d4856b090901360058063012a1aa40888101009a03646da8da91b6236846c5861d0a8a0d4c48981818f5e3bac3c48799041a143c7a740d980160444080804d01461e34031809507f601cc354817d036e06046c48d871b22069424683530f621f0406c8f2b0a8210dc2ae8f0a81b336441a987b10e7a18745448a87020202bc1fd80591a261e2477c820d198a04ac8c882d101b234bc2348149107906060058063012a0444080804d0d5201cc3c6817d036e028c05783fb00b234fc30e918b0a8a367c0bd848d09ea1e2477c87b10f6e07641068cc90f821cb42c789d310d604ac2b884b282fb368c6dc8dab1b1a034e27b81aa80c7002c0be806314ce2a4c12b4063801605f406986a900c62b1c5648e07192a142c36f80eb102642dc6a184371f5a01e46758f310142146c29e82a91a51018e00581110bc6002c0be80d304be40fc0318c871566142c36f80eb10263be46a184371f5a01e466d8f310142146c29e82a91a41018e023903f035a187c0c080d3006a1aa408884550786318c2a2840d0a161b7c03190b70ae63dd403c881313a62274061851484bf002c3548acd159e095e28586df01d623540fec8131f5a3cc429e8238835b034c35481111c1a2b5c56a8c9b0a161b7c0758813216e350c21b8fad00f233c479880a10a3614f41548d2c8303034c3548ac3158237ec648850b0dbe03ac40990b71a8610dc7d6807919ce3cc4050851b0a7a0aa469240d38ffa04047b1844b1ef6034c0a58539035a034415b869f0ac60a7a0bec07300161aa4088817d1b3a365c6c98d951b320ffc24684f3030231cc03f8131087e1f546c241819b2e04446ce840d0d5236646c98101009a1fe46c280a3071e11547af879b0f3e1e9c3e784e10bde17d44e986f312cd05f600580350d5204440c08d5b00fe079c0fe8e0b1bfe375c7038c950c3e0f0c2a28131087e26d44e38047210e274c287817d00cd07f600581110d5200d40c0807f03ce356c411804704ae) (ReplayFast.packedGroup 6 0x25460b8c1d18362ec45ee84f704220774146892d119e17742cd83a312fe260483a8567130502767ab8edb012a2fcc0d98f571db6142c023812d012a08e45eb8bef042207ba047cd331a86018c026850b0012194436f90b70366019c76d861517da3d5c3c68d4d132e3d5c6318d5f0052085c6b08d650a8a356c65b8f5f09221e6c3d0873d0ec61fb403d8f0f07ce055c45585f88107011c01a8fef00d60e7471c80ff08860352004c04d00c6019c76d8047006a042c02c81111df2022c76785ff02ae058c1fa848b1de6008404183bb011e19ec04e80091a5e23b454e8a5114ae0fec11187ca8013018c76d81111df23b3c0ab804d008e022c2ff83f5091619ec04e81b30216025433d8f5700b22914479800911dd02766a18a3315a62a4c5298a5d042e2712047cecf02c63b2c127850b032a144433089351c523acc142818e8107011c01a80c700d6069c74e40678a1604040a581fb0955018e0238035009a042c03183df006300c4035859f0742070c45b40639eae011c0d98035009a185403386510f1a170c09680631a5e020c04781e702ee0eec04e823505fa06946cf8d89114e36a463b9131015d027604e8d2f07ee03ac0768db50326362a076c13307ee3f2404d87b1086e10fc39e8f2b17fe40dc68b408f9eae06cc3ec808f013b36bc6008d9f1b1236ac8c68da8811f3bac1dd8ef90fb23d5c30a891d011e3cac21b8d39013713d4414408f9eae04043ec90d11df23bac1dd891d1a5e06cc01a86150472026c04782ff038a36d40d08d8a810706cc0238f57009a1944096878d0c2a01645488a8d1b2a36643fc8d851b3a364c6cb848d09e611547af879b0f421e7c3e087ed0f9e138c27081570dde023c122875d0bf227241f385b30e3602744cd874708720b32031c1b3008e3d5c02680670ca204b43c680350c2a03b472891ad0fb208d478e812103ce05dc17e85dd0776018c0418d4901de351a041c0831aee319c6a88d711ae615146838d67015f0a3422a897a810703bc041811d1915020e04180af1ad206d465e408381063292077c4f5091a068a031cd431ab635346af8c6308aa35946b0854500c625ea076c1b3008e3d5c02680670ca204b43c680f301de05dc1dd80ed1a9202546098c0b1822045460740ed806a079c30a809501da03d40cf412d806a084a07ac095025a3cac21b8bab01ea2fca096c3f7012a00d40968c4117722f8c7558691219504b604a8fc90f5e1e64096830f02662ed47af8bb0825b3f243db872d0f621f0424684f507ee00d416884370746146c096817b182e3fac5d8417ba3161dc40ee8be0825b21bc7f58bba81df03cc0d98f5700ce1e34026865121a2028c2cd80ef1a920254609819f1816304408ac17b181903be0d990d10b363bac1dd8f5701463be40238615012a067c07784f51f9212343d78799039e3cac21b82d1022a04b416e8bd51ebe2f2a0e7c6150366011c7ab8ef91dd60eec07790d1020200d411c809b011e0bfc0e740ef9bd603ba0e7c1571f9212343d787ab038a04540968293179507167e487b10f82123427a82d1083210dc36583a303aa03440b9813e833f185460c8c2f187230fc61d84f708aa3d7c2a281bf13921e8438d884081df311460d8c4118623aac5e7835301de123c3d782d10f32463a079cf571a8603cc5f6821708d505de02380351fde01ac74e839d01ae38dc29c8713038903ce03390d103a60134023808b01373b34158911c80cf3d5c0d981110546019c69780bb013605dc0e780f3122636c20bbc1110546019c5f340f3809a18547ab81b302220a8c03380bb1a5e026c77c8853039e36846d48deb050d026e7ab8d951b322ff46cb83d901e6067a033c111009a0a8c11f8f5703663b3c7ba80470116180c1278ef91cbe17ac01a8059041a0a442b781551106026c04a80671a92302c22a8c0c80cf3be40aa8047049e397c7678ecb0216239411f8177040a019a0bbd04102ee0c5a04dc56f01350a4608882a30522350c04a8be885473b3c023808b1ca219d48ef817302ea19ec14fc69f1d49026e11f820d02aa21fc44286b906aa0eb440b874908d6026a148c11103663d5c7678f75008e093c77c8e5f1d96013401a810b02021f64868823f052202544728205847e08145f742919eae06cc7678f75049e3be472f8ecb0222013402380351ab60814144ca730cf508161028f5905de0b8409f83170eea1c440ca86ab01860082036d0af0a520404144806c817702ec6d642899c423ada143c6cd09f207b207bc73d01ed09862488cca84bf1c946b14257854a416414e82df0cae13f2121c6cd05121d6a10fc3c9036903b64ae80ed1889083637a885317ed07f6759872083f71c448214031808e00c4080904e81df151401a87b70f661cb43dc8edd0b1e146c0ec83a300ce10dc077848881773d5c05d8db2833306644758c1683db0fe427f83e307de40ec20d40c7808e00d47508e9d1fde38e47f8806b08fa03fc06381c4836f100c8ff404d9eae01320dac4f9087e123c09382d083630e14282805e835b1b341c7848f10961cac3cd87bf1195029e09d818a80bf04040fd404d809a0c6c053800b009a3b6c088805f1a6e06963548d3f1a6206861fb81939a6a34e48c58d3a81d731e463a8c7f18f6462c638405f801604443c680a7009a3b6c01791bb0d52079c02f8d771aa2))) (q (ReplayFast.packedGroup 6 0xf047c5838107ee129c6188eab147a06dc7d187af0916123c3cc8bcf203e057409d8c550282046c2a181190152041c17682f10156192c77885a68027053c04980d517d621a4115820f1efa18642038d0100263a643db8d4f07961b12009c6190b5a0fdc20785d10406004a06ac4a7081e040406a8f7d1e5a1f641f080ea81ab03b41e0810101260fdc5f780d517e904561e083f717ea2fcc27a806e8203024c07681011e5a1f6484d8d6d197e10bc636411380ea1612080c4a717ee1904298810102ce022485e91f1002a09241d1811307e6126c6df91a104ce40347dc850501f64052089c5050aad04060808bf3071e0fdc24686d717de2f0403a80bc82032fcc02283c117de3d0c22a879b0f3e1f043dd80f3090e2eaa07ec1670112006c0b6849f0fba1b9c7b386690ae903d65e9842f177903b604980ed17d503ce01f8ec31e060e7c1f981aa81db3cb46ab40eb8cfe240a06ac4f900dd023e047809301a903667e7824720221f9c805805300763df43ec8e510a2e008421880c3200a0ee4195801e81ab2fe43ec909b198231bc2178d6e818f190436d40bb867218c204dcc211e5a37d2047c14f1f26024c047809b1efa02ec1e68bf30176188c3f9815d07ee13d47e487b10f5e1f040638225178216dc5f440c78fe60574765903904e601fc5178a1f0b56454205dc63517e9026e207814f0126023c31a87f31f2640e408884a7013602ec5f9862307ee2fac062cadb17dd026e207814f012618d43f9815d02ae3e4c81c8111094e026c05dd2011ca2028e0ba81730106027676586391d3629f4393409b983a2f44620848f09ea0eac619408f9d7a013c127840f0222023c7be8a4503ca3a6a047c6350fe605740ab8f932072103c088808f183e2f4c621848f09ea0eac61a408f8fe63e4c2078111094e21a490087d91ca2352c08980831af61fcc0b9817509ea0c7407e8e9a81071aec2638e63003d015e27a87e702ae3c44736876708a61ed402b900480ff3e5c125861280df2a147cc90ca80db0bec07d405f879a188c0f6404da02241a47e740318d920fd2004c05f009a042c004803107be3a7429a85250b3a019e1c286e3095a142c39086a11d8d018e1109051045d00c602f804d07be00d408580470061017e004803500be018c3718f8d0a1642dc221806702220312033c063009a002490086510176019a031cf5703660024900807f17d63b3c0ab8009240201fc5f98bf100c6100c004920100fe0664026861509ea3f243d787ab22c22fba032c3bf1f15017e00488cd001206c4004814900be0194088806c80bf002403f8063240201bc088818100c60024900807f00de04444ae804d014606641c2861521a2017c8e8859b09e2055c0cf83f708361ebc3d58bef17e645845f5406f809a194400480c7009a1944004920100dd01fe004804d006a020c32886e100fe3e340a2850b0956110c062407f9eae020c04780d5009a020c328807f01aa027402680830ca2018c1fd86150f1a03ac0bb83bb01b236246c38d8b026210fc04d40d982ee0eec01a83fb01d6185407981311df2036428d83a3086e026c07640f39b5e36a46d5918b1b3d03661fd80eb00f20364076cccd036a368206cc38f07f601cc0be84f51f92026c2468f8b01b21edc21f843b08821a642d985b50a8a1cb454a8d170e6216342c587f703be1a5a06ac00903620134041865100da002404e806307f60e1430a878d1dd63be402f91d1077613c40ab841b0f5e1eac6988d3901aa123413040d5852634d2062c047011646fc2bc82c712a1020e0d9804d0012020c05d809d00c6185406a8f571df219ec87e8a991536294452b8a8b018a2a5a06ac04d0012020c063c8490036243414d814902020e1433d808b03f6197c83540c5877e06d205dc3850dc6142c023867b053e022a041c11100c601340049201006a18540338083013a03147ab8ef9017643f448f83bb1a623d5c69d80c71b5231dc1358d9e818f32c462e81b51a6903160049201022201ba033c38500cd027604a806281073adc2aa8fde80cf0544371850b216e12ac0334063801248045f68d331eae0024026838500c61944370808302a23e34256850b1d9e112424b818f1f821402041c063011e3d5c0418d5e811f013432880090a7a08cc66b8578810735747ab8009070a00d477c8959196e11ac09583ff091a04040a4805f23a213c40ab808303f2340a041c12b07fe1cec3a08e271c8e3aea031c04700120e1403181510dc63e34285808b031e414c7524067818a08f439082090695018e1448f5700ee044412f800900de11aa004c035009a011c00483df20f5002603181b3009a142c03380090ca21b7c85b808f010634c401a81b3008e02bc7ab812d1db602746048c0517fe300c7fb854509ee2722057d0310abe14541d182c51e2502767ab83fb032634fa041c08f00c6013428580090ca206cc0238f57025a3b6c04183ed1a9202541b68c13181a151421e84551392166c3ae88fb04b22592041c08f00c606cc76d8083012a2faa041c0631eae023c76d809517e601340318edb0012194428586df216e06cc7ab808f0106019c04a8bab1dfe011c86082a1025a02745fc8bef178213dc22a8f5f024a12444bc89cf0f360c542df409d811e02540318edb17e9020e28586df216e019c76d8f57036600d417e8083013a) (q (ReplayFast.packedGroup 6 0x361a037c40f09ce024c345807117862ffc24780750782100c1c78093081e194c1fb814f09f210bc069806f03d2128c6018c05180e00fc7db853111ba00741d1839f10ca10dc2dc85190a86166481985e1117a1e6a038c40f09ce0f04201868b01260fdc5ff84f900de30140388c070c322b6c3628c030f6237bc3b087c1024204ec2518d2f087e0b0a038c15d012614c403890bd0a461f72038cbff0782100c1fb8ff718063f6c56d879b0f3e18543e087bb01e601fa032c01300c9015e202805680cb0194207811100a6437c253814f0b2e402c4ab91e51f9e21a415a80b70772180403840b7807639a422e8021085202da03fcbad090e2ffa031c2c100a6437c0314065829e01fc01d900b00c901fe80880531f6e01fa051cda718fe10bc669407f80fe024c2518bff085e2f0a03fc14f007e019602990df1f9e1f9c8df816300c742848a282b3077239a40e84019a40234ba009c14f002600640318b4900760204434822b1e5a3df425380650fe618d40514065880621a411583dd041e3cb41fb8b5502022d5a031c14f1692018c7c980bb15d62d4403983810c6a092c046815d081e04441c780c7044a01fc7cb82770b56285c30a8064818f2c740958b55103a2d4c01582210c460efc07b905481773e4c575808f094e092c046815d0d0218d42078111168e2d545a986cd2302188c1df81ec80c72d240a780bb01d2031c5ab814f01da045485e816723e20924031822501d5018e58e8b33071e018c5aa4115a1b204545a84063805604ac0314115880601cc06984f5071e2e4c593905103d204ac39d89b10fae21cc015822120a903b60a7822d01da42f40b391f1049203ae1c0840313f22c745a687851e320ef458281b50c2a187486a8b52818f0e3c1fb8aff15ce031c57e861920a21ebc57a84f9036d031e57389ed070208b40758af9217a059c0b691f104923c640638531089903ae03a840301d503a65758b57027637bc07640bb969203a45a38aeb08060fdc05d8b5716aa4604080c619022a20945a640bb95d6103c0808fb7008602ec5ab84a70d0201cc201838f07ee2ccc81b873b0e7a1e643d88b1d169a123c1de86c50e5617b414740e9969203a4575410982ba3c0c780898e81d303a4080cb5701db2d44201807301a62d32075c0d315e903a685e824901f9038e58e8b4720a2065a00cc4a700a6006475e80d8803340e400c40c7880e2b9c57a8ae515f6187410f40198026053c80590110fce129c87080191f9e0ad407580c701bb117419686690cda39fa063c4a701ba40448058fcf21c20ad407584310566014c06380e3236e11742148f2b0fa6040206ecfcf00a6436c80890e1201603b200ccb5700a6436c8088e5f0fce055c1c3900b21b20fdc2538407003215bc0aa80dd16aa16b404780e915de2c8458491810f9503a636684b70f7e2adc58e40dd894e3f3c15a80eb08a61f9c0ab808f01ba2c845848e6d1a91037622e832d0211006615982b52022402c86c8053094e040c06e8b55011e00640f980e90fd22d1c3e0857681bb00fc8d382b3056a006406e4117969a2d4c31183c9050e2c8410f8b08822b1ec417c910d16a903560158221100a0aaa047c4f51d51004e253808f0bd6004c06c808f0026053c08a80d480631b1c01840e39f9e404406380e2822b053c00985eb094e402c87090111f9e1f9c15a80eb08ba0cb4334866d1cfe402c87082b5094e17ac8088fcf00a603ac22e84290cda39a415980c71e563f543e991b7020300841cb8f6c81eb0d0c171818e81d7014c07540ed85660ad402990df01d9035604980d50c32170c3f381571f9e091c02991bf21be101c253900b21c240440b183871cbe03a4229845d0cb619a437580f50ade055408a86cd0612229444a889123a60b8c134830b04d903d607d801881d3186420381f3200a1fb41dd87b70d8a3f2461840d59f9e091c02991bf0fce101c2f584a7201643848088163070e397c08080f501aa03a425381550ade055c229845d065a0454084c65b0852042207ac0f5186904261fa8f2b054a042208acd49175e1a745e24109862e176c184410180a646fc3f381631f9e437c2f584a701db03ec00c80eba00a0ee41e980e2803300fc734845d004219b4223819505320062074c3b901c73f54302858081ab0f4c80280e9236e154c86f8a6f0c82035421481ff02de117206ec3b90ab6144c2c040d587a629bc298888f0b51031618086c7022d02ae15a82b30fa502a672d85c08027031401d8081024221a4115820f1efa02a4207814f01aa18642e184a70fb2426c00983c101ba42f404183e1015609a436689ba81bb03746bc86f11a1103761e0838f0c3216b41fb84f51f9201bc27f86930f5d0316054814f01aa18642d6809317d60f040228115217a0914347854517e902a60a780d50c32004c1c783c1015221a401d808124021f6484d820f024202ac366828722be45bc65c40ab9a8a32cc2178c5e8153004c1e0838f029e035430c85ad0126101c1fb80a901562fcc85e824917de03f43628bc110961ec2055c61907ee0312054c013029e035430c85ad0126101c1c080ab0152059c85e91f10492289c5e08bef1e3210bc5d540a987ee02a403a8bcf15b62f2a055c381060e053c084815d027631546f780e30152192c419882d10360a9c1a880dd0f1e1dac0ac40a9871e) (ReplayFast.packedGroup 6 0x44400982530076014c86f8e511f9e46fc43480630bb201f400f40b3812e276400940ab802618843148ba4812f025c009407d80a6437c03e8fcf0fce42848df816d01860acc35e406d80da105204dc22d01761b8432283831ed9023e03a8b1c8107023c04140718292040c14b8fe309ca0342026cb5701c62d5201ec6412131004e01e8b45009a00ec762803d002634da02fc03b20160122026c597007b017c0098b4f1ca6004c02f803d169e053c026840f1d7a18d400a805107c20e7c1ce877f0892110c07489f91bb5013602f8b570026017c01e804d169e435c0a78b4915d602ac04d811916a2061c03881bf169901c65a9861d00e1026e1fd822701362e7a055c61116a901c61fd8073071e26c40388fa309222cb48c58b2681372e8c8c58b92809b2d5c2078b4f0b86089c0268ee9169202ac04d8187081e3ba42d6861907f220744a38e550a3640c4059815116a20fe420783e1018e01e444c854516a5031e58a918b161d02ce8c090dd0ba21f443ed8b0122a22c4a04dc1870b5a2c7404d80d5018d02ae1fc8af915f6462c57a404d829e2d3c2e1822721ae2d2457580ab030e01343eb881c809b053c026838f0b5a18641fc91810166251c0678b0116562c9c8ab8810819f16b41fc80cf16a102ce59f8b1b0efa21e2026c5ad0c32103c7ec89f5009902ae0c380ab0166031c58e80d584420e3c2d683f9019f1df458240c782a2088401580730b5a18641fc8b1300f22044757873b0e7a1b2c88b87b109162e3c26684f1036d02ce2d6861913f2013204dcb1d01360fe48a887db0e760aac8c88b7081370fe45958d4901362e72055cb1d044216b41c783f9015645443be87db0e7645748c8851b0ffa2c22055c221005601cc2d6861907f2352450991910252013439d873f1d5e2c4c88b87510d960284146848b0172142c745409b82520352026cea10776031a01ec03d0026017c7298b4e807b40e40a7801300be2d3c01e8aeb07f6024c02990df2022402c87087ff01da02ac15a87e7013603dc0ab83bb01fa1c3c58288110e7a1ec4038804d17421fd4598404da1962d4a01ecb5515d60fec04980e1009a2c64029901120160224598803d1742055c68787f4809b0fec0299011201643840458089007a0ad41c3815701ba2c740f983b90fd23f5430282f90cce0fd4026848b019e1f2c8ae8b150a422c0a04ec2230305024e0a590e1020624da041c0f9172d017e02f8093029e394c31a8f7d081e0444434822b1ca2020c3f9817302ea0272049c05f002603640498e531e5a35d2049ce531efa341c7be87d90126426c728812110d208ac1078d771aa2319c6b38cbb1a8e0e3c1e08045051a03c403a80a100ca02cc3aa874d1d321ca40cd915c81b3017c069ce5301b1024e013802518b1021e013802518b5017e04980870026053c0699039081e04443f986351d7a3e4c00a819907c23dd4075839d148a017c60f8c3518860a0468840eb87f23af400a8ecb1f2618d420783e1073a0e7c22484430efe03a46ed8a41145e188c07a40e98c723b92069c14f081e044461e862d207218d47c98c19187630e431180ea813743848db9005056a0acc79f4087802603a404980d30202021c20781f517ca170c04d8c370232311488d87a30e7218441f08c491d42078402e8bbe810f053c08e840f03ea18441f0818702321844750810707821b5c5fa861d010e288c08d8be0810f18741e0854510160914542879f0f9e1e6c75084070d4e078443a851b073e0054043815701e62f2c0788ba881e70e3c03a84910f4e0a4c2098a3701e5041e6208bb917c6041c618411d8c22307430e83cd145e305c08c8c1b023713dc079411982da234a08ad1510fb5041e07886a68203034c5fc8bf7044e2fac30c8bef07f22b6c5f940f5947a2b6c51b40c787f21ff406385250a6a3a6476387b7220e395a063c7fd0296149429a8ec7018d03ae56d8c2e81d3004c06980e9012603aa067c20f019e054467f84bf01e903ae0a7900b01d604045fb40ed9dfe3d8c46f8821045214f407690c502460a82080cbf9029e04045f784f717e5040686f8ff517ea187407940fd845a1ba40a8823681ef014c22180ad08ba00841ca900481e71b7c322850b035103b602081f1037503ae86f87ff01c103a6069814f01d2024c075403d8082437c02990e121b63f3c3f382b5056607c406e83b91cba18147ea8e4b00420fd401e8ef281d7402c87082b517f218643f383f90b863fd406e81f30fda1edc5f9857b17dd03a60a785c301c30f4c8db854f21be0e6c1fa90052016438415a912481a7024c5f840c788961ff42e684ce81773ca4370834880e313c436f864507123cc42b98fad1c6101be2f384331e9901960508125051a40ba02fcc3509ee310a009c013168a004c032806f0b2e01c41e08e51028e02ec02f86bf18b9017e728814d1a5e1b3409c812110d2083c2078111094e053c69a84f9050e017c30a80e1199d02ee728840f022205e2051d0a901f901fe6f8832880df0194009806f10d239441078121029a1f6484d8d2f00e20e3c1e0807f014602ec6648da50d9a414445740bb817633442178c7c81771864143407f9ca2426c3ec8121014601fc85e816d1f6e059c028825105620d6c08380b78a0a063203fc3f71a6a0684298801f086e0b6c69c4071a1361f646388cc5085e)))) (q (q (ReplayFast.packedGroup 6 0x13c40ca809f07d2122c0b5811f0dda0bd42fd825b065d01760a2831f031900160e9800900ba019403f800502b2025c0e781e70302021c84d83fd0d9a04cc009813880ff255c0cc400583a6001404a80bb051205cc0d0909b004e04cc1fe86cd00260462002c00912ae074c0e280ab037e05e48e080f1087e1f7c3a8800480cb002403b81fb0532019404b80b90301019603b820303f60d3c0e9800907fe01ec3a18e9900ca470405d80b902e501960fd8077034602e40d5405d8542074c004806500120a64004805d036202cc063861b00560b4a022c045046a0a4c0db406582b202440cf405d81220402022c0f3022e0a4c05882a303a6002402e81990336033c06e909b0fb2076c1e28045024601fc0be405d85460024150810703a6017484d80f9031a04040a283c5008a03c40ed806480bb02540bc80e103b603c421f805d0e9e0012151c0fd054206dc029909b201645140a280f70fce0ee40c6840d09e6055c7b442a18fb206da14fc05320163f3c3f38911065a45c214cc19b0122033a149c00904670404048810681b7036c5db420d8076480c80782330a6a21f4106423380aa08ca148c43f111a0c7a016c02d002710fc009428f887e1b42144c009018d0a1e0048192850b39242bb428182923f7213fc42b1e1909e62d1879a80fb196403e4273843606da133c26717460f0c5be40a98cb202a2135c4a707fe003c0e2426987fa38d2133c3c5079e37ca132ce25101d04960c3831f0249089e21f831f0eae089a12cc13304b109861fe91c10d9a1cca0d6c0f907fa06b2121c3fd0485028e88180a280cf360c033425f8786238205ec38f017909660128fa6841b0f5c106401f87fa007a05ac50b0169093e15982ba849b09fc08842478c5e044205ac63d0979005e216801680230ff4366813309721efc3e1872b0ea2004405a42398a8a478a11bc50d1d1d08ce1e8900f073e12548ea422fa22e1efa10fc5ad0b09087622a879f0f7640f20b0cf1f023902e621f813107fe074c10f821d051a1d0c39f91950f161d4400288d1017203c408e809f0362064c24f86cd02c229d4198422789760f9425a421f840640dc0e94005840600140e9409d88020272109c75111a1054e111905480ab0f44726804102a6403c296842908ba0b142ad80548423141c36c420da2fe164c1d84209a2361e8c39c805c801f003c1ec4205801e0932101c00f04f107fe007899683f7003c4d741f3801e430a0f7c00f0e2907b600789e483d3003c83841e7801e383a0efc00f141507760078a5c83ab003c56941d3801e350a0e7c00f185907160078c2a8383003c67341bf801e2bca0ddc00f179106de0078bec836b003c56b41b3801e2b220d8c00f171106ae0078d2a8353003c6b141a5801e38220d1c00f193106860078d9a833f003c6ce419b801e36520ccc00f1849065e0078e02832b003c6134193801e2e120c6c00f18c5061e0078c948303003c64d417d801e324a0bdc00f161905e60078bb282ef003c5294173801e31ca0b7c00f1c1505660078b8a829b003c6cb414b801e29ca0a3c00f18a505160078cb68283003c6774139801e33c2096c00f195904960078cea8247003c674411d801e2c9208dc00f19b504660078cc6822f003c6ad4107801e2d2a080c00f1a6503f60078d5c81f3003c6a640f7801e357a07ac00f1ac103ce0078d6481df003c6ee40ed801e375a075c00f190d03a60078b7481c7003c69040e1801e305206ec00f1ba903660078dd281ab003c6c240d1801e2aca067c00f1705031e0078b5a8177003c68a40b3801e2cea058c00f1a0502ae0078bde812f003c6964095801e2ff2042c00f1465020e3278eec80ff03c4032404da1be28ba00fc43f06e5004e146848f014222d2007c40f001e00240a1800f8026025405d80971ca62d3c0268e53012e020c00f800f0026021402684f102ce3edc02890bd02da170c900886904a644bc11d825105720da403f404d9ca6025c5a792011ca204e4026809721b22d1c728812110d2083c00780130c4e1b34055404d9ca6025c5a7804d003f0214009840f001e189c2e1920104ca394409c812110d2083c3ec8e53012e094c00f8116809b02c49008e510272394c04b804d169d01fe27584ed093601fa026c00f012e170c1c7804c816302140098e5102720484434820f2402394c04b800f0c4e2de45b48b230d9a123c055c0b103d9021604b900b15d6394c4348e510242021411883b5012e1f6484d80b301562d3a059c097010502ae1078097001e045c00780130c4e10141f18d48810b004c129800f0b86255a03fc49d00fd01f672d896b08a1007e127816d02ce02347db87d912ae253429b801f1be2070c7b781c11eca0b9434a913b08a210ac27740578c66002a007c09716aa025c207811100fa02cc11a8085018e015c0558b4f16ae00ec3ec801316662d4c5a38b05077e0774007879b0f6242047e480431f6e2d42063ce530165015e2078111012e14c45a78057002618845ab40578166015c0098e51024200ec1d18097081e044486b825301de2d4485e816d02ce47c41288df106d213b427784f10916068a05dc09715d501f604b80571691018e30283f480af02cc7298063012e402c5cf8013016601f48cc8ba30c522e643ec909b162e015c597407d80c602cc009825312ad018e0598a81081e) (q (ReplayFast.packedGroup 6 0x222480e8b490abe15144f4409f849e27e44fb90eb04e20914055816d06f2027a055cb53169a00e45aa8b57020e2d4425480551691027e0f2827a811f21ec12b40398d6e041a016caeb0033027c729810d010e00e40838869003208ac07386cd0c9a1f647be83fd041e00ec0408121009e426c0698b5321b22d340478b43166200b458c408f811e16b430b85d30fb6445c5a440199ca6043404383fd0076041c04081210b8600e45b385ad009e2d8424680190fb21b345838b5d041a02ac21f8b590faa2d8a086c1070072043431d8b44821b00e45a281070076108404081750fe5039e1ee8d2e8073033c0838eef04a6255c84d808f0fb2013c1188fa5214e00e45a68087024243645aa83fd01ce2dcc5848d4916d208bc7f540e7a1b22d5c130843f1609027e0678b54812b123c148404f809e053c12982b901cd013e2828167012a013c0028ed50dee124c04f912f201605b480a845f0b7a19b47ce8e7e813f025402781670a0a13a4002404f82ce1414805816d217a013c1b383691bd1013e2828167225e47c480a90bd012a013c0868250809f3edc00a850502da1adc805804f0b7a117c210864908fa0e8a027c09f009e402c0b68de702d2020c073d0bd02ce47c404a8250809f027c08981670a0a44bc02081191daa3bfc37b900b0852039c6f882bd009e09d208cc0950009044e0b38505012a0104795800509263b541d183f50dee467204fc10d013e3eda086c50502ce13a404a91ed0009027e282816709da1bfc04a90bd00a2094204acf5702ce3e4c7db801500a6013c04f80cf12ae0a2c0848df1012904267d88f3a813f0a2c0db8f5705163e4c11940958a0a3e7a024c09f0129003e03b83ff001e065a01cc0391efa0122079c38f08123e12076c507084244fc03040dd858a013c3c840d5850e050c0c9406182a2142437184ad06c60e1424b8061098903468f8808d202e062a030c1510e2e0182067c6b7022202f672980048177437c8e240b99f821c041b4808c816f014c05b4087810e2e6a05bd145077102ae434820f00760f6c13e80b72176146c30a8437084602aa05bc3db0d5902ce35d87210d8647a2055c3fd1d7212c2051c1910f21027e080821b035100260a18008812b025413981c4813b1b7c80d409b847e137a04cc09d0e761e643a187ed1d3200a4097822308020f0c03985ad1eaa102c2a28617222e41f47af8f4f1d5e17dc35a84250a3a147c1ab8814812f04440024087969e17ac842800480ff16b4079406d8dea3ff2032c5ad0c2e115a02fc3ff0b5a088c71d405d83c6078468b404580120562021c61b0c2e2d8a01ec2210a42099403d4005800a03f200fc15d23de042409b838100da0612008c49101790016008909b022e001400887d91e5a050c90081d303da06a41fe86cd028a123c0c6843f014212e43e1875104b2041a008c005022e050c008801f04d6011401e9011027637bc0db810700e601740988042807b09ac0a1803d201606dc083818d01e601cc0a281a901f2123c18f91170e9900f61358143007a05e40df81bb03de1be40ca403d8286041c03f807303e600f402e805f034a03b4092874d222e05ba02fc43f1fd60b6c3e18099023501760c081a3030e087c075403d83e61f9c0ab805e803f01141c0801f0276019404d401f808a00440db8143003e041c1168381217a09240b684d304a6053c079818d0296051401e831f1e8e017200fc01f00ff04c4095814680bf063410a8144808b00440a1820300be4044032804502f206fc070819500e303c41e2821d2235019685e8fb70492006c051404587fe4044022405f8022080c0aa81b70286007c0b3816d0a0a0ba200fc01f07fe01160a18043820e063407b8f2701f1007e80587e702ae07cc07b814507fe04340c6401184a6053c0a1804504d6010c1c08011202205743b0841505f647bc78c81b503aa077c04281b301a216b4039858480230114021838104d600fc129814f0286004403281c5039e02140df85ad00be007a032c14904a6053c0a1807f01e6041c04b80f68023014c87087e71f9e01c480283b907a6181400840438212081404390bd02ce402c7db816d049e092402181b703a603cc129814f013e077403282ca813f01cc0d480f90b5a102c0d6408784d606dc0e98143020e008c04380f701e6025e03981a9043e03e2043c1f30fce055c07b80f3081a13cc0438141050a054a043c1a90b5a45940a94045807e01140a4838101360524129814f00ff42f40b3816d049e1e04124814b0595011608481b70286041c129814f008a3edc00d90bd0492093c0b68167007e094c0a7814b03a2019607d8387016d01161ff820503a603cc07b840d00ca03e416d911b086e1e6c795873d008901960a2814b23ce1f9c14f815707ea16ac2dd85b9156e219439d8f2b0089017e85e8167049e092478c405d81ee03d48058a8501f101160db8145232202c2012c651001500160028293240206da00fc7d903760384089819480230a7c1fa4005822e011400280fd01e6074c14980090542007c04a828902e6068484d80f1087e00942d6811900be01d424780d50816004200fc1d303520ff436691c10fc2391c00f81bf02f6426c21f813302c1007e0e991c10fc2391c76f87df0ea21f6c3d6861b04321b341fe805d213605741018179087e007c14782590972) (ReplayFast.packedGroup 6 0x2ec260806e8023020c008804f01ed0046018808301f2020c01e81170086004c034840100e6050c000807f002100f63f981570062010c24882530106053c00980770286000407c811702960eac27980fd0c7200f2018c7e702ae094c041814f21c20ad481c80051f9e014c02184d3002601a420080930132026c01883f5065a0ee472e8021008207a43fa818c8063093c28980308137437c1e9839b200a46dc1fa845d0a9e42aa04cc0531de639a41fa83b9200a0f4c3024093810640e40028253029e024a021c04301060512036c45509aa2722034c0830351015602081088073123c42b40138106004a013c6170071004e0db8f7d0086051402a81b700763b140ad81d30352050c0008e510fb2048407e83fd0d9a02c40c680270026045a02fc7010d8238f202ac0cf036d010e041815d071a1fcc002813d0a16062a01cc3c720d900c60299197077100b62328844805700c41a2401f90a601b45fb401981220002003d1bf06b10006000804313f2007c05291b302ba04dc06691e4800327e402a804f005a24cc5a88001168e02644fb801f168a010c08381490a1a0e140c58893031e0594131825b01f621dc0e38886800300e45aa830700022d5c00f8019047e27dc8f28007020e00e45aa800116ae007c00c823f009e2d4402a802d00d218dc286809912a5001e0218103020e00e45aa801f168a00b403480070c4a2d4c357850d09322d32000c02d0056000202ac02b169d010e0158b4f160a00b4034804f00be2d42015c1071dee010c02a802b020e475c582405580aa026c5a9802b160a013c5a8802d0802041c03480071d8647643cb851b16922c7408a880e8137007c5b38ba50c4a00ac58c804f174201540168401020e01a40038ec323b2146c5bf85d10fb61e5c8a88b3080ab16b45ab404380722d52015c043020e00b4034804f003e00e400c80d30eee01540ab8b55005a01e4014806920aa1cec713802b1e1e2c7202aced70a1202348f880d113c21e1c0a8809a80873bdc083400382ba029a000c05500e6041c5a78007009e007c0008d2f16de352420680031d86476428d8b69071e1e92001c04f1a92015402f8b08800301545a7801f0002010c001861b160e017e8ca8b4c80071b342d683ff05a6174c00187da8087013c00f8b611626186c8f5400180aa2d3c1ff8107000e013c00f8ec323b200fc28d8b4d073a017c1ed87db00860b4c0008003173a0a0c5bd409989e62d3202ac01f125500ae2488b1c800f013c01c809f013200ac0168055071e001c0d8819302b2100410d85ad089605ec3be811d02ba142c09e80de800f00b401c800708022d52003c039000e2d52043c55f0de601d6028808a800f001c2d583ef009e01541d2802b210e112c01684a70132027c21b821b0b5a16c42d78ba1143a28645ca8b1907ea115401480752172130c260873b0e7e1d0403c8b31113e389c3a880a120be2aa41c8867c800f00ac2258055005a026404f803901a6001c5d38b19043601d439d91510eee2cc2003c03916aa001c5a6802d0132086c015844b010e01d4582408787b6034c02a873b0f323d7c5a94075805a00ac3bb881080ab013c02a8b7b01d200ac3bb8b2309221f1476b803916fa027c5bf85ad005a026410d861b080210dc22583db1616018401480791022043c5b48eaf0e7e0c541094055820e0f44003c7c50055000e1fe8003000e4462015c019013e00ac57f804f15f21034043848d013200e457e861b0b5a0ff40838437003e2bd4279824315de031c572807515ce04ec02a4075809e006457c84f3091a00e457e83fd00ea049c25980f30f7e02ac57840c780322bd457f804f15f200e457e80e70c122b9c57880750e5e1e6c7af823715f500ae04f8087005624cc06380e7803e0292063c0871266048400f85d500ab3f840ae801b00a24132015c0c7013e021c1ff8107013210dc027803900562e7c5c98f0b0f7e1f243cc874503f22d04849805517463d7c5be402b8132086c06385ad013e021c1ff8073020e10dc015807b0e761d0472380d3091a423c78584b3064a4292069c04f16a100ae063809f010e0ffc0398107009e007c0008007005600a40698b13167e2e3c0528609212643645bd8b9d07863e82069c5ad086e10347c28b4c818f027c04383ff020e026421b804f00722e9c5d0821b018e2e5478591950f7e1f2458c87990e8a182403d81f916fe00045a18f4321260f0c5d240c780322bfc043801f026224cc58c80a5931e3f840ae91c28133027c21b804f003e00e45b08b6516ce16b42068099010e039c00f8a6700322bb450080c7024247f409a80a5007e057c69740c7809e007c5b0848d00322bb401c8b65080201cc06980c681cf013c00f8b61091a103401c8b650b5a0064576840100e6031c49980d396ba13cc78580f30f7e2d64055c7ab07a2411204cc01f018e027c5b3803916ca27ec4ff801915da112c5ae8b071dae1f148ed83db16b22d8c03080991a5d027e777810680d3007c01c8b5504362d1201ec38d0c6a47941258e9b00d209dc0f88240806300c4182401f820e007c2138b4e803f041c00f8eef0079007e4fc89f700322bac4998131003e2c1201ec01915d6027c599802b00722d545ab8401020e00f43268b52813f041c84981070c9e00e45aa8b5716a6185c2538107049e027c1128b470d9a))) (q (q (ReplayFast.packedGroup 6 0x76286841c80074214000800307b6007c00e86b7000e4214000800307b6007c01183d1009e146c61a8c1f1886143477784211896185412f40238022000406d853d2212301a00fc01107b6421400080030046007c6b581e317fd007e28684210c2a00441e880071dde1a1c286908500020f6c001802300c6013c38283930776146c0158c051fee3024016801e80570044286842102163bbc003908507b60004001802301b614b429f83d100c6013c1c9851b03c631245208c4122361e6c17c825d0b9e09a436590191875008e008804f07a21c14003839307b64214011802b03923a54727850d0d5500ae011804f07a21c14003839307b6009e286801480474214000800317dd005e7e38a84802b217c34288f9002a005c01388f680070244777802b000608dc0088023009e0164003851b04de021c382850d0d6e10742108d8f1b6636dc13383930c2a446c22a802d8a8a1e844e489bf0e5a11dc76e402380221adc6dd4003846e0044001826f1b221434008804f1b6a446c3cd87c10e7a008c210802d1b5e13cc038820118fe055c01b848d0aee34ba01bc1490bad00b600880610eee34bc669812902a5000e0088401004601cc003851b0b5a08dc13780030f8a142476b80610eee0e4c30a8d2f0b0617443f2874500f6048409484cb198a333c245885680070044027823704de1c14043840100e614342108615000636ac6c48da92262019403685a0800700442d68401009e008c03982d31a5e0e14001802d0b0a34c2016c0111b62362c01c8ccc8057024401e402788d223ea00fd11b150a311200ec6b7188d006e00880cf12ad001e28680111dde42b4000841d08420eec1ed83d10c2a107c00386a50d3e162400f83eb004e46f400d8d6b10be02440158a4080371a843528091005a00745328ae30a42013c00d8ade805b1a7c3528ab5005a217a013c01115162a6c54f8a610de22a7200fc011064610741ed90ad000e162434f82c90d4a3bbc21083d1083e18541dd8001003e2a2c54d8a97153e190c2a28a9d0b5a009c122808b1eca032400e805b10c2219c236886c803f0044191841d07b642b400385891dde10841e8841f0c2a0eec000801f03c60244016801d00562932016c04d0057394c3ec81c2803b1a84352801d0a8a241c47f891b08da135c0278ad8803f00441918041083a0f6c85680070b121a8434f865f08423bbc0008643012229047288231098e0cdc03740078842190c003401d84722a1200dc8fd122a135c4824015802a211a00bc47908de23d200ac02d1085001e008841d07b642b400382071dde10841e8841f0002005c00a803b007e0e548df80890f22199411e80e50566006c38b870b003a416c015401d80221c2c3838717047a19941038001018a0a741b7813f009e02443828fa900bd006e00884991ad6017445f88c50ace230200bc0111dde01a420e83db215a001c210810b07a20e8c6f88017047621a400e805100360ac40628251011a004400f823b040e042c000804f1d6600dc82d87070e160dbc09f91bd04aa191c6a484d7117500de008823b040e00dc029817105e6032c0ce4053831e032418b40378022007c11d8207000234bc060809104aa231473088ba80374394165835d00361aec2638f5c803b004411d8869003e3bbc034841d07a20e8c6f883db215a081c210841f000202240458791039a0acc0108f49017e10b4061826d009e05740c780ad0e121ff402f88c905ba016c40388bb09ae231a00bc0111dde0e8c85680170112022c3c881cd0566008405f80c31fd1005e0088eef083a001c1ed842100a20074158837f04a2023401b801700a608f4015869500c201f2029c01112ad00de00880511dde42b420e83db000e00741588251011a10841bf8037052e08f4029870b00573ffc015405380220a5c1bf820702060bca00ec0690842042c87282cb06ba006c00b8e9f0292062a00dc35d00fd005e371868d00f9001e777841d07b6108408580410646006c00e806900a64394037829b002e001c02887e305960cd419e807fa1ea1c841b5808c802f005c2168211015901be00881bd1eca028a029c01105660a547b28790803b004400d8323008210741ed8eef08420f4420f810b003a01a40298081047e1fc43f1879080a7014c8df82f71ec901a600880dc80a70b2c02891f103ae030c35e401d8022006c19180411dde10741ed842107a2107c08582b305621e4400e8f650fc61dec44580530d2a08fc728833f0e4201a474280a880d30fd4887827e8037004419180411dde10741ed90ad0f3a0afc72c81c906e2082c173801b00d2154411f80b31ca20c8c77784c70e42013c05c40698022072477787908037004472c82bf05660b9c17082ed0f22006c2a8804f01da063c14083411cb613f2031c0110942307202fc01103721994427883f109a215426b880c80a7010419940438802086c3fa81571d9e006201ecd350023020c0278010802714c48d08fad08c613243a983a280230044009824d0c220012009c011049a0014009805304a6053c87090db070e017c8c34013802602c40a183e1002209340028ea101ea03dc008824d022e050c00081e1007a03bc1048180807b06340a18117000203c435380f8806340148db8fcf0fce0cb40314013802209340028253029e050c0fa8f2b11be14f477f822900a6) (ReplayFast.packedGroup 5 0x44440964027801a042c3529087013a0e8a00bc0350a6201ac1cf401380d200c2008c003036d00360018111001a1ba4008804f0ac605447c684ad1b06142c05a9053092e1c8c02f870080230e14006c003001a033c00b400d8a161b7c00680110d3e033c8d08531004e433406b80411f5a169487f400d8842033c0db81d3019e044400984d30dbe15cc025800d0bc2009c02d8fac801b134c088804b086e045c01c851b0a7a14a41c98399001a40c48438049092e19bc0908059008a01347ad802c809b001c07190b70552028408d4045808a3d6c0264049889215cc0248faa809715cc26490cd013a125c29c8049855e1ac40254013884203d2008c0110c7e044436f804f0a1615cc025866b092e004a008c0110006013c03580cf000e14c41e981170b4e07640488049032a082407040118006018c088806d075e0042036c1111c4601d42b040638b2a16e4798402f805e3b1201dc35d07163c8a019c03300dd006e00d8003017a013c72980030076042c005403b8006429c03892010296479415a88891d963acc01d817102fe0bc4752808c8077479484d920103a6014401d806d022e03dc07e814509e61b340314071800606a2037c06f00db01b403840379e0a000c01b40019fde000202bc057000101c6823800080df0414000406d83ee0002035c3df000101a61ea800080cb03fc0004035806a0002017c02f000100ce0198000808f011c000405583d6023a004c00900a9018e093822680c3437c3ff405f82ca0622015c1110055017601c81fe80b743b48d540598122001a02bc04700d5014e02780d480a300e40c6404d80720602024c03902f1011601c80ea807f00e40bb40078006001a01ec615001500e61508009000202440034019822200da00bc04f002e065400480188023004405b403780220122012c011004900b600880448057004402b4027802217a2005c0110015008e0088786803f004471b401d8022194200bc01102990056008823c800f004408040038006001c849801a800f00440018869009e4214003826f1d261c1400e8393002e009c0088015002e09bc0018e51024221a41078e53213648043ec804f210a0004003851b003e34bc69b801107fa1b34011809518f231c488d84f304f1008e0088cc5199a01c4626401f802e09bc0018e530fb2013c842800103c635546358d7300e235e200ac011002e001c00e8393009e09bc3829085000621a47498e530fb2033c000850d002a007c0f18e1b1c3a37cc0388ca6803f00446d68db31b1e01c463e401784de353c003851b210a000400e83bb1ad63bbc7768615003e005c6b7401f8022078c69a40038006)) (q (ReplayFast.packedGroup 4 0x25c002800701220022002c00d000a0094023808902ae014c0ae805100160022002c0010009003600080fc801300240db400580560012005c0010016044400791950fea0702005c07700310026067801a8003394c0018001000e02440db4001806a004c0238eb1005e0034001800700a600041d184490012007428587771d960224045802302c617fc1fa84c30982002c0fe803b2091002e04281d5007e010c0ee4009809e0034001800a80030004034804f00260034001803907260024012800d002611f40238ecb0eee02242888163015a0082000c04f00260034001803d005e0e741cf803100ae000422185bd1cca072c00b8015006e004200ac1af0029004649f894b0022258200bc065000600e4023800d003a1ddc76580ad034e007a009c00300d60e7c02b859f001a013c005401192be11c41d380d8801b00340678059002100360018017001a042c0308012802f005c0298117004e115407c402781f2013c006850b006a009c123804700721b7c85b80af005a014c08b80cf002201040198f2b1dfe14ac872843700ce074c028805d005203d42a28f5f139227543cd814509021cdc372404180a203d436f850b216e033c0088079000e00e4027800d048e15147af89d711361e6c0a8873d0ec6074c02a821712f6060c18a828d07ca) (ReplayFast.packedGroup 0 0x1804f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24138 : (runProg 6 (evenMask 217) (s24138,get4 s24138 0) p24138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h71 h80 h85 h98 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,Z5984,Z1034,Z1034⟩,⟨(R u37 Z1915 37),Z6976,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2839,Z7804,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5091,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6438 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2242,Z7239,Z2242,Z2242⟩,(R u57 Z2956 57)⟩,⟨⟨(R u80 Z602 80),Z5393,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1495 u85 85),Z6748,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u80 Z2465 80),(R (R Z7492 u21 21) u85 85),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3263⟩,⟨⟨(R u80 Z819 80),Z5633,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1646 80),(R Z6856 u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2663,Z7637,Z2663,Z2663⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4269,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7007,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2869⟩,⟨⟨(R u1 Z411 1),Z5174,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,Z6498,Z1356,Z1356⟩,⟨(R u101 Z2320 101),Z7283,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z5416,Z671,Z671⟩,⟨Z1513,Z6768,Z1513,Z1513⟩,⟨Z2554,Z7531,Z2554,Z2554⟩,(R u128 Z3313 128)⟩,⟨⟨Z908,Z5736,Z908,Z908⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6876,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2688,(R Z7668 u108 108),Z2688,Z2688⟩,Z3649⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4939,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1146 u85 85),Z6088,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2136,Z7027,Z2136,Z2136⟩,Z2898⟩,⟨⟨Z491,Z5322,Z491,Z491⟩,⟨(R u91 Z1388 91),(R Z6602 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z7330 u21 21) u85 85),Z2361,Z2361⟩,(R u121 Z3142 121)⟩,⟨⟨Z703,Z5473,Z703,Z703⟩,⟨Z1546,Z6803,Z1546,Z1546⟩,⟨Z2589,(R (R Z7579 u21 21) u85 85),Z2589,Z2589⟩,Z3376⟩,⟨⟨Z935,Z5792,Z935,Z935⟩,⟨Z1825,(R (R Z6919 u21 21) u85 85),Z1825,Z1825⟩,⟨(R Z2748 u85 85),Z7699,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3743⟩⟩,⟨⟨⟨Z176,Z5031,Z176,Z176⟩,⟨(R u8 Z1217 8),Z6356,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2221 u108 108),(R (R Z7218 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z544 91),Z5361,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z6692,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z7365,Z2403,Z2403⟩,(R u128 Z3199 128)⟩,⟨⟨(R u80 Z754 80),Z5503,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),Z6824,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R (R Z7608 u21 21) u85 85),Z2646,Z2646⟩,Z3441⟩,⟨⟨Z1005,Z5853,Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R Z6952 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2800 u102 102),(R Z7777 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1039,Z5998,Z1039,Z1039⟩,⟨(R u37 Z1969 37),Z6980,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7809,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z5115,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6459,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2249,Z7259,Z2249,Z2249⟩,(R u121 Z2976 121)⟩,⟨⟨Z618,Z5399,Z618,Z618⟩,⟨Z1501,Z6753,Z1501,Z1501⟩,⟨(R u80 Z2476 80),(R (R Z7496 u21 21) u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u80 Z826 80),Z5648,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u128 Z1650 128),Z6860,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2667,Z7654,Z2667,Z2667⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z6054,Z1134,Z1134⟩,⟨(R u121 Z2093 121),Z7012,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2878⟩,⟨⟨(R u65 Z443 65),Z5206,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1365 27),Z6512,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2333,Z7288,Z2333,Z2333⟩,(R Z3074 u64 64)⟩,⟨⟨Z679,Z5431,Z679,Z679⟩,⟨Z1517,Z6773,Z1517,Z1517⟩,⟨(R u98 Z2573 98),Z7541,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3317⟩,⟨⟨Z916,Z5764,Z916,Z916⟩,⟨Z1786,Z6901,Z1786,Z1786⟩,⟨Z2699,Z7673,Z2699,Z2699⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4948,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1182 71),Z6094,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2160 98),Z7032,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u128 Z2902 128)⟩,⟨⟨Z501,Z5333,Z501,Z501⟩,⟨(R u91 Z1392 91),Z6612,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2376 u102 102),(R Z7336 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z709 80),Z5481,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1550,(R (R Z6809 u21 21) u85 85),Z1550,Z1550⟩,⟨Z2604,(R (R Z7583 u21 21) u85 85),Z2604,Z2604⟩,Z3395⟩,⟨⟨(R u91 Z970 91),Z5818,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1835,Z6924,Z1835,Z1835⟩,⟨Z2760,Z7703,Z2760,Z2760⟩,Z3749⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5039,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1231,(R (R Z6404 u21 21) u85 85),Z1231,Z1231⟩,⟨Z2227,(R (R Z7222 u21 21) u85 85),Z2227,Z2227⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z557 91),Z5371,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z6717,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2430 u103 103),Z7371,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3204⟩,⟨⟨(R u80 Z760 80),Z5568,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1597 91),Z6830,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,(R (R (R Z7613 u21 21) u85 85) u108 108),Z2651,Z2651⟩,Z3449⟩,⟨⟨Z1019,Z5864,Z1019,Z1019⟩,⟨(R u37 Z1879 37),(R (R Z6960 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2805 u102 102),Z7784,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,Z6010,Z1106,Z1106⟩,⟨(R u8 Z2020 8),Z6988,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2857 u103 103),(R Z7820 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u8 Z365 8),Z5136,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1330,Z6463,Z1330,Z1330⟩,⟨(R u37 Z2291 37),(R Z7265 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z645,Z5404,Z645,Z645⟩,⟨Z1505,Z6758,Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z7501,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u65 Z859 65),Z5668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6865 u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2673,Z7658,Z2673,Z2673⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4605,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,Z6070,Z1138,Z1138⟩,⟨(R u121 Z2106 121),(R Z7017 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2889⟩,⟨⟨Z475,Z5288,Z475,Z475⟩,⟨(R u91 Z1379 91),Z6571,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2350,(R (R Z7320 u21 21) u85 85),Z2350,Z2350⟩,(R Z3102 u108 108)⟩,⟨⟨Z689,Z5441,Z689,Z689⟩,⟨Z1525,Z6777,Z1525,Z1525⟩,⟨(R u98 Z2579 98),(R (R Z7569 u21 21) u85 85),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3341⟩,⟨⟨Z924,Z5775,Z924,Z924⟩,⟨(R (R Z1812 u97 97) u103 103),Z6908,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u37 Z2708 37),Z7678,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1196 u85 85),Z6188,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2166 u108 108),Z7179,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2908⟩,⟨⟨Z508,Z5349,Z508,Z508⟩,⟨(R u27 Z1398 27),Z6618,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),Z7340,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u80 Z713 80),Z5489,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1559 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2626,(R (R Z7599 u21 21) u85 85),Z2626,Z2626⟩,Z3415⟩,⟨⟨(R u91 Z979 91),Z5824,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1845 98),Z6928,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2776,Z7728,Z2776,Z2776⟩,Z3756⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5075,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1242,(R (R Z6418 u21 21) u85 85),Z1242,Z1242⟩,⟨Z2231,Z7229,Z2231,Z2231⟩,(R u121 Z2944 121)⟩,⟨⟨Z580,Z5378,Z580,Z580⟩,⟨(R u91 Z1430 91),Z6722,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z7375,Z2435,Z2435⟩,Z3231⟩,⟨⟨(R u80 Z804 80),Z5601,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6835,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2655,(R (R Z7618 u21 21) u85 85),Z2655,Z2655⟩,Z3493⟩,⟨⟨Z1026,Z5966,Z1026,Z1026⟩,⟨(R u37 Z1888 37),(R (R Z6965 u21 21) u85 85),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2811,Z7789,Z2811,Z2811⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4175,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z6021,Z1110,Z1110⟩,⟨(R u8 Z2031 8),Z7003,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2862,Z7834,Z2862,Z2862⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z5152,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1347,Z6472,Z1347,Z1347⟩,⟨(R u101 Z2311 101),Z7269,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z666 u69 69),Z5409,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1509,Z6762,Z1509,Z1509⟩,⟨(R Z2537 u97 97),Z7506,(R Z2537 u97 97),(R Z2537 u97 97)⟩,(R u128 Z3309 128)⟩,⟨⟨Z885,Z5721,Z885,Z885⟩,⟨(R u98 Z1758 98),Z6871,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2679,Z7663,Z2679,Z2679⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4693,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),Z6078,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2118,Z7022,Z2118,Z2118⟩,(R u128 Z2894 128)⟩,⟨⟨Z484,Z5316,Z484,Z484⟩,⟨(R u91 Z1383 91),Z6580,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2354,(R (R (R Z7325 u21 21) u85 85) u108 108),Z2354,Z2354⟩,(R u57 Z3118 57)⟩,⟨⟨(R u80 Z699 80),Z5463,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1539,Z6797,Z1539,Z1539⟩,⟨(R u98 Z2584 98),(R (R Z7573 u21 21) u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3359⟩,⟨⟨Z931,Z5783,Z931,Z931⟩,⟨(R (R Z1817 u97 97) u103 103),Z6912,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u101 Z2732 101),Z7683,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3703⟩⟩,⟨⟨⟨Z141,Z5022,Z141,Z141⟩,⟨(R u8 Z1207 8),Z6250,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2211,Z7209,Z2211,Z2211⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z518 27),Z5354,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R Z6636 u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,Z7349,Z2389,Z2389⟩,Z3194⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z5494,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨(R u27 Z1572 27),Z6820,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2641,(R (R Z7603 u21 21) u85 85),Z2641,Z2641⟩,Z3432⟩,⟨⟨Z989,Z5831,Z989,Z989⟩,⟨Z1854,Z6947,Z1854,Z1854⟩,⟨Z2786,Z7772,Z2786,Z2786⟩,Z3799⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5085,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1252 u72 72),(R (R Z6428 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2236,Z7233,Z2236,Z2236⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z590 u16 16),Z5387,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1470,Z6726,Z1470,Z1470⟩,⟨Z2446,Z7388,Z2446,Z2446⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z810 80),Z5625,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u128 Z1641 128),Z6850,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2659,(R (R Z7623 u21 21) u85 85),Z2659,Z2659⟩,Z3564⟩,⟨⟨Z1030,(R (R Z5980 u21 21) u85 85),Z1030,Z1030⟩,⟨(R u37 Z1908 37),(R (R Z6969 u21 21) u85 85),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2829,(R Z7798 u108 108),Z2829,Z2829⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,Z5986,Z1035,Z1035⟩,⟨(R u37 Z1959 37),Z6977,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,Z7805,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5094,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6442 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2243,Z7242,Z2243,Z2243⟩,(R u121 Z2973 121)⟩,⟨⟨(R u80 Z603 80),Z5394,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1496,Z6750,Z1496,Z1496⟩,⟨(R u128 Z2469 128),(R (R Z7493 u21 21) u85 85),(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u80 Z822 80),Z5635,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u128 Z1647 128),Z6857,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2664,Z7640,Z2664,Z2664⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,Z6048,Z1115,Z1115⟩,⟨(R (R Z2062 u72 72) u103 103),(R Z7009 u108 108),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,Z2871⟩,⟨⟨(R u65 Z434 65),Z5183,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z6500,Z1357,Z1357⟩,⟨(R u101 Z2322 101),Z7284,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z676,Z5417,Z676,Z676⟩,⟨Z1514,Z6770,Z1514,Z1514⟩,⟨Z2568,Z7536,Z2568,Z2568⟩,(R u128 Z3314 128)⟩,⟨⟨Z909,Z5743,Z909,Z909⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6878,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2692,(R Z7669 u108 108),Z2692,Z2692⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4943,Z88,Z88⟩,⟨Z1147,Z6090,Z1147,Z1147⟩,⟨(R u98 Z2148 98),Z7028,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u128 Z2899 128)⟩,⟨⟨Z492,Z5323,Z492,Z492⟩,⟨(R u91 Z1389 91),(R Z6604 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,Z7332,Z2362,Z2362⟩,(R u121 Z3143 121)⟩,⟨⟨Z706,Z5474,Z706,Z706⟩,⟨Z1547,Z6804,Z1547,Z1547⟩,⟨Z2594,(R (R Z7580 u21 21) u85 85),Z2594,Z2594⟩,Z3378⟩,⟨⟨(R u27 Z941 27),Z5793,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1826,Z6920,Z1826,Z1826⟩,⟨Z2753,Z7700,Z2753,Z2753⟩,Z3745⟩⟩,⟨⟨⟨Z181,Z5032,Z181,Z181⟩,⟨(R u8 Z1218 8),Z6370,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2222,(R (R Z7219 u21 21) u85 85),Z2222,Z2222⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z548 91),Z5362,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z6704,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7367,Z2404,Z2404⟩,(R u128 Z3200 128)⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5546,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u91 Z1591 91),Z6825,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,(R (R Z7609 u21 21) u85 85),Z2647,Z2647⟩,Z3443⟩,⟨⟨Z1008,Z5854,Z1008,Z1008⟩,⟨(R u37 Z1873 37),Z6954,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2802 u102 102),(R Z7779 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1040,Z6000,Z1040,Z1040⟩,⟨(R u37 Z1970 37),Z6983,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u103 103),Z7810,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5116,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1307,Z6460,Z1307,Z1307⟩,⟨Z2276,Z7260,Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨Z628,Z5400,Z628,Z628⟩,⟨Z1502,Z6755,Z1502,Z1502⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z7497 u21 21) u85 85),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 Z3301 128)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5656,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6861,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2668,Z7655,Z2668,Z2668⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4307,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,Z6056,Z1135,Z1135⟩,⟨(R u121 Z2096 121),Z7013,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2886⟩,⟨⟨(R u65 Z450 65),Z5214,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1372 27),Z6526,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2339,Z7308,Z2339,Z2339⟩,(R Z3075 u64 64)⟩,⟨⟨Z680,Z5432,Z680,Z680⟩,⟨Z1518,Z6774,Z1518,Z1518⟩,⟨Z2574,Z7543,Z2574,Z2574⟩,Z3321⟩,⟨⟨Z920,Z5765,Z920,Z920⟩,⟨Z1787,(R (R Z6904 u21 21) u85 85),Z1787,Z1787⟩,⟨Z2700,Z7674,Z2700,Z2700⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4957,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1184 71),Z6095,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u98 Z2161 98),Z7034,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u128 Z2903 128)⟩,⟨⟨Z504,Z5340,Z504,Z504⟩,⟨(R u91 Z1393 91),Z6613,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u102 102),Z7337,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3158⟩,⟨⟨(R u80 Z710 80),Z5484,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1552,(R (R Z6810 u21 21) u85 85),Z1552,Z1552⟩,⟨Z2613,(R (R Z7585 u21 21) u85 85),Z2613,Z2613⟩,Z3397⟩,⟨⟨(R u91 Z971 91),Z5819,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1836,(R Z6925 u108 108),Z1836,Z1836⟩,⟨Z2771,(R Z7716 u108 108),Z2771,Z2771⟩,Z3750⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5047,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1234,(R (R Z6406 u21 21) u85 85),Z1234,Z1234⟩,⟨Z2228,(R (R Z7223 u21 21) u85 85),Z2228,Z2228⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z558 91),Z5372,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),(R (R Z6718 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2432 u103 103),Z7372,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3209⟩,⟨⟨(R u71 Z765 71),Z5587,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1598 91),(R Z6832 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2652,(R (R (R Z7614 u21 21) u85 85) u108 108),Z2652,Z2652⟩,Z3460⟩,⟨⟨Z1021,Z5954,Z1021,Z1021⟩,⟨(R u37 Z1880 37),(R (R Z6962 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7785,Z2806,Z2806⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z6012,Z1107,Z1107⟩,⟨(R u8 Z2026 8),Z6990,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R Z2858 u103 103),(R Z7823 u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u8 Z366 8),Z5141,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1331,Z6464,Z1331,Z1331⟩,⟨(R u101 Z2304 101),Z7266,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z647,Z5405,Z647,Z647⟩,⟨Z1506,Z6759,Z1506,Z1506⟩,⟨(R u121 Z2525 121),Z7503,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u65 Z866 65),Z5691,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1752 98),(R Z6866 u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2674,(R Z7660 u108 108),Z2674,Z2674⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z6072,Z1139,Z1139⟩,⟨(R u121 Z2109 121),(R Z7018 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u128 Z2890 128)⟩,⟨⟨Z480,Z5303,Z480,Z480⟩,⟨(R u91 Z1380 91),Z6572,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2351,(R (R Z7321 u21 21) u85 85),Z2351,Z2351⟩,(R u57 Z3106 57)⟩,⟨⟨Z690,Z5443,Z690,Z690⟩,⟨Z1526,(R (R Z6793 u21 21) u85 85),Z1526,Z1526⟩,⟨Z2580,(R (R Z7570 u21 21) u85 85),Z2580,Z2580⟩,Z3351⟩,⟨⟨Z925,Z5776,Z925,Z925⟩,⟨(R (R Z1813 u97 97) u103 103),Z6909,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u37 Z2712 37),Z7679,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1201,Z6204,Z1201,Z1201⟩,⟨Z2170,Z7180,Z2170,Z2170⟩,(R u57 Z2929 57)⟩,⟨⟨Z509,Z5350,Z509,Z509⟩,⟨(R u27 Z1399 27),Z6620,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z7341,Z2382,Z2382⟩,(R u128 Z3188 128)⟩,⟨⟨Z714,Z5490,Z714,Z714⟩,⟨(R u27 Z1560 27),(R (R Z6814 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R (R Z7600 u21 21) u85 85),Z2630,Z2630⟩,Z3417⟩,⟨⟨(R u91 Z980 91),Z5828,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1847 98),Z6929,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2777,(R Z7769 u108 108),Z2777,Z2777⟩,Z3757⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5076,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1248 u72 72),(R (R Z6420 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2233,Z7230,Z2233,Z2233⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z586 u16 16),Z5379,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1446,Z6723,Z1446,Z1446⟩,⟨Z2436,(R Z7377 u108 108),Z2436,Z2436⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 Z806 80),Z5606,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6837,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2656,(R (R Z7619 u21 21) u85 85),Z2656,Z2656⟩,Z3496⟩,⟨⟨Z1027,Z5974,Z1027,Z1027⟩,⟨(R u101 Z1901 101),(R (R Z6966 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2817,Z7791,Z2817,Z2817⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4237,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,Z6022,Z1111,Z1111⟩,⟨Z2032,Z7004,Z2032,Z2032⟩,⟨Z2863,Z7837,Z2863,Z2863⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z5167,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1350,Z6480,Z1350,Z1350⟩,⟨(R u101 Z2313 101),Z7270,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z668 u69 69),Z5411,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,Z6765,Z1510,Z1510⟩,⟨Z2541,Z7507,Z2541,Z2541⟩,(R u128 Z3310 128)⟩,⟨⟨Z887,Z5727,Z887,Z887⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6872,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2680,Z7664,Z2680,Z2680⟩,Z3644⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4906,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1143 u85 85),Z6082,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2124,Z7023,Z2124,Z2124⟩,Z2895⟩,⟨⟨Z485,Z5319,Z485,Z485⟩,⟨(R u91 Z1384 91),Z6590,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2355,(R (R Z7326 u21 21) u85 85),Z2355,Z2355⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 Z700 80),Z5466,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1543,Z6798,Z1543,Z1543⟩,⟨Z2585,(R (R Z7574 u21 21) u85 85),Z2585,Z2585⟩,Z3372⟩,⟨⟨Z932,Z5784,Z932,Z932⟩,⟨Z1818,Z6913,Z1818,Z1818⟩,⟨(R u101 Z2734 101),Z7685,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3727⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5025,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1209 8),Z6262,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2217 u108 108),Z7213,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z522 27),Z5355,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),(R Z6644 u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,Z7362,Z2392,Z2392⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z751 80),Z5495,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),Z6821,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,(R (R (R Z7605 u21 21) u85 85) u108 108),Z2642,Z2642⟩,Z3433⟩,⟨⟨Z1001,Z5832,Z1001,Z1001⟩,⟨(R u98 Z1856 98),Z6948,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2788,Z7773,Z2788,Z2788⟩,Z3810⟩⟩,⟨⟨⟨Z272,Z5086,Z272,Z272⟩,⟨(R Z1253 u72 72),(R (R Z6430 u21 21) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2239,Z7234,Z2239,Z2239⟩,(R u57 Z2950 57)⟩,⟨⟨(R u80 Z592 80),Z5390,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1476,Z6727,Z1476,Z1476⟩,⟨(R (R Z2458 u16 16) u64 64),Z7389,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u80 Z813 80),Z5627,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6851,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2660,(R (R Z7624 u21 21) u85 85),Z2660,Z2660⟩,Z3566⟩,⟨⟨Z1031,Z5981,Z1031,Z1031⟩,⟨(R u37 Z1909 37),Z6973,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2830,(R Z7799 u108 108),Z2830,Z2830⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,Z5994,Z1037,Z1037⟩,⟨(R u37 Z1960 37),Z6978,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,Z7806,Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5101,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6444 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2244,Z7244,Z2244,Z2244⟩,(R u121 Z2974 121)⟩,⟨⟨(R u80 Z608 80),Z5397,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1499 u85 85),(R (R Z6751 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R (R Z7494 u21 21) u85 85) u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5636,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6858,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2665,Z7652,Z2665,Z2665⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4301,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R Z6050 u21 21) u85 85),Z1132,Z1132⟩,⟨(R u57 Z2076 57),Z7010,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2872⟩,⟨⟨(R u65 Z437 65),Z5188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1358,(R Z6506 u108 108),Z1358,Z1358⟩,⟨Z2325,Z7285,Z2325,Z2325⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z677,Z5424,Z677,Z677⟩,⟨Z1515,Z6771,Z1515,Z1515⟩,⟨(R u98 Z2570 98),(R Z7539 u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,(R u128 Z3315 128)⟩,⟨⟨Z910,Z5761,Z910,Z910⟩,⟨Z1765,Z6879,Z1765,Z1765⟩,⟨Z2693,(R Z7670 u108 108),Z2693,Z2693⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4944,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6092,Z1148,Z1148⟩,⟨Z2150,Z7029,Z2150,Z2150⟩,(R u128 Z2900 128)⟩,⟨⟨Z495,Z5324,Z495,Z495⟩,⟨(R u91 Z1390 91),Z6606,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z7334,Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨Z707,Z5477,Z707,Z707⟩,⟨Z1548,(R (R Z6806 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2600,(R (R (R Z7581 u21 21) u85 85) u108 108),Z2600,Z2600⟩,Z3380⟩,⟨⟨(R u91 Z964 91),Z5799,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1827,Z6921,Z1827,Z1827⟩,⟨Z2755,Z7701,Z2755,Z2755⟩,Z3746⟩⟩,⟨⟨⟨Z187,Z5033,Z187,Z187⟩,⟨Z1223,Z6396,Z1223,Z1223⟩,⟨Z2224,(R (R (R Z7220 u21 21) u85 85) u108 108),Z2224,Z2224⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z550 91),Z5366,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z6714,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7368,Z2415,Z2415⟩,Z3201⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5559,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u91 Z1592 91),Z6826,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2648,(R (R Z7610 u21 21) u85 85),Z2648,Z2648⟩,Z3445⟩,⟨⟨Z1016,Z5857,Z1016,Z1016⟩,⟨(R u37 Z1875 37),Z6957,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2803 u102 102),Z7782,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1041,(R Z6002 u108 108),Z1041,Z1041⟩,⟨(R u37 Z1972 37),(R Z6985 u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u103 103),Z7813,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5125,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1324,Z6461,Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z7262,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z640,Z5401,Z640,Z640⟩,⟨Z1503,Z6756,Z1503,Z1503⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7498 u21 21) u85 85),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5661,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6863 u108 108),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2670,Z7656,Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4537,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1136,Z6066,Z1136,Z1136⟩,⟨(R u121 Z2100 121),Z7014,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z2887 128)⟩,⟨⟨Z455,Z5215,Z455,Z455⟩,⟨(R u27 Z1377 27),Z6569,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,Z7312,Z2345,Z2345⟩,(R Z3077 u64 64)⟩,⟨⟨Z681,Z5436,Z681,Z681⟩,⟨Z1519,Z6775,Z1519,Z1519⟩,⟨(R u98 Z2577 98),Z7544,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3326⟩,⟨⟨Z921,Z5770,Z921,Z921⟩,⟨Z1788,Z6905,Z1788,Z1788⟩,⟨(R u37 Z2703 37),Z7675,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4958,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u71 Z1193 71),Z6096,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2162,Z7176,Z2162,Z2162⟩,Z2904⟩,⟨⟨Z506,Z5341,Z506,Z506⟩,⟨(R u27 Z1395 27),Z6614,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u102 102),Z7338,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3178⟩,⟨⟨(R u80 Z711 80),Z5487,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1554 27),(R (R (R Z6811 u21 21) u85 85) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2621,(R (R Z7597 u21 21) u85 85),Z2621,Z2621⟩,Z3412⟩,⟨⟨(R u91 Z973 91),Z5820,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1837,Z6926,Z1837,Z1837⟩,⟨Z2774,Z7719,Z2774,Z2774⟩,Z3752⟩⟩,⟨⟨⟨Z191,Z5048,Z191,Z191⟩,⟨Z1238,(R (R Z6414 u21 21) u85 85),Z1238,Z1238⟩,⟨Z2229,(R (R Z7224 u21 21) u85 85),Z2229,Z2229⟩,(R u121 Z2942 121)⟩,⟨⟨Z560,Z5376,Z560,Z560⟩,⟨(R u91 Z1428 91),Z6719,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2433 u103 103),Z7373,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3211⟩,⟨⟨(R u71 Z768 71),Z5591,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1606,Z6833,Z1606,Z1606⟩,⟨Z2653,(R (R (R Z7615 u21 21) u85 85) u108 108),Z2653,Z2653⟩,Z3489⟩,⟨⟨Z1022,Z5956,Z1022,Z1022⟩,⟨(R u37 Z1881 37),(R (R Z6963 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2807,Z7787,Z2807,Z2807⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z6014,Z1108,Z1108⟩,⟨(R u8 Z2029 8),Z7001,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2859,(R Z7824 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z369 8),Z5146,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1344,(R Z6465 u108 108),Z1344,Z1344⟩,⟨(R u101 Z2307 101),Z7267,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z648,Z5407,Z648,Z648⟩,⟨Z1507,Z6760,Z1507,Z1507⟩,⟨(R u121 Z2529 121),Z7504,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 Z3307 128)⟩,⟨⟨(R Z878 u85 85),Z5712,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1753 98),(R Z6867 u108 108),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2676,Z7661,Z2676,Z2676⟩,Z3618⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4635,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1140,(R Z6074 u108 108),Z1140,Z1140⟩,⟨(R Z2112 u97 97),(R Z7019 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2892⟩,⟨⟨Z481,Z5314,Z481,Z481⟩,⟨(R u91 Z1381 91),(R Z6576 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2352,(R (R Z7323 u21 21) u85 85),Z2352,Z2352⟩,(R u57 Z3111 57)⟩,⟨⟨Z691,Z5452,Z691,Z691⟩,⟨Z1537,Z6794,Z1537,Z1537⟩,⟨(R u98 Z2581 98),(R (R (R Z7571 u21 21) u85 85) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3352⟩,⟨⟨Z927,Z5779,Z927,Z927⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6910 u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u37 Z2714 37),Z7680,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4965,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1204 8),Z6210,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2175,Z7182,Z2175,Z2175⟩,(R u121 Z2930 121)⟩,⟨⟨Z510,Z5351,Z510,Z510⟩,⟨(R u27 Z1400 27),Z6622,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z7344,Z2385,Z2385⟩,Z3192⟩,⟨⟨Z722,Z5491,Z722,Z722⟩,⟨(R u27 Z1566 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,(R (R Z7601 u21 21) u85 85),Z2632,Z2632⟩,Z3418⟩,⟨⟨(R u91 Z982 91),Z5829,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1848 98),Z6930,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2778,Z7770,Z2778,Z2778⟩,Z3758⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5077,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1250 u72 72),(R (R (R Z6424 u21 21) u85 85) u108 108),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2234,(R Z7231 u108 108),Z2234,Z2234⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z588 u16 16),Z5382,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1447,(R Z6724 u108 108),Z1447,Z1447⟩,⟨Z2437,Z7383,Z2437,Z2437⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z807 80),Z5612,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6848,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2657,(R (R Z7620 u21 21) u85 85),Z2657,Z2657⟩,Z3546⟩,⟨⟨Z1028,Z5976,Z1028,Z1028⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z6967 u21 21) u85 85),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2821,Z7794,Z2821,Z2821⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4265,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z6023,Z1112,Z1112⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7005,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2865,Z7843,Z2865,Z2865⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z5168,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1354,Z6484,Z1354,Z1354⟩,⟨(R u101 Z2316 101),(R Z7276 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),Z5412,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,(R (R Z6766 u21 21) u85 85),Z1511,Z1511⟩,⟨Z2542,Z7509,Z2542,Z2542⟩,(R u128 Z3311 128)⟩,⟨⟨Z904,Z5728,Z904,Z904⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6874,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2684,Z7665,Z2684,Z2684⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4917,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u85 85),Z6084,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2129,Z7024,Z2129,Z2129⟩,(R u128 Z2896 128)⟩,⟨⟨Z488,Z5320,Z488,Z488⟩,⟨(R u91 Z1385 91),Z6592,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,(R (R Z7327 u21 21) u85 85),Z2356,Z2356⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z701 80),Z5468,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1544,(R Z6799 u108 108),Z1544,Z1544⟩,⟨(R u98 Z2586 98),(R (R Z7575 u21 21) u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3373⟩,⟨⟨Z933,Z5789,Z933,Z933⟩,⟨Z1823,Z6914,Z1823,Z1823⟩,⟨(R u101 Z2738 101),Z7697,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3729⟩⟩,⟨⟨⟨Z165,Z5026,Z165,Z165⟩,⟨(R u8 Z1213 8),Z6264,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2219 u108 108),(R (R Z7215 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z531 27),Z5356,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z6680,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,(R Z7363 u108 108),Z2394,Z2394⟩,(R u128 Z3197 128)⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5496,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u91 Z1585 91),(R Z6822 u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,(R (R Z7606 u21 21) u85 85),Z2644,Z2644⟩,Z3437⟩,⟨⟨Z1002,Z5833,Z1002,Z1002⟩,⟨(R u98 Z1857 98),Z6950,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2792,Z7774,Z2792,Z2792⟩,Z3811⟩⟩,⟨⟨⟨Z290,Z5089,Z290,Z290⟩,⟨Z1254,(R (R Z6432 u21 21) u85 85),Z1254,Z1254⟩,⟨Z2240,Z7235,Z2240,Z2240⟩,(R u57 Z2953 57)⟩,⟨⟨Z593,Z5391,Z593,Z593⟩,⟨Z1483,Z6728,Z1483,Z1483⟩,⟨Z2463,(R (R Z7489 u21 21) u85 85),Z2463,Z2463⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 Z815 80),Z5628,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1644 80),Z6853,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2661,(R (R Z7625 u21 21) u85 85),Z2661,Z2661⟩,Z3569⟩,⟨⟨Z1032,Z5982,Z1032,Z1032⟩,⟨(R u37 Z1913 37),Z6974,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2831,(R Z7801 u108 108),Z2831,Z2831⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,Z5996,Z1038,Z1038⟩,⟨(R u37 Z1961 37),Z6979,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,Z7808,Z2847,Z2847⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5108,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6457,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2245,Z7257,Z2245,Z2245⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z615 u108 108),Z5398,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1500,Z6752,Z1500,Z1500⟩,⟨(R u128 Z2475 128),(R (R Z7495 u21 21) u85 85),(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5643,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u80 Z1649 80),Z6859,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2666,(R Z7653 u108 108),Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4303,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z6052 u21 21) u85 85),Z1133,Z1133⟩,⟨Z2086,Z7011,Z2086,Z2086⟩,Z2875⟩,⟨⟨(R u65 Z441 65),Z5195,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1363 27),Z6510,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2329,Z7287,Z2329,Z2329⟩,Z3072⟩,⟨⟨Z678,Z5430,Z678,Z678⟩,⟨Z1516,(R Z6772 u108 108),Z1516,Z1516⟩,⟨Z2571,Z7540,Z2571,Z2571⟩,(R u128 Z3316 128)⟩,⟨⟨Z913,Z5763,Z913,Z913⟩,⟨Z1773,Z6881,Z1773,Z1773⟩,⟨Z2695,(R Z7671 u108 108),Z2695,Z2695⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1180 71),Z6093,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2152 98),Z7031,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2901⟩,⟨⟨Z499,Z5326,Z499,Z499⟩,⟨(R u91 Z1391 91),Z6610,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,Z7335,Z2374,Z2374⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z708 80),Z5478,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1549,(R (R Z6807 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2601,(R (R Z7582 u21 21) u85 85),Z2601,Z2601⟩,Z3394⟩,⟨⟨(R u91 Z967 91),Z5807,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1828,Z6923,Z1828,Z1828⟩,⟨Z2757,Z7702,Z2757,Z2757⟩,Z3747⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5037,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1228,(R (R Z6402 u21 21) u85 85),Z1228,Z1228⟩,⟨Z2226,(R (R Z7221 u21 21) u85 85),Z2226,Z2226⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),Z5370,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z6715,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,(R Z7370 u108 108),Z2421,Z2421⟩,Z3203⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5562,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u91 Z1596 91),Z6827,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,(R (R (R Z7612 u21 21) u85 85) u108 108),Z2649,Z2649⟩,Z3446⟩,⟨⟨Z1018,Z5863,Z1018,Z1018⟩,⟨(R u37 Z1876 37),(R (R Z6959 u21 21) u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2804 u102 102),Z7783,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z6006,Z1095,Z1095⟩,⟨Z2011,Z6986,Z2011,Z2011⟩,⟨(R Z2856 u103 103),Z7815,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5127,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1329,Z6462,Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z7263,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z643,Z5403,Z643,Z643⟩,⟨Z1504,(R Z6757 u108 108),Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5667,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6864 u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2672,Z7657,Z2672,Z2672⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z6068,Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R Z7016 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2888⟩,⟨⟨Z459,Z5221,Z459,Z459⟩,⟨(R u91 Z1378 91),Z6570,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z7314,Z2348,Z2348⟩,(R u128 Z3096 128)⟩,⟨⟨Z688,Z5439,Z688,Z688⟩,⟨Z1524,Z6776,Z1524,Z1524⟩,⟨Z2578,(R (R Z7567 u21 21) u85 85),Z2578,Z2578⟩,Z3337⟩,⟨⟨Z922,Z5774,Z922,Z922⟩,⟨Z1799,Z6906,Z1799,Z1799⟩,⟨(R u37 Z2706 37),Z7676,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1194 71),(R (R Z6182 u21 21) u85 85),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u98 Z2163 98),Z7177,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u128 Z2905 128)⟩,⟨⟨Z507,Z5345,Z507,Z507⟩,⟨(R u27 Z1397 27),Z6616,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),Z7339,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z712 80),Z5488,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1558 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2623,(R (R (R Z7598 u21 21) u85 85) u108 108),Z2623,Z2623⟩,Z3413⟩,⟨⟨(R u91 Z977 91),Z5821,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1838,Z6927,Z1838,Z1838⟩,⟨Z2775,Z7720,Z2775,Z2775⟩,Z3754⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5073,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,(R (R Z6416 u21 21) u85 85),Z1240,Z1240⟩,⟨Z2230,(R (R Z7225 u21 21) u85 85),Z2230,Z2230⟩,(R u121 Z2943 121)⟩,⟨⟨Z565,Z5377,Z565,Z565⟩,⟨(R u91 Z1429 91),Z6720,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),Z7374,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3225⟩,⟨⟨(R u71 Z770 71),Z5596,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6834,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2654,(R (R (R Z7616 u21 21) u85 85) u108 108),Z2654,Z2654⟩,Z3491⟩,⟨⟨Z1025,Z5962,Z1025,Z1025⟩,⟨(R u37 Z1885 37),(R (R (R Z6964 u21 21) u85 85) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2808,Z7788,Z2808,Z2808⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z6016,Z1109,Z1109⟩,⟨(R u8 Z2030 8),(R Z7002 u108 108),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2860,Z7833,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z372 8),Z5149,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1345,(R Z6468 u108 108),Z1345,Z1345⟩,⟨(R u101 Z2310 101),Z7268,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z665 u69 69),Z5408,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1508,Z6761,Z1508,Z1508⟩,⟨(R u121 Z2532 121),(R Z7505 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 Z3308 128)⟩,⟨⟨Z883,Z5713,Z883,Z883⟩,⟨(R u98 Z1754 98),Z6869,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2677,Z7662,Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4659,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z6076 u108 108),Z1141,Z1141⟩,⟨Z2117,(R Z7020 u108 108),Z2117,Z2117⟩,(R u128 Z2893 128)⟩,⟨⟨Z482,Z5315,Z482,Z482⟩,⟨(R u91 Z1382 91),Z6578,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2353,(R (R Z7324 u21 21) u85 85),Z2353,Z2353⟩,(R u57 Z3112 57)⟩,⟨⟨(R u80 Z698 80),Z5462,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1538,Z6795,Z1538,Z1538⟩,⟨(R u98 Z2583 98),(R (R Z7572 u21 21) u85 85),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3353⟩,⟨⟨Z930,Z5780,Z930,Z930⟩,⟨(R Z1815 u97 97),Z6911,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2729 101),Z7682,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5021,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,Z6248,Z1206,Z1206⟩,⟨Z2188,Z7207,Z2188,Z2188⟩,(R u121 Z2931 121)⟩,⟨⟨Z511,Z5352,Z511,Z511⟩,⟨(R u27 Z1401 27),Z6624,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z7347,Z2388,Z2388⟩,Z3193⟩,⟨⟨Z724,Z5493,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z6816 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,(R (R Z7602 u21 21) u85 85),Z2639,Z2639⟩,Z3420⟩,⟨⟨Z985,Z5830,Z985,Z985⟩,⟨Z1850,(R (R Z6946 u21 21) u85 85),Z1850,Z1850⟩,⟨Z2779,Z7771,Z2779,Z2779⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z5081,Z247,Z247⟩,⟨(R Z1251 u72 72),(R (R Z6426 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2235,Z7232,Z2235,Z2235⟩,(R u57 Z2948 57)⟩,⟨⟨Z589,Z5383,Z589,Z589⟩,⟨(R Z1469 u21 21),Z6725,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2440,Z7384,Z2440,Z2440⟩,(R u128 Z3240 128)⟩,⟨⟨(R u80 Z809 80),Z5613,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1635 80),(R Z6849 u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2658,(R (R Z7621 u21 21) u85 85),Z2658,Z2658⟩,Z3547⟩,⟨⟨Z1029,(R (R Z5978 u21 21) u85 85),Z1029,Z1029⟩,⟨(R u37 Z1907 37),(R (R Z6968 u21 21) u85 85),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2827,(R Z7797 u108 108),Z2827,Z2827⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4267,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z6040,Z1113,Z1113⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7006,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2866,Z7849,Z2866,Z2866⟩⟩,⟨⟨Z406,Z5170,Z406,Z406⟩,⟨Z1355,Z6488,Z1355,Z1355⟩,⟨(R u101 Z2317 101),Z7279,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z670 u69 69),Z5415,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z6767,Z1512,Z1512⟩,⟨Z2552,Z7519,Z2552,Z2552⟩,(R u128 Z3312 128)⟩,⟨⟨Z906,Z5734,Z906,Z906⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6875,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2686,(R Z7667 u108 108),Z2686,Z2686⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4937,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1145 u85 85),Z6086,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2130,Z7025,Z2130,Z2130⟩,Z2897⟩,⟨⟨Z489,Z5321,Z489,Z489⟩,⟨(R u91 Z1387 91),Z6594,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R (R Z7329 u21 21) u85 85),Z2358,Z2358⟩,(R u121 Z3138 121)⟩,⟨⟨Z702,Z5469,Z702,Z702⟩,⟨Z1545,Z6801,Z1545,Z1545⟩,⟨(R u98 Z2587 98),(R (R Z7576 u21 21) u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3375⟩,⟨⟨Z934,Z5791,Z934,Z934⟩,⟨Z1824,Z6915,Z1824,Z1824⟩,⟨(R u101 Z2740 101),(R Z7698 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3742⟩⟩,⟨⟨⟨Z175,Z5029,Z175,Z175⟩,⟨(R u8 Z1215 8),(R (R Z6350 u21 21) u85 85),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2220 u108 108),(R (R Z7216 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z541 91),Z5360,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z6684,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z7364,Z2401,Z2401⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 Z753 80),Z5499,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),Z6823,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,(R (R Z7607 u21 21) u85 85),Z2645,Z2645⟩,Z3439⟩,⟨⟨Z1004,Z5843,Z1004,Z1004⟩,⟨(R u98 Z1860 98),Z6951,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2797,(R Z7776 u108 108),Z2797,Z2797⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5090,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6436 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2241,Z7236,Z2241,Z2241⟩,(R u57 Z2955 57)⟩,⟨⟨(R u80 Z596 80),Z5392,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1494 u85 85),Z6729,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u128 Z2464 128),(R (R Z7490 u21 21) u85 85),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u80 Z816 80),Z5632,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u128 Z1645 128),Z6854,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2662,(R (R Z7628 u21 21) u85 85),Z2662,Z2662⟩,Z3572⟩,⟨⟨Z1033,Z5983,Z1033,Z1033⟩,⟨(R u37 Z1914 37),(R Z6975 u108 108),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2836,Z7803,Z2836,Z2836⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24138 ok24138)
