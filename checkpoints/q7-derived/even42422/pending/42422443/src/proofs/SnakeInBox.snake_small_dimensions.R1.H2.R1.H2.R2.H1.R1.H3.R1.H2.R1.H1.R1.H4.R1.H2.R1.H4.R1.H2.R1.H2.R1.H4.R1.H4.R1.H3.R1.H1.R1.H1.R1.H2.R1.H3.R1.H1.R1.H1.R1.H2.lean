import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416009) (lf 8265006130714777223212) (lf 5436416009) (lf 5436416009)) (node (lf 16980484269) (lf 8707709967489032486944) (lf 16980484269) (lf 16980484269))) (node (node (lf 900812294652502148) (lf 12886040640) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 10200776728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 8191020976244990836744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756607032) (lf 103365904662576) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1253401) (lf 117660831105052) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 116560715481146) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 6936768482219049484300) (lf 68725987057693) (lf 68725987057693)) (lf 1148555359906676926)) (node (node (lf 88521357615255) (lf 1116987274916986924) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898730668) (lf 1116987273641295900) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397716005126304) (lf 8191093040436098662420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490077))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1144024265844047944) (lf 15503515811) (lf 15503515811)) (node (lf 1695883) (lf 8486529189186280128556) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 8117360116132747804708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171471) (lf 16912572540) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 15301640220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 8117414143935113560072) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780629) (lf 864777999202385950) (lf 10805780629) (lf 10805780629)) (node (lf 16711688377) (lf 126457259802696) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 9445723834631716569100) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002337)) (node (node (lf 8191075032088930599054) (lf 1135002772938129454) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 1144037459110920220) (lf 12953575583) (lf 12953575583)) (node (lf 134155788370084) (lf 140747421515796) (lf 134155788370084) (lf 134155788370084)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 1035945571368353878) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465167) (lf 9298185936127558189114) (lf 5436465167) (lf 5436465167)) (node (lf 1007733) (lf 9445795905419894161444) (lf 1007733) (lf 1007733))) (node (node (lf 945840594210685075) (lf 954846693215076376) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953460909) (lf 95668786282536) (lf 12953460909) (lf 12953460909)) (node (lf 15101239449) (lf 81373255860236) (lf 15101239449) (lf 15101239449)) (lf 141304224768221)) (node (node (lf 981886983751221386) (lf 783718703467708456) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738222026805) (lf 136354475212896) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 1163278) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 1116999922052169780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 8412490009113151242280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912811049) (lf 120956614574106) (lf 6912811049) (lf 6912811049)) (lf 3350935))) (node (node (node (lf 9740061028098481635332) (lf 10201686040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 1035953271707844708) (lf 59927477755949) (lf 59927477755949)) (node (lf 1513262256791076936) (lf 9298185957018279116896) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566565) (lf 1802332) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087049461892) (lf 92368305192988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675520925860) (lf 117659287601196) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241869907) (lf 8117288045344570212364) (lf 6241869907) (lf 6241869907)) (lf 9445872513900345000124)) (node (node (lf 51129505521677) (lf 1035935127954047016) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661785629) (lf 1144001175226662940) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 8191048004439824875540) (lf 123710025212065) (lf 123710025212065)) (lf 3162383)) (node (node (lf 124255955353763) (lf 1144016569262653498) (lf 124255955353763) (lf 124255955353763)) (node (lf 9445602264933595545776) (lf 9371846801737359360040) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 8117504225823265783834) (lf 16846282987) (lf 16846282987)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 954873085252239432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 7896107278036934131756) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 129753110380576) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 14228217940) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 1531274456545771540) (lf 87970057289736) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2056315) (lf 122057602613296) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 125357412614172) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 136351925076026) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 103363488743436) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841345)) (node (node (lf 88521357582479) (lf 1144021519279570988) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 1116994970222805020) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 122055723565076) (lf 15772475619) (lf 15772475619)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1026937272601968724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 9372062976718496792620) (lf 1794187) (lf 1794187)) (node (lf 17248936145) (lf 8117414159328276348964) (lf 17248936145) (lf 17248936145))) (node (node (lf 783713206178758790) (lf 107212584484888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 17046683676) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060220809366) (lf 129751499767816) (lf 122060220809366) (lf 122060220809366)) (node (lf 70926889607277) (lf 130856782774366) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 101715631349897) (lf 954870333990141982) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 123159530176596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 9445804899425009385484) (lf 140202833862815) (lf 140202833862815)) (lf 17249067233)) (node (node (lf 8191210140077751713934) (lf 864790093830291508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1117019159478976540) (lf 17114325179) (lf 17114325179)) (node (lf 909415) (lf 9445795896623801139220) (lf 909415) (lf 909415)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 1144031962425442390) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 9298185939426093072448) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 122057602613296) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950537) (lf 6051225687487578062860) (lf 16711950537) (lf 16711950537)) (lf 139105067049149)) (node (node (lf 33537319477275) (lf 864783496760524840) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 8117414147233648443406) (lf 70925010313297) (lf 70925010313297)) (lf 3547567)) (node (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 7084360464600666636328) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120770601) (lf 96767358402586) (lf 8120770601) (lf 8120770601)) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 10604339230) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 1144039659006836836) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 9372081021903331885156) (lf 15101206735) (lf 15101206735)) (node (lf 16980582645) (lf 2097280) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 95666840125468) (lf 5838675991) (lf 5838675991)) (node (lf 516153) (lf 136350985551916) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 6936714439023520940044) (lf 14832853203) (lf 14832853203)) (lf 70927023726687)) (node (node (lf 51131384569877) (lf 1144006673658003496) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 1026913080728420380) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490641) (lf 6936696429023057936404) (lf 141302345490641) (lf 141302345490641)) (lf 3293455)) (node (node (lf 55528894308389) (lf 954868683447631936) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602263833815416992) (lf 9371954888128416448552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399517284) (lf 90170691190816) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 1026930675532202056) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 9371846803936382615596) (lf 1695949) (lf 1695949)) (node (lf 13503516619794991923246) (lf 96768029491236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1206980094170578948) (lf 15033524320) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105015240155279) (lf 11543085084) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804051) (lf 8117306057544056471560) (lf 14832804051) (lf 14832804051)) (node (lf 8255266875) (lf 120958896275516) (lf 8255266875) (lf 8255266875))) (node (node (lf 88520954929301) (lf 138547794247708) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639529) (lf 123158187999296) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520908) (lf 120955675049996) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 70926889590881)) (node (node (lf 122608365609119) (lf 954858787842981934) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 1144019866924613660) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520101) (lf 96766955749396) (lf 59930162520101) (lf 59930162520101)) (lf 3506473))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 1135023663659057236) (lf 3288670245) (lf 3288670245)) (node (lf 15906513101) (lf 8486511175887282241582) (lf 15906513101) (lf 15906513101)) (node (lf 17248919729) (lf 122056797306916) (lf 17248919729) (lf 17248919729))) (node (node (lf 7600842271574514024582) (lf 774702708119928856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381414440) (lf 102265185058846) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255881) (lf 9445723832432693313544) (lf 15101255881) (lf 15101255881)) (node (lf 70926889361469) (lf 140753461313646) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6789122479188201341064) (lf 1035914785042776094) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 81373390077966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751809)) (node (node (lf 53328528793629) (lf 954862086377865268) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 7822194193255813709854) (lf 1581121) (lf 1581121)) (node (lf 15503999142) (lf 8117288053041151606810) (lf 15503999142) (lf 15503999142)) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 1035951072684589152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 1540156) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 1035935126880305176) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716797751741415444) (lf 126455112319016) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867253227720) (lf 84671790792716) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224653501)) (node (node (lf 51129237069845) (lf 954855489308098600) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 138553901154406) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695248) (lf 130851414065166) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3227913)) (node (node (lf 105563922088088) (lf 954865384912748602) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115557105825) (lf 9297996775047603634216) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 8117414153830718210074) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 92919001325701) (lf 11543863340) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 1135033563021803622) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 78074452492296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549861) (lf 130855843250256) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 102263909990428) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 123156980039726) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 96766418878476) (lf 16846151899) (lf 16846151899)) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 864785695783780396) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 810742494416699420) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 8707583860102396117012) (lf 17248821469) (lf 17248821469)) (lf 3375385)) (node (node (lf 88255274414894044227608580) (lf 1008913531800387648) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229559387799624) (lf 9150620980841263448104) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1639378441399468076) (lf 1310752) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1117002668079775816) (lf 11745435815) (lf 11745435815)) (node (lf 1679499) (lf 8265105209906579554348) (lf 1679499) (lf 1679499)) (node (lf 17114718439) (lf 122056797306916) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567463469188) (lf 15436177510) (lf 94567463469188) (lf 94567463469188)) (node (lf 855780697969049742) (lf 13422362652) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832803989) (lf 130851011411976) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 120960238452816) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780631) (lf 756691608145297438) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 139650862661696) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 140746884644876) (lf 53332690034775) (lf 53332690034775)) (lf 14167680482238421467232)) (node (node (lf 122608365592731) (lf 1008913530592428078) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 1026937269984591900) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 120956211920916) (lf 134706081079461) (lf 134706081079461)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 3288670217) (lf 1008923973604081750) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 8412670162993851039802) (lf 15906480269) (lf 15906480269)) (node (lf 140753462198448) (lf 8191345250811324891172) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10403094675) (lf 864774700667502616) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 136350046027806) (lf 11879702697) (lf 11879702697)) (node (lf 14430052505) (lf 5682263784414951669772) (lf 14430052505) (lf 14430052505)) (node (lf 114852675792889672658288700) (lf 9445732885811436437596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85232590957988797898440714) (lf 1144001176099864606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261210) (lf 138552827412566) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371950412022486253726) (lf 84671925010446) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17249018081)) (node (node (lf 35736342732825) (lf 1026919680415924276) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 8486403080700132130846) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040457) (lf 96767358402586) (lf 6913040457) (lf 6913040457)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 1135030264486920288) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 9298276015816687157320) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 1143997877564981272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 102266124582956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253129368) (lf 9445426597056309575692) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104664395965)) (node (node (lf 18143888187405) (lf 1008913530189774888) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311925) (lf 139654889193596) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976316379168) (lf 84672327663636) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3244301)) (node (node (lf 1008911880453079192) (lf 1035930178205564986) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 8412616109902717845544) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 122056126218266) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 900803497552822404) (lf 12080734260) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460010125) (lf 1144050654123114616) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 140752253354076) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546503) (lf 109964249595932) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 109963242962996) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 120955675049996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061709118554334)) (node (node (lf 34636831121423) (lf 1026915282369413164) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472877) (lf 954857684640038940) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 6936714443421567451156) (lf 141302345474209) (lf 141302345474209)) (lf 3162395)) (node (node (lf 99517413531813) (lf 1035935129564659776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9372062974519473537064) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 130852622024736) (lf 139104127639725) (lf 139104127639725)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 1144019867797536832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399305) (lf 9150449846254446313516) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590605) (lf 114359947362336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 106507) (lf 13087801408) (lf 106507) (lf 106507)) (node (lf 1062952877965025444) (lf 92369177608216) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 84671522357256) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 8707709976285125509168) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143619751945) (lf 123154631229468) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639465) (lf 117660227125306) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 96766418878476) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 88521357615247) (lf 1116999921515298860) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135011022429913260) (lf 1135001672419213340) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6913040483) (lf 96766955749396) (lf 6913040483) (lf 6913040483)) (lf 3408159))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 1144024269602144328) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 9150611975841031946284) (lf 1794243) (lf 1794243)) (node (lf 17248936173) (lf 8707655926492527198244) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961593097067773902854) (lf 16913031292) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1071961176664227982) (lf 15435874332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1540282755446358038) (lf 114358336749576) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 878307491057238046) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 136352864600136) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 8191210140627843104918) (lf 1135014320159031342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 1035953265466703900) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156708) (lf 8707854076080038838292) (lf 134156258156708) (lf 134156258156708)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 1035945575126450262) (lf 101716705222821) (lf 101716705222821)) (node (lf 778319) (lf 9298194943326812946490) (lf 778319) (lf 778319)) (node (lf 958547) (lf 103365904662576) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 963853892469833752) (lf 1220629) (lf 1220629)) (node (lf 12953460905) (lf 102265856147496) (lf 12953460905) (lf 12953460905)) (node (lf 16711852233) (lf 8117234002149041668108) (lf 16711852233) (lf 16711852233)) (lf 141304224768189)) (node (node (lf 8043618172539877081226) (lf 810740301231980584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 138553498501216) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 96766553096206) (lf 70925010329681) (lf 70925010329681)) (lf 3416479)) (node (node (lf 10625756967207516225564) (lf 1135006071473012788) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421873) (lf 8486276985408123666472) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121000009) (lf 122056126218266) (lf 8121000009) (lf 8121000009)) (lf 3375425))) (node (node (node (lf 9740205143286557491204) (lf 13087473688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 1117018065000661092) (lf 59926672416781) (lf 59926672416781)) (node (lf 184723389923400) (lf 9150621013826612281444) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389566549) (lf 1818718) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813060) (lf 107213658325020) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675520925844) (lf 123156845821996) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241869851) (lf 8781370831999322030092) (lf 6241869851) (lf 6241869851)) (lf 9445872513899808129212)) (node (node (lf 51131384602653) (lf 1116999921246863400) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 774711497837576220) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321425) (lf 6051252713483388846100) (lf 15101321425) (lf 15101321425)) (lf 3211535)) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 8412724196293774934056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1126030764565946594) (lf 8191291202118238208026) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 963880280748900424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647179) (lf 8412616112101741101100) (lf 647179) (lf 647179)) (node (lf 69826438324271) (lf 130852622024736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171595) (lf 14228676692) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 138548666662936) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879316) (lf 90169080578056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523849851) (lf 129754184122416) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428896601853558792) (lf 126453166161948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 138550948364346) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 8117414146134136815628) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808609)) (node (node (lf 122606352326807) (lf 810743599766863918) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 1008911876090232860) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 129752305074196) (lf 15504007331) (lf 15504007331)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 9372080991117006307372) (lf 1925259) (lf 1925259)) (node (lf 17248936113) (lf 8707709969688055742500) (lf 17248936113) (lf 17248936113))) (node (node (lf 927828394254614662) (lf 878288798956634136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605737) (lf 92369580261406) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150857) (lf 130851011411976) (lf 14430150857) (lf 14430150857)) (node (lf 68727732019293) (lf 140752387571806) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10805780617) (lf 963857191004717086) (lf 10805780617) (lf 10805780617)) (node (lf 1414197357364871227) (lf 125358553464916) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202699612319) (lf 5682263785514463297550) (lf 140202699612319) (lf 140202699612319)) (lf 17249067201)) (node (node (lf 1318945) (lf 878307492533633076) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 1135043453861691420) (lf 12819226783) (lf 12819226783)) (node (lf 843815) (lf 87971265249306) (lf 843815) (lf 843815)) (lf 3424567))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 1026943869671735392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6375989263) (lf 9150539933640156676168) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 129754184122416) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 1026904287253135384) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 117659019165736) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101141145) (lf 84671790792716) (lf 15101141145) (lf 15101141145)) (lf 141304224719069)) (node (node (lf 51129505521691) (lf 878307491728326696) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 114358739402766) (lf 53332555735073) (lf 53332555735073)) (lf 3383707)) (node (node (lf 123705863954585) (lf 864793392365174842) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 7084387486198430908456) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621351947657871400) (lf 8117360110635189665818) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3162439))) (node (node (node (lf 9740205152083657170948) (lf 13087522846) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477723149) (lf 1144039662764933220) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432137) (lf 5460866824533992112136) (lf 14027432137) (lf 14027432137)) (node (lf 16712114405) (lf 120960238452816) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 107214061027356) (lf 5838725143) (lf 5838725143)) (node (lf 466967) (lf 138550008840236) (lf 466967) (lf 466967)) (node (lf 16846135515) (lf 90169349013516) (lf 16846135515) (lf 16846135515)) (lf 14093889002893577404510)) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 1035920280117379100) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025113761) (lf 87970862596116) (lf 123710025113761) (lf 123710025113761)) (lf 3326223)) (node (node (lf 55528894341157) (lf 954870336271843392) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (node (lf 1639370194860933164) (lf 6936714450018637217824) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 1026930679290298440) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 7896161321232462676012) (lf 1679555) (lf 1679555)) (node (lf 13503584176538449985582) (lf 103365099356196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1206988890263601156) (lf 15033983072) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221903) (lf 11677319196) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916693) (lf 8781388844198808289288) (lf 14295916693) (lf 14295916693)) (node (lf 17114833147) (lf 130854501072956) (lf 17114833147) (lf 17114833147))) (node (node (lf 84122774184073) (lf 138551552344092) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 126456722931776) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703500) (lf 122055186694156) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 70926889590849)) (node (node (lf 87421577519247) (lf 954870335063883822) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1026930672914726940) (lf 4228341791) (lf 4228341791)) (node (lf 7315693605) (lf 103364025614356) (lf 7315693605) (lf 7315693605)) (lf 3440943))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432077) (lf 8412580087702768582708) (lf 14027432077) (lf 14027432077)) (node (lf 15906513073) (lf 129753378816036) (lf 15906513073) (lf 15906513073))) (node (node (lf 1204243) (lf 878297595049787416) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 109961766567966) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 9445732839631948070920) (lf 16711950551) (lf 16711950551)) (node (lf 68727329366109) (lf 8781650092559614853200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1116979578335592478) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 123159664394326) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 8117234003248553295886) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17249050849)) (node (node (lf 35736342749209) (lf 963869285632622644) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862583841) (lf 7895981169550786134046) (lf 70922862583841) (lf 70922862583841)) (node (lf 15973802150) (lf 8707583863400931000346) (lf 15973802150) (lf 15973802150)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802173576) (lf 1117015862219309152) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448463) (lf 8486529204579442917448) (lf 14027448463) (lf 14027448463)) (node (lf 1859795) (lf 114361826410556) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1116999920173121560) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 136350717116456) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008923978503880856) (lf 8117261023746805940236) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 139653412798566) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 9445732842930482954254) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326217)) (node (node (lf 123156108132504) (lf 954870335869190202) (lf 123156108132504) (lf 123156108132504)) (node (lf 141300197728433) (lf 9298023796645367906344) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449976939) (lf 8191201130125690634266) (lf 7449976939) (lf 7449976939)) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 13087637548) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 1144040758518464614) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 122060555403356) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 105562444922908) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 136351119769646) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 103363488743436) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 18144022454287) (lf 878307491996762156) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 837764092583575580) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 9445453623052120358932) (lf 15101304993) (lf 15101304993)) (lf 3408153)) (node (node (lf 99517145063587) (lf 1026926277485690944) (lf 99517145063587) (lf 99517145063587)) (node (lf 1468220762757857286) (lf 9298194933431208296488) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 15906726117) (lf 120957017227296) (lf 15906726117) (lf 15906726117)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 1695939) (lf 9371909854331165917228) (lf 1695939) (lf 1695939)) (node (lf 16040911023) (lf 129753378816036) (lf 16040911023) (lf 16040911023))) (node (node (lf 112159649513604) (lf 15436636262) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071961176731410598) (lf 14227767324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416725) (lf 96766150443016) (lf 16443416725) (lf 16443416725)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893321) (lf 774706006654812190) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 117661166649416) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 8191345237617185357836) (lf 69825498701911) (lf 69825498701911)) (lf 14167680482238421270592)) (node (node (lf 122606218043535) (lf 1026916381881040942) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1008923970718318620) (lf 8523341855) (lf 8523341855)) (node (lf 134156258156770) (lf 122055723565076) (lf 134156258156770) (lf 134156258156770)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 1008923977362178134) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 663631) (lf 8486457139288823463994) (lf 663631) (lf 663631)) (node (lf 1153052362329948336) (lf 8707854084876131860516) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 138549069316126) (lf 12953460911) (lf 12953460911)) (node (lf 16711868569) (lf 5903624713299868942348) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672121417788) (lf 9445804943405474496604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 137451571470490) (lf 139652339056726) (lf 137451571470490) (lf 137451571470490)) (node (lf 1843297) (lf 8117261024846317568014) (lf 1843297) (lf 1843297)) (lf 17249018049)) (node (node (lf 53328528777241) (lf 1026927929504596020) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953509409) (lf 9150539910550412492830) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913040425) (lf 103364428267546) (lf 6913040425) (lf 6913040425)) (lf 3506491))) (node (node (node (lf 747680011046158471) (lf 3506559) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26941055082509) (lf 1144037459983581280) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065200782) (lf 9372062992111659581512) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 8121131109) (lf 130854501072956) (lf 8121131109) (lf 8121131109))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460773) (lf 105564659515436) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867118911640) (lf 87970325725196) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 1026913083346157608) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 774706000279355420) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101321437) (lf 6936669407425293664276) (lf 15101321437) (lf 15101321437)) (lf 3260685)) (node (node (lf 123158188531864) (lf 1116994971498381370) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197695649) (lf 8486403086197690269736) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 129752707727386) (lf 15906726115) (lf 15906726115)) (lf 3260747))) (node (node (node (lf 900812293645844612) (lf 13087703092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884133) (lf 1144050657881211000) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 81372987424776) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 130856782774366) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 116557561364508) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 138550545711156) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 122055186694156) (lf 1810525) (lf 1810525)) (lf 1153061709118554302)) (node (node (lf 52229017165839) (lf 1026927928967725100) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971885) (lf 1008900880973791260) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821457) (lf 90169885884436) (lf 17248821457) (lf 17248821457)) (lf 3195163)) (node (node (lf 99517145063557) (lf 1116998270033264704) (lf 99517145063557) (lf 99517145063557)) (node (lf 663625) (lf 9372080988917983051816) (lf 663625) (lf 663625)) (node (lf 16980484325) (lf 96767761055776) (lf 16980484325) (lf 16980484325)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 1144021520621748288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13960290440) (lf 9298023798844391161900) (lf 13960290440) (lf 13960290440)) (node (lf 139104127590573) (lf 120957017227296) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122891) (lf 13422911560) (lf 122891) (lf 122891)) (node (lf 1062946280693858444) (lf 94568200896536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995624981) (lf 8117261021547782684680) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 114361021104176) (lf 16712114361) (lf 16712114361))) (node (node (lf 31338296188949) (lf 123158389325852) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825639449) (lf 123157785346106) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 8117360102938608271372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841401)) (node (node (lf 105014166282395) (lf 1135001673426501676) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898681516) (lf 1026916379263352860) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15504023779) (lf 1212436) (lf 15504023779) (lf 15504023779)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 963886877818667092) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 9298185928430976794668) (lf 1925315) (lf 1925315)) (node (lf 16040960209) (lf 103365099356196) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593105863866925062) (lf 17046790270) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 16643981340) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 120955406614536) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034554964132026) (lf 140752253354076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268876937) (lf 900806796221415454) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 138551887888456) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 9445732841830971326476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17249067257)) (node (node (lf 8191210140627843104910) (lf 837768496066019380) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1117018059967332380) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8781641052375011262484) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 1117010368419266646) (lf 97318121808009) (lf 97318121808009)) (node (lf 909391) (lf 9298167925027583557696) (lf 909391) (lf 909391)) (node (lf 1007699) (lf 1441840) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 963877532842246168) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 105564391079976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295834777) (lf 9445399575458545303564) (lf 14295834777) (lf 14295834777)) (lf 139105067180253)) (node (node (lf 18143888236565) (lf 878300894658461736) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026781) (lf 139653010145376) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 8191147080333092323342) (lf 53332689952801) (lf 53332689952801)) (lf 3449251)) (node (node (lf 10625756967207516225560) (lf 1135014320561684532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421857) (lf 9297933724652820332584) (lf 106115691421857) (lf 106115691421857)) (node (lf 8120999977) (lf 130852219371546) (lf 8120999977) (lf 8120999977)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 1138716) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124849165) (lf 1135032459752079460) (lf 33538124849165) (lf 33538124849165)) (node (lf 184724396580942) (lf 9298194966416557129828) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566517) (lf 1933420) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 94567328481308) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 125355869110316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376087579) (lf 9445453618654073847820) (lf 6376087579) (lf 6376087579)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 1134999474403246120) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 837761893560287260) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821471) (lf 87970862596116) (lf 17248821471) (lf 17248821471)) (lf 3244303)) (node (node (lf 29140078370853) (lf 900825487919087680) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595480224) (lf 9150593959243499175976) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941613) (lf 8191345245313766752282) (lf 1941613) (lf 1941613)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1008916277022687304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 9150485875051465343020) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 140748226822176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 14362435670) (lf 1269899) (lf 1269899)) (node (lf 11142328850567662002214) (lf 10603446300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1531287650685304852) (lf 6936714436824497684488) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389615675) (lf 130853695766576) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 136348770959388) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 139650460008506) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329612) (lf 8707709956493916209164) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 70927023808577)) (node (node (lf 105014166282383) (lf 878307492130979886) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 1116998268757737500) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 1035944471856726100) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226382986) (lf 8265006131814288850990) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040730801) (lf 114360215797796) (lf 16040730801) (lf 16040730801))) (node (node (lf 927837190347636870) (lf 756688309610414104) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1369121227842879528) (lf 94568603549726) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868629) (lf 140746616209416) (lf 16711868629) (lf 16711868629)) (node (lf 70926889492573) (lf 130857722298476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12416458905) (lf 1008893187278503966) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091610) (lf 136353669906516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699579551) (lf 5903624714399380570126) (lf 140202699579551) (lf 140202699579551)) (lf 141304358772929)) (node (node (lf 18144022470681) (lf 900818890849321012) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 1144050653250650140) (lf 17114325167) (lf 17114325167)) (node (lf 15973802210) (lf 6936696432321592819738) (lf 15973802210) (lf 15973802210)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 828759099802173604) (lf 1026943873429831776) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731087) (lf 9298113886230101524552) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 130853695766576) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 1026927927625547800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716799950966136868) (lf 123156577386536) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711950489) (lf 6493947545257412608012) (lf 16711950489) (lf 16711950489)) (lf 141304224719037)) (node (node (lf 15944730714125) (lf 900812293779554344) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 122055320911886) (lf 70925010313249) (lf 70925010313249)) (lf 3178761)) (node (node (lf 123708011454623) (lf 878307492936286266) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 7379535391378320605224) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361843396739112) (lf 8191147086930162090010) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 11275427880) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511141) (lf 1117019164512288870) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206733) (lf 76974940848136) (lf 15101206733) (lf 15101206733)) (node (lf 16712114389) (lf 122059750096976) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 98965375057948) (lf 10268893331) (lf 10268893331)) (node (lf 516119) (lf 139649520484396) (lf 516119) (lf 516119)) (node (lf 14832853147) (lf 8117306059743079727116) (lf 14832853147) (lf 14832853147)) (lf 14093889002893577404478)) (node (node (lf 85837127663781805736280084) (lf 810742500255236140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187757) (lf 1116985074618007580) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490593) (lf 8117288049742616723476) (lf 141302345490593) (lf 141302345490593)) (lf 3195157)) (node (node (lf 88255274414894044227608610) (lf 963875882702389312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517228) (lf 90170691190816) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 1035937874786959432) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 9150539918246993887276) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 1343524) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1206988891270258698) (lf 15301959780) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 12482723868) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 1114120) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 140750105870396) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893333) (lf 139647305891868) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 136352327729216) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471756) (lf 129751768203276) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 963865987097739310) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 1035937872303685660) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426148) (lf 8117414150532183326740) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 1144030862913814612) (lf 3825541157) (lf 3825541157)) (node (lf 15906611405) (lf 9298185932829023305780) (lf 15906611405) (lf 15906611405)) (node (lf 17248690353) (lf 130852890460196) (lf 17248690353) (lf 17248690353))) (node (node (lf 1812111379) (lf 810731505138958360) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 117658348077086) (lf 11879702701) (lf 11879702701)) (node (lf 15101255833) (lf 78074720927756) (lf 15101255833) (lf 15101255833)) (node (lf 68726792364093) (lf 9445732879214366670928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 32437673631771) (lf 1116999920575774750) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637210) (lf 125358687682646) (lf 104466222637210) (lf 104466222637210)) (node (lf 9371954918371161129118) (lf 84671925010446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17249050817)) (node (node (lf 53328528793625) (lf 963877534721294388) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221944865) (lf 8264916051025648255006) (lf 35738221944865) (lf 35738221944865)) (node (lf 130857387704486) (lf 6936714446720102334490) (lf 130857387704486) (lf 130857387704486)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802157192) (lf 1117015865977405536) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 137455329886418) (lf 120958896275516) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 99516071190661) (lf 1134990678310223896) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 138549740404776) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867253227672) (lf 8191048000041778364428) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139104664527069)) (node (node (lf 51129237069837) (lf 963862688562855976) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 138555109113976) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695200) (lf 5903651739295679725588) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178765)) (node (node (lf 1008911880453079192) (lf 963872584167505978) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 7822320299542938452008) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742819) (lf 8707709964190497603610) (lf 7315742819) (lf 7315742819)) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 11678081070) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812916909) (lf 1144040762276560998) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 5682263782215928414216) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 129757136912476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546515) (lf 107215269134364) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 102266661453876) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1146892) (lf 14698569883) (lf 14698569883)) (lf 141304358756543)) (node (node (lf 52229017165851) (lf 954857688331354156) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 864785690750451740) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474257) (lf 90169885884436) (lf 141302345474257) (lf 141302345474257)) (lf 3424537)) (node (node (lf 99517413499043) (lf 1026927930309902400) (lf 99517413499043) (lf 99517413499043)) (node (lf 1468229558850879494) (lf 9371981909726180720680) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 16980484331) (lf 122056528871456) (lf 16980484331) (lf 16980484331)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 1135017066589290568) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 9298167914032467279916) (lf 1794255) (lf 1794255)) (node (lf 17114718415) (lf 140748495257636) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891447050372) (lf 16644137080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082833550) (lf 14362001436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206549) (lf 8117360100739585015816) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816731) (lf 140751448047696) (lf 17114816731) (lf 17114816731))) (node (node (lf 88520954912905) (lf 810734803673841694) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526441) (lf 123158724870216) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8707854071681992327180) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002361)) (node (node (lf 122608365592719) (lf 1035923581135798318) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 1144031961552699420) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 129752305074196) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 1026938372113596502) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 140753461969072) (lf 8781641061171104284708) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10403111059) (lf 900803497686532120) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 139648580960286) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239497) (lf 6051198665889813790732) (lf 15101239497) (lf 15101239497)) (lf 114852565098911132447113276)) (node (node (lf 981871590588432522) (lf 774711504212951080) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 137451705688218) (lf 125359358771296) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690051153) (lf 87970459942926) (lf 53332690051153) (lf 53332690051153)) (lf 17248821441)) (node (node (lf 53330676293657) (lf 1035926879670681652) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 7379472340983537303592) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121016393) (lf 1261594) (lf 8121016393) (lf 8121016393)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3277185) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 140750105870396) (lf 8121131093) (lf 8121131093))) (node (node (lf 954862087250813074) (lf 86870746972188) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460757) (lf 109962706092076) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 6936696424625011425292) (lf 1794139) (lf 1794139)) (lf 9445872513900345131228)) (node (node (lf 51129505521685) (lf 1026927928699289640) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311917) (lf 963857187447488540) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 84672327663636) (lf 123710025212113) (lf 123710025212113)) (lf 3293453)) (node (node (lf 11208532131) (lf 1116999922454822970) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 9150485872852442087464) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 130852219371546) (lf 16846266603) (lf 16846266603)) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 12483387450) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 1144052853146370172) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 81372987424776) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 140752387571806) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 116561319460892) (lf 14429642887) (lf 14429642887)) (node (lf 104465954029718) (lf 105565599039546) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725987057749) (lf 129751768203276) (lf 68725987057749) (lf 68725987057749)) (lf 1153061709118423230)) (node (node (lf 52228882915343) (lf 1035922481624170540) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 1026915279751708700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101206689) (lf 7674584206371291693076) (lf 15101206689) (lf 15101206689)) (lf 3244315)) (node (node (lf 125906229469349) (lf 1116999922857476160) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416009) (lf 7822257251347178405932) (lf 5436416009) (lf 5436416009)) (node (lf 15906676941) (lf 103364830920736) (lf 15906676941) (lf 15906676941)) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 954873081494143048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 9371810775139363586092) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 122056528871456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221195) (lf 13423370312) (lf 221195) (lf 221195)) (node (lf 1062952877965025420) (lf 95667712540696) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531287651155091538) (lf 8191047997842755108872) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140754200461496) (lf 120958090969136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330320810210796666888) (lf 125353654517788) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639541) (lf 125356808634426) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 8707655913298387664908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841377)) (node (node (lf 122606352326811) (lf 1144008872681259052) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 1026922976333217820) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 120956211920916) (lf 15772459235) (lf 15772459235)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1008922874092453972) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 9298276000423524368428) (lf 1925339) (lf 1925339)) (node (lf 16040960177) (lf 7674692301558441803812) (lf 16040960177) (lf 16040960177))) (node (node (lf 9961593105864873598986) (lf 17047249022) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189365801) (lf 16912449564) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038103) (lf 122054918258696) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 129757271130206) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 954849991749959710) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 139651399532616) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 9445795892225754628108) (lf 140202833862871) (lf 140202833862871)) (lf 141304358969537)) (node (node (lf 8191210140627843072142) (lf 878304193998700596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 1135032458745249820) (lf 12819325087) (lf 12819325087)) (node (lf 843875) (lf 9445723839029763080212) (lf 843875) (lf 843875)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 1135024763170685014) (lf 101716168319113) (lf 101716168319113)) (node (lf 647183) (lf 9371954901322555981888) (lf 647183) (lf 647183)) (node (lf 1666398940121808978) (lf 120958090969136) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 46731190542357) (lf 1008889888743620632) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 5903651734897633214476) (lf 16711852185) (lf 16711852185)) (lf 139105067180221)) (node (node (lf 18143888236557) (lf 837761898996252712) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 126459138850916) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 103363622961166) (lf 70925010329633) (lf 70925010329633)) (lf 3514795)) (node (node (lf 10625756967207516209176) (lf 1144013270727770164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744829) (lf 7379481348182792060968) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778593321) (lf 6936768489915630878746) (lf 6778593321) (lf 6778593321)) (lf 3440961))) (node (node (node (lf 79791760605869319544422404) (lf 1597468) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 1135032463510175844) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448521) (lf 9371981942711529554020) (lf 14027448521) (lf 14027448521)) (node (lf 7852433461) (lf 1949806) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 107213926793244) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319459988) (lf 126455380754476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967087323) (lf 90169349013516) (lf 14967087323) (lf 14967087323)) (lf 2089087)) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 900812289282998300) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321377) (lf 6493974571253223391252) (lf 15101321377) (lf 15101321377)) (lf 3260687)) (node (node (lf 55528357437477) (lf 900827140743299136) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933327044768) (lf 9298167911833444024360) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68726792429613) (lf 9445723842328297963546) (lf 68726792429613) (lf 68726792429613)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972554) (lf 9298059827641410191404) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13503584176538450182222) (lf 8191345248612301635616) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 11274616860) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287651155091476) (lf 90169080578056) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 8523833403) (lf 8707854091473201627184) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428900450345582600) (lf 136352529055772) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 109964048269376) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 114358605185036) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023611969)) (node (node (lf 122606352326799) (lf 900815592314437678) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 1135012667535654940) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 6936768486617095995412) (lf 1876069) (lf 1876069)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1117009268907638868) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832771277) (lf 9150485876150976970798) (lf 14832771277) (lf 14832771277)) (node (lf 17248919761) (lf 120957285662756) (lf 17248919761) (lf 17248919761))) (node (node (lf 927837191354310794) (lf 878294296514854936) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1369129474381430828) (lf 95668115193886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150809) (lf 8781641045777941495816) (lf 14430150809) (lf 14430150809)) (node (lf 70926889492541) (lf 140753327095916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 12416393353) (lf 12416393353)) (node (lf 1414197357230645274) (lf 138552693194836) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 9371954918371161194702) (lf 81373390077966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17249050873)) (node (node (lf 35736342749213) (lf 900827139937992756) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 7822176178857304195102) (lf 17114325151) (lf 17114325151)) (node (lf 130857387704486) (lf 87971265249306) (lf 130857387704486) (lf 130857387704486)) (lf 3506487))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 792726454291169416) (lf 1035951068926492768) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 8412724213885960978504) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 140749300564016) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 1035911486507892760) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716799950966136852) (lf 125355600674856) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711753881) (lf 6936669403027247153164) (lf 16711753881) (lf 16711753881)) (lf 141304224653533)) (node (node (lf 33537051025429) (lf 900827139132686376) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 136354877866086) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 129751902421006) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 123708011454617) (lf 900822189384204346) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 7822257249148155150376) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361843262521384) (lf 103364428267546) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1135033559263707238) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 5460875831733246869512) (lf 15101206729) (lf 15101206729)) (node (lf 16712114357) (lf 129756331606096) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671562903) (lf 107214463729692) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 105564793733166) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14967070931) (lf 8707601870102859120652) (lf 14967070931) (lf 14967070931)) (lf 14093889002893577273406)) (node (node (lf 85837127663781805736280076) (lf 837764098019508268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 1134999473395925020) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 8191075026037589147668) (lf 15101305041) (lf 15101305041)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 1008911878976176192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912925769) (lf 9298185926231953539112) (lf 6912925769) (lf 6912925769)) (node (lf 13429788191944845590572) (lf 8117306070738196004896) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 1035937878545055816) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 9371900847131911159852) (lf 1925325) (lf 1925325)) (node (lf 17114718443) (lf 120957285662756) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887652997285959254020) (lf 15302418532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 12885426204) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482325) (lf 120955406614536) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 8781641074365243818044) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954929289) (lf 139651063988252) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 138551351017536) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 122606218076303) (lf 1008901983371526190) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 1117002666804314140) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 114359142055956) (lf 130307497681061) (lf 130307497681061)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 1144030866671910996) (lf 2751766537) (lf 2751766537)) (node (lf 14832738445) (lf 8486403096093294919738) (lf 14832738445) (lf 14832738445)) (node (lf 140753462198480) (lf 140748495257636) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10134659219) (lf 878300893584719896) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 123155906297886) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 8117206980551277395980) (lf 16711868617) (lf 16711868617)) (node (lf 114852675792889672658419772) (lf 8781650099156684619868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85232590831888008332066826) (lf 1134993976845107230) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705696443) (lf 136353804124246) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371954918370892693662) (lf 6493947546356924235790) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224555201)) (node (node (lf 53330676293663) (lf 1008905281906409524) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567473) (lf 9371720695450234617886) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016421) (lf 90170288537626) (lf 8121016421) (lf 8121016421)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 1135030260728823904) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 9150620998433449492552) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 122058407919676) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 139649252048936) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117010369560772760) (lf 8781343810401557757964) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139104664527037)) (node (node (lf 51131384569883) (lf 1008898684836642856) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 139654620758136) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450596896) (lf 6051225691885624573972) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3195149)) (node (node (lf 123158188531870) (lf 1008908580441292858) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115288670369) (lf 8265042157312772997160) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355992209000642732130) (lf 120956614574106) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3195211))) (node (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577741) (lf 1135043458626453624) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 130856648556636) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 109960491499548) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 105565196386356) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 114358605185036) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 18144022421519) (lf 1008900883859898412) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 900814488306286620) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 6493992585651732906004) (lf 123709890896033) (lf 123709890896033)) (lf 3490073)) (node (node (lf 125906229436579) (lf 1035933476740448320) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468229559387799558) (lf 9298275998224501112872) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 139104127639781) (lf 129753110380576) (lf 139104127639781) (lf 139104127639781)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1135017070347386952) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 9371954890327439704108) (lf 1925327) (lf 1925327)) (node (lf 17114718383) (lf 96768029491236) (lf 17114718383) (lf 17114718383))) (node (node (lf 112161729912970) (lf 16644595832) (lf 112161729912970) (lf 112161729912970)) (node (lf 1071961176731410574) (lf 15033171996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269653364884) (lf 103363220307976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715631349909) (lf 878300893987373086) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 125357748158536) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8781641047976964751372) (lf 69825498701855) (lf 69825498701855)) (lf 17249067261)) (node (node (lf 7010483411371519295630) (lf 1116999921649516590) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 1026943867054456860) (lf 12953575599) (lf 12953575599)) (node (lf 129757741858980) (lf 130851816718356) (lf 129757741858980) (lf 129757741858980)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 1026938375871692886) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 8486529196882861523002) (lf 7449747535) (lf 7449747535)) (node (lf 140753327751344) (lf 9445723847825856102436) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 14161240211) (lf 900827138058944536) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 94569274638376) (lf 11879686313) (lf 11879686313)) (node (lf 16711950549) (lf 6936642381429482881036) (lf 16711950549) (lf 16711950549)) (lf 114852675792886373586534460)) (node (node (lf 981886983952621706) (lf 878296496611885096) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548349) (lf 126458870415456) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 90169483231246) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171569856)) (node (node (lf 10625612834976808796184) (lf 1116991672963498036) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96716463925156082222497824) (lf 7822194198753371848744) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121016361) (lf 114359544709146) (lf 8121016361) (lf 8121016361)) (lf 3326269))) (node (node (node (lf 40134926082057) (lf 3309953) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350157) (lf 1035953267949748324) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513262256791076936) (lf 9298185950421209350228) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131061) (lf 1704016) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230218758660702340) (lf 107212987154460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163456660) (lf 116559775957036) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376104027) (lf 87970325725196) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131196)) (node (node (lf 33537319477261) (lf 1035920282600914984) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 1008893184392282140) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 8117261028144852451348) (lf 141302345490653) (lf 141302345490653)) (lf 3326221)) (node (node (lf 15235063971) (lf 1135009370007896122) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 9298059825442386935848) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943843) (lf 140747824168986) (lf 16040943843) (lf 16040943843)) (lf 3178833))) (node (node (node (lf 900812294652502150) (lf 13087752250) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 8117233999950018412552) (lf 14698569875) (lf 14698569875)) (node (lf 8658034745) (lf 140753461313646) (lf 8658034745) (lf 8658034745))) (node (node (lf 7895918115861830975622) (lf 117657073008668) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 130851279847436) (lf 53332555767837) (lf 53332555767837)) (lf 1153061708313116862)) (node (node (lf 86441664369572614550798358) (lf 1035935128222482476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671898730676) (lf 1035922479140667420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 17248821409) (lf 8117306064141126238228) (lf 17248821409) (lf 17248821409)) (lf 3277083)) (node (node (lf 99517413499013) (lf 1135012668542779456) (lf 99517413499013) (lf 99517413499013)) (node (lf 598025) (lf 9150422824656682041388) (lf 598025) (lf 598025)) (node (lf 15906676909) (lf 8117414157129253093408) (lf 15906676909) (lf 15906676909)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p28750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc44368d7d098612dc51289b313da230c51c86670192275438a870f037a0d045238a49059e1a4c3d086fb0e86187c3e288c09afb0a7c34385a3064e0c84178886d002e003c03e8d7d095a27b451c8a0b0e2a1c3c5238a490d261bec30c85c1148135f6343831b064e007c00780df1afa26dc51388c71eae28326bec687064e134c18d832105ea0bc4046808b1afa3d4c4d488b50e1e039c4e38f2b12393d4e007801f0d0e0c6c19380df06423d4c4f488b913ca3d5e0648f4c9ea7003c00f868706360c9c06f82f505e20234045870f1ea6039c7ab89271e5628d27a9c3271ea6170445e4f5781ce03247ab8f4d14413d5e34986fb0dfa14b449285c10c3224c26bec01f001e037c2148419011a022c793850b01ce1dd463c80c91afa27fc49b870f035214b453e4d7d8e2a13f46be89e498f328c438a89e88eeb270c38a89a8853f21b4335866f053e26cc4dc84b70b8e26b214fc0210cde003c33582090cda19a443684290832007c00b8775096e12cc25d807d0a16037c14f8c791e8f28a42e38a0698f331e40f488cb14ca284406484fd1afb017c63f4c7998f2232c2e388bc98f303246bf8c7909fa017c50e4a3d91b21c1c46a49959afe15246be498b8042005c37d86fd0c3e18642538f328eeb19ac334864910da28f4523877514721c5438389ed14920e8c2dd86fb0c3229023bac66b147a07a43368a25004219bc0078209003e005c26684c901be230c03e8a0b0192017c63c45a390da0bc417f8321064e262c2d184c3095a12fc50589ed1186275451c805f07120d0438a870f037a291c524810d0d261dd437d87450c3e1f1c460cf471329168e436898b064e0c8417f82f1011a168c4608a2513d212dc2598a07144e017c38a870f037a28c451a810d0d261dd419e86fb0e8a274430f87c707120d044c88f4785520efa4c5c31b064e0c8417f82f1011a22d44d489b3096e12cc4d689b700be1c5438781bd1386271c08686930ee20cf437d874b134a187c3d383891316265e10882ee8b470c8417982f110da022c7a3899713da27542d182111eae26524cbc86d1e8e003c18d86850642008425b899713ca171c4f985851eab16842cd85ff0405265e4368f4705e6265c7a7c64f0b613d2e38a870f0eee1a6453e4f479e8e007c007831b064e037c17a82f1011a022c7a581a91e9d265e178808d067a12cc4368f471ea6032433382ff05e6022c7aa877713ae168c10889971eaf186c15147778e1e06f44f0810906821ddc16787470f453d561788f489ea70c9c19082f11172233c46184b31ea3231c793870f11b21a4c7a4c6190df53d1e1098f470b463d244eac2f1011a275419e869f0d3229243848a469e9f005c00788cf148224c406484b700fa285402f8c6e9e97007c007831b064e037c00b8f4b119e290406484b700fa28547a6c05f18f93d2e1098f470b463d2417a82f108521084046808b13aa0cf434f852f0a72159c0cf4f4985e2023425b84b30b8228344e7870f067a1a7c5104f47864227b425b85c113c9168e33383270d0a0c8417f838906820bbc3d3874b0f3e0b3c16680c903c607940f488c31162232c2598f270c0a168a76cc10905de3b643b84f45844a186c2d94f438eea20fc3e34f418cd21a1a79fc3a30d263cf607686fc9e7705846aa4939811a245449c89871e72278279ac88910c2007c007886501b63cd40638567039a31bc4344f39826a0d3c6dd4c81803e005c253818b01fd03b62148421011a022c0118021002e003c29880ed0392067a63ac67905c931be046808b18de32040be8c74853f231c52589b7141a07a414f4f37818a35e279ac0c718d53cce11482fc9e6335540b08cb89e5f31dc65d814b198531de0aa81471ad931ae046808918ea31dc0a38c6a9e5b1d1c3bb4f2b8a5a06a2794c69f0ca925e64bc81e703ca26e24bcc97903d225b2793c8c711aa1c5445c4f259d161ab47434f23802e003c790c12500f93c7e0448e119c22392c1348cf09e3b09ac7214f1b87221a341954ebf8d3e3afa78cc05f11093c5e42a87f29e2b1a4c37d429f80be323a14ec29d05ee0a7a789c5731e2304840ed4f0f83ba08a23b7c82b0edd3c36276813c8dcb1b9432486e29e171a6419d4f098c9e1672783c2ef0f873b643e1459f8442162c2d743e98b3e192c2d143e587d20bc41f24f0585e20bdc12846778cee166a781c72d1e030e8c37e4eff8646094a77bc0431d9120660448ef687b30f641e582fc8e831d0440c427d811209f421c804301393bf618e82531df70bdc1f04ef9886e3bde020809a93f729e4529870f13f53bd6137809c8f2b20c43ca4ef3843a16ca127c24f05e60952076c0ef01da14c4214802a9de3022c0564eef8b7a17244af4eed929a16fc50a4eeb92fa16fc49e4ee9855a1e663ab88470f313b9e1ff8edc9d9302247644ee58eb61ffe41587fe9dc717642164ee18516029276fc4f30859024e04180929dbb012c03240a5810a02923e5c8450f953b6e177879f1db321543d34ed7848a01ea76ac04f01491c861d786930e413b4e3aa8ed1908a1d8208bc11705f93b3e42287789d9b1dec42387629d97208c405875c9d9310cc04e4ec788a602b2762c5930bd53b0e20b841f08e1204e40a88129d8311cc25147218a521c8437e4ebf87520cf219cc3a90d3e0ce22dac2250b693af625480f309b5) (ReplayFast.packedGroup 6 0x9a466d4a2983ca17141f48907119606ec0628d62944f10a420c8510944b255c3888964943b230c41d4a0b940e295c38989ee940f1c4438b89fe939f16fc2e28a070e22292c4e78a4e940f29944e78a6e93db03bc1d7819e93d3007c007849901c106961d0819e8343068417c81a4939f16144e749d59066059c493c151198d22f60468089124e22f24e7c021001e3d524e1c6710bf6166c32786dc87670ebc1d949b99ab605546ca49978cea1b8245ec08d011222f2493cf2f1e6122f67978d5e906702340448ce11ada05346d847f38ade14323bbc5850b350efe1df8f4302191dd61ce83348767023404580fb1e550a7e18a867b0042003c14f407d80fa227214fc37705c20b8c24c86e50bf61804103407d90da01f4076829f098619b425f89ad0d0e26dc17983210b8226a44de870f0b6618644e3429f81da01f414f886d076626dc3bb866b0d0e0c844d487750e1e271c2fd8693124e1b723bbc0ed136e1284011801f08521204215802113721ddc34382f1064226a43ba870f138e1a4c32a86fb0c3216323bbc6490cd21dd44e18707138e0e8c37d86190b7626f21d9c0ed099226b42e089bd071e171c4dc438f8cd626cc179868681db19bc18d868680fb21b4010801f002e003c163838f0d0e19ac336820901da133426480df00fa3d1c1d988cb1eae28421d9c1e90b8e1ddc45e40ed80420b1c007838f0d0e19ac104866d0cd2195c324886d053e0ecc3f980ed146228a43838a3507461bec30c85bb145903b6436829f071e1a1c32b866b0cd219b401082c7001e08243f983b3083210a428586490606128400f8017132e29943838a6907461bec37e86190c3e03b411480df11960bf44198c8112f20b041f34997883210a428584a10b8e265c2678a1d0e0e28841d18f3c932f07a418182c7003e003c06f8833147a0e8c37d85bb131f1864467483381d203241688d7f0f3e14fc3a589ce8fe7003c163801f144e292c0f485c7141a133c06f88c70eef03246bd43b386061ddc3f98a271496295c0f48359059a1e843a187730b8e28342678f2701d20324084810b076608b23f9c77706061c5463c8a6503d21fcc79384cf0b8e28723f9c0e9019206f4168898f02111f1642687728eef1064214850b13d227bc4f989ff03d2168e27e8e2e871f21b418182c7053e12842148421011a022c00f800f05e20bd41908685064e0e3c26484c301be168c3bb89e913de22e433380c901d21f144e588331406265c34986fd0a2e14c4760819f0fe606ac3a587718ee204224cbc9e913de10a420c850b13fe13f46c34833872a08b23e2c08d067a1a6434f89ff0e0e280a3bbc4a10046007c214848105e21f140748777144e199c06489970c9e20cc4eb86991e52295c3848a5a9067199c4194997811a0cf44eb8833871208b23e1c74b1066191a3bbc0e905e60bc418184a1011a1c3c4cb8f4f067a1ddc51a86190f851dde0de80e90cce032408487770ee21bf43a58517139f1fcc76049978e1e008c00f842909020c0c4cb864f13aa199c06489cf1e523d2a4eacc790d2628d24e7c715037a0c0c33380c902121ddc3b886930e9629bc4ef87a70426273a4cbc023003e10a4240842b011a008419e86550b1a1c544cb89df18f20e2433380c90459265e49389918bf61b72493c429083214323e2c023003e10a4240842b0832008479388c71ea21f122d1c29f0942008c00f8429071e130c24084c9064e1a14190886d060610ac20c8021124e26442d18f27118e1f1638788d90d2619542c685fb0a1a1b722d1c2f1060602340748997144e168c3e28c790e1e043451a87710d261d2c19e87a713a2273e1c482ee932f03a404684730cce032408587710ee61d2c3a187f30f421fb476082cf09160cfc1a0853f066a275a4c8c9e913de22e42398667019203a408587710ee61d2c3a187f30fda3b0429f848a924f0e3c26184c9064e0c8417a82f305e221b418182c7053e0234010800f136608242d8864f067a249c4f488b913e6199c06480e903d2042c168898f91861dca493c01f001e0b1c06f8303094210a4210808d01163d44074898f0a5e06a4493870f146a199c0648776924f10a425084210a5e289c5258a5b125a03240f485211b011f0e17982f10df6193c2d7438f864e0c8417982f1053e21b41c784bf124e03a43e185c1132227dc4d985c713e5264602f82f31322265c4d98a4f0e1e29ca4d9c5850b61265e2e38a690e1e292a4c8c2f305e20c0c046898f149e06f438a810d14de1dc4349874b067a1bec3d389d90c3e0e244cb899c931f18642d947c3860602344f28a0d0e2a1c3c0de8a1d14421a4c19e86fb139e186430f8389068228544c7821305520bbc3e183be924f22e479388c7117a1c3c46c86930df618642e088ce871f0a7c2508017001e0c9c03e832110da0b1c00f80df09a60e3c43048c3909a1e82259c2f505e20234045819f0ace06a21c7c2f1060603a42598a0713d2017c2d187c5021a1dc43a587a705de0e3c1c4838d146a2744493852911831a7c37e47c585ea0bc4046808b035606cc0cf89268b47084c1088a2d1e8a2642259c0c91e9a2212116c303046e08b476d82d085ff1d2c3d382ee853f21b400f8017001e0a7c343832706360bfc25f84b30992037c51289b31186282c03e8f5685ff0a7c34385a305da0c6c193832105fe)) (q (ReplayFast.packedGroup 6 0x3641d18017079e159c0e686ff00ee263c17e886510f221a407f80c518de12c478c492b87460a0418a82c107c1181607480e712550a0604482c1050e0224010800f058217fc104828081cb039444843439452296c4b688b481cb181403e870b01ca0d0c4908a07130e0de44c2496d86f2246e30086e4868701f438888a101ca0e8c34986fb0c0a0d0c03e867d0c32246c26a86730dc20de4775491b81ca0e8c34986fb0c3218141a1807d076625b448d86730dc20de4438496d87460c544c5491b803e003c06f891b0dca1804775491b811a0dbc1bc897511ca25bc48d896d0dc7032c27f81351abd039603e87170e1618141a1867d003e003c50589711292280c30083110d261b8c36e8a3d0ce6036426a80e507660752302c07d0c0a22d44fb8a2594061c5c52d49f780fa18144fb8a4712ad1f1e3e3883d907e20f24fbc07d14161a4c38b89cf929216fc2e289f713e6268630c85850b5e0bdc37d4605868601f44e786051452289438889a11221289603e860514522894523c5bf0b8a293c5258619147316142d64a3181d2039c51c83b3125928a65038a5b0e0a295a503c7110e1629f24d0ca25011a0224448871111aa06ec45889a1140e0f446f98dab02aa336a458c08b057622c2503c08d01120a9c7238db902aa33c24c7c021002e186430f82288c0b01f41a189cf04ae00840078377040618144c7800f003e03644ef8a290e16231c50389b6945323644e38a07818a07944b449df92061c2c48a498f801e007c06c83a30d261bec4ef898f0b7e186448549df8c3216fc4de498f83ca16fc4b480c5131d25a604680891afe355c0aa8cbc8c0b003c00f807d0686273c1bb80d9115a255c47089430e1603144b488bd07461a4c1e78604939f095c010800f0eea2244388870b13be25944a389690dca1a4c2fd86e1040e256c33a88e112860d3c0f589ce93bf2244388870b0eea281c4ef89e1074628a2503c8910e221c2c50383a3145222824e7c08d0112273a514c6e50d2617ec37d86190b7e171452f4a0784ae02340448021001e245453e834f0dca17ec1038a6903ce273e7148db502aa33a24e5c3e1074224b44cdc1351b750d0e21484190686143249ec8910e162292490c70b0582261a116c0e7045920c6796884286b7171444a434380fa124424c849706b60d0c51386c90db620c40ea88b512421c5c4a48a03075e1bec30c8a46924301f445a895714b60ebc37d8619149122d6385870d13dd20c603e8021001e0ddc1bc83d1078a0f3c101883112ee1c2c4c386fb0c323baa418c07d10621c2c518895690633c7c30282a7106122c630f829c9063022c2df85c507d2297c4cd8a690c320a72302c021002e25a437e86fb1902186430f8f3286870084007860504ae0d0c4e582030eea20c4388870b116225944a18969116a1a4c47086df108217ec0f5895a9163095c010800f0406273c45888b51c251dd60468774916b0234785836111da0d3c4d248b184ae07944bc8c79138d210604680891af236d40a68ce89063095c010800f040624821a1c08d14163c2c0ea883113de0d0c3868a5b0d260ebc36f86270df520c638587171406252434986df0bf617144f94343811a02244ab89ef1206275c15583431b1e371c0a68d008c0b1814448478f8f1e20c4420460588521064388870b1172272c45a85110c0a0b044384605811a3c2c010800f130a1a4c36f8605127a22c44b7896d040603141a585fb12f235e2302c0890042003c1408605041126160448985130d22d66be88b493970c5417148b99172281a45ac089116a23944c2c601050d22d60448021001e261414082870bfe08221adc4290832023445a85111e160d6c51489cb11720f946ad8d6314e635f616088e49ac70b044584d5b858225b24e5c08d011226dc463890313ae03141a589cb197e051c6ad4a29811a3c2c04582e305e20bd418a819f1172231c48189d713de24b40dc8345145122e63858717140625c434986010dbd0d6e046841908521444785808b0042003c12b88b905ce0b8c10382f105ea0c540cf835b0e161c5c5018c798d2629962fd86de86b70234463890313ae27bc496835b037228a609a8dac9173095c0468419085214447858021001e080c45c892192ae26dc463890303ca0d8479b48b984ae008400782030e161c5c4908a2914ca26a445c88f314e706ec06289ca94531a4c3628a29138d29961f2808d1e161b7c53281e51bd2153c1b086331c4d0d861b0834911e129964e3862707461bea4e5c08d011232ec6aa81531ad1248645688e1128606ec1b080c51ad122d651386c90db622d4456895711c21c5c0dd894906ee24844a148b5916a28f44e589b7118e25dc48180c506f227bc0dc8d6493970c44385871701ca0de447288b112da06ec490c0c51ac9039619f808d011626a44b88a03117223cc32f8373018a06ec4e582cf1aaa1e8409a874312421dcc1d7819f01ca042251ec37706f625c438b8976916b10ac011802104ae22d41bb8371147a27bc3868a5b0caa299417282f10df618641f4858c94cb008400782070b0a29262df8a4e947b095c010800f0e2e22e44e588f30376195451e82e5040e1614523c5bf13ed28f6046808b05e20bd40cf8921146b04d46d548b584ae00840078203116a28c62e283e9149522d60448a29116a23b40dd8de91bee) (ReplayFast.packedGroup 6 0x294c4ed89bf121a29e41a582c307c20e8449985350687147c09a8dd2850319cc03e801f001e0a041a180d902420b0c1f243438ce60a0403e83430dc21b9434980e4868701f43398281063a023478583890d261b144ef83430766275c1a582c313950ece18e80890e160b0c1f08287074224e21c4c673050201f436f838901cb277c0728343936e1c2c4e340e5811a3c2c010800f06861c2c4f082c30bf618041a58985041603945344343811a3c2c010800f13ae0d2c1a1438980fa0c741d186fb0c4e0f821b0c21d13650a063ba86930dc227a414089b70e2e26a2140c7750d261b7c0468f0b0042003c14089d7120627bc1a083438bf618041058a4b01ca25da140c08d1e1600840078717117223cc12b83610bf627cc10580e583d6210203ec07d05021c5c37187a510da03943d7893d063e10a420c8f3f07461a4c25783b30df60f9c46c850d053f189c36e42818f4a21b403e8021001e255c45a829f0b7e17145278a4b0b0a19c42fd859d04060de4140429f90da01f407287a50dc6255c45a88e9063e10a420c8021001e19d414f837707ca0b8428683430712081a474cf3f0972172450648b580fa21b44ab87a50eea1a4c47446e38f4a21b403e86e30eea1a4c45a895711d316fc2e28a4f1342292a45ac07d0e2e1b8c43687a50f5f1dd434989ce8eeb22d451246e381ca04843d2886d00fa22340e4877506de219447481210852106425784b90a1a1ebc371477581ca072409687a510da01f421484190eea277c79f83a30d2612bc46c850d0dc11dd607287a510da01f43ba88e99e7e24f23bac77501ca07243d28121111a21b42148419095e143437288e90dc702344ab89511286246437189468687095c490834291d302340448021001e17ec300820912f221044b4814f02ca22f60b48cd291630cfc16780cb11111e9607287a500fa21b445e88e9141628a41d188b1063e008400b82fd0452263c37d864f0b5923a608c811505f122f6481871112210be617c88bc91b310a421086490dfa262c29847a590da289a3a4c7490f4921b607284cb10da01f2456c6930df121c634986f90c4a1b72436c7af10d920d60d788808f5f172444247478c9e166a293c84d0fd90be6061808d01122754046808910e108b60a88dae81cb0be4452807d01ca1c1445040e590c203943d782f900fa20d4456888d0a4e073443c865f10da21944528869018a0e6c11645278f5e22b444680e5011a022c43287470ab6068443c80c50a4e21a23a3c7af10ca22b4446874712de0d6a3a3c7af115a223441a80e5090612f43a3805f135a25bc47b48ad803e003c06c87af003e003c14f80da90e305640a2815d19a520d63d780e5002e003c41a848300ee3cd2293c1ad0a4d20d63d7883510e2007c00b800f01b623ec44689b1018a01dc635488d86ee0c5433a82e290e320d43a3807d0f5e039425e88710b9223da438c4bd0a12007c007829f01b225bc2e489ac8e8f1ebc072801f001e2544284829f0e8d20d643680e50f5e01f400b800f00ee07342b3801f0b92222425e829f135a249447b80d9018a31ba3d7c2f900fa22043d3c70d11491d1600f800f01b512ce044808d0e1a236448a81b90e890be6072807d05f212ca3a5c0c70a4d1d1e470894301b225ba3a2c9d511790d6e4d8892b11d90be634982f90ace1be430c835a871317ec372435b8ae60e24338835b12be16dc4ad435b8ce20d6a1c4c389085610a40118021003e1b742fd858d0caa1204258888510da171c44a4389897a221443685c111310be63a3891d0d26007c00782f90ab6142437e86f901b60ea430c83890f4e1d2c3a281b3035a23ca3a2c5270e8a23c406389d08e8b023451a86898b7e242a293c08d011634b46b7817d1aa90e2600f800f01b602344568949128e24644708951036604d40638d5485f31a4c33e838905f21be42b187470a4d0be617c86930dee160423786250dba193433984a909ad149e1d6863d0c6e180416243898e8e247434988e90df61bf430c861f0a2e149c41a83130c0a1a244a48947128224644af83890366085417787ab0e8a1e140bf813510c91d1e48e869310da3c0c29388b1074623a428b86fb0c3220d430283130d1316fc4ce89d9148208441c882ef0f5e1d1c3fb8ec10b9228b425e8eec8c8f215441c44b381ca01f444683a3096623a427d85730ab6247478186ff0d1222c430c898f10e219643238835915a1e9e2df88ce8c8f191c48c874b8b7e24c2323c647128e16fc4ec464781ce0c4c1c9874b1282257c10a82ef0f521d0c41a8eef129a12f4258895112aa11cc2d386468e970c4c4b2874b0f4e0bbc10982111339259600f80170fd617242df8eed097a12c451680ff148211cc24582fd01920c544de488d80fa2284389888090e325942df8a6e896712cc438888d116221d2446c0e500fa2234430492b818e22f2446c3a311d20c4c43688a110fa08441a8868d07220cac3da87430f520bbc2e480e9110a12c4446491d811a022c29481a091d3023434f833c9067336c67c814b199512ce430892b01ca01f4007801f06ea03641b6833f0746023404488b1058221b44b683e7096623a44d2891d11da06b409a88bd1066059c66348e98626197c4b788e911e22374108839101ce0bbc3d3874b0f3e0b3c06485c911f612f447b496f818a22f24b6c00f003e))) (q (q (ReplayFast.packedGroup 6 0x5a2b2c08d0356022c3ba81a100fa22842b280171c9d0efe046808b077d039607289fe836f01f40d5808d0116221438f872913fe295c0db80e513da24da442ce4f00fa005c450487989761cfa430c66d07650696214808d0842022c29a852f094e069242ac3a30e560f9a3d3c1ab011a022c0d087a680fb01f43538745885210644328511102101f63a28881110a01f443281ad10c101f642a8429110a1e842108879035601f41f383a3111312d429c407d90f2393c18e807c910b215443448798e8a1cf44404811811a02244088ccd02c2372a438c135065921560d5808d011606842b281ab0e8a1814440483585ea0bc40cf4605811a022c3024745835620d472787090e8a247445247458e8a21a241ac7450356023404588690aca0682408c147029634123d9c85510a51d161d887448f4f21a43d0c08d01161e846e681731a891e86046808b02ea05ec69b477389ca05f409b474b816a04da302c3a107ce0bd40cf44b3826e3b3c3aa43bf87560a641c4c2fb033d0d863e788370ec90d6e0928078853f21543d940e594ae06f446a4017802e221403e80e506c20d6c1c485670ae606ac42084290046007c26584b1090212cc3d382bf054a008400786930e4222b430c829f0dfa189c4838671070e1b94105833f1e0a01744308881061618141df44b386c2008c00f842901ca12c4240807d06b615f42b385730042003c31e863f0bf6180425986930c321bf448382f105ee082c12644b386b6039403e8361071221043d343898afa159c21584210042003c18e82c3118e223431e863f0bf61804105824d05ee086410e83e10c421b1c781435b802e03941ad846f11090d6e00b836100fa2104072835b09660e24046808b03421dd21c4c3890e8b05c43ba435b8852108418e82c307ce1e841d183a10b020d6c29c84b111ed12ce03e801706c22104072874b0ab612cc4f28a1913861c345088a21102216dc50a44b38ab6132c3a286e2871312cc26583888967279450c89250e1a1c8451043898ab61d141c482f911e6237439084b28e97022c04681a110d2039400b8361003e003c4328889110a132c06d874b10c1005e072807d011a022c00b85730ade156c0d087a10eea1dcc43447758eea21923d0c2c307ca1b6c31f4775906a21a23b9c9031c0d005e03e8841002e22723a1c1551ab90d6e00f800f07ca0be41bb80e0802f01f41b0800f01ca007c00b8313061a0c1c1ad888105860f941bb80e105f223b21adc881039e218200bc3f906c2039403e801f002e003c3ba84b5119e21c418e82c301b622341ad81ab039a01e4444887910d2219432e80c501ce04243b987430f4222c477e435b911a023404583e705f20d6c1d088fb019223746b28d5902e634ba467c0e50eea12d4430477586c201f4420801f001e233c0d588f10f4e0b0c3ba83e4920f10ac01180210cea244436e4903811a022c69e88ff82fa36ba467c07d06c221041fc84d7064603942148421003e003c43882c3039e0f9c1f283a307420ddc29c80e105f223fc48a88dd0a4237d2438c07d119e21c410e89b30b8627ca467c07d0e1a233c478c81110e3270c43848cf9386170c53448118c323bca1b0c0e5102215f403e88410ce6142425e842108560d82438c5bd0b86297a14fc693053e22b2408c0e50a121304339807d108223c42c08871119e16044388841003e003c44e88a50e1a22041f2837710222192478c0e5084212f4284867300fa2104215856306c30d8444e88950b862212467c2c30f4f22043d3889c919708742d843618bf61b7431f86370d260ae41b08620918f007c007812101b5204606c82f88eeb0ddc07086e385f221922a9cd6b1982051c6ae43898ab6159c3a282f912190956095807881cb039403e8021001e0e2418e82c306f20ddc2a986390c7a17ec105892b04a9154e072838906ee0de403e82c3063a1dd4010800f0aa61b6c2fd86250416093412a82f7043a0f9c371812b102221e444a81eb0b6e25f2408c00f0042082c43c88f1132a204448385b71215204606288cf0b6e232a2a9c0e507120ddc1bc807d05860c743ba833f085610a421084190042003c31f845d123206ac1e2892b049e094c0f1820b0432087433886210d261bf436e851709f6143449684c5120621e4183865f059a1e843a187731022154c4638a31018a0422481c90311da154c183865f059a230c408492d88421064238492b88421064490c40308e1246603e8389058603941bb8379063a10ac2108021001e0f9c17b83a3073e0934310820b0ce21dda488c6550bf616321c4c3890ee923c652585b7149d23a6201825291b3124432a48b98ce226423bac77500f922d61d083e68eeb210444e46e3803e003c1a1c12101b10a8e1d6861f04320a8a072c0e501da01f43ba80e500fa0c5c33a82e103f2023478586e305860f841d083428dc319443704343884210a429a808d127222d41a189df0e1625dc79c892c916b276c38589d6868702344c08a53126624341a7834290db126428640e580fa0394420c3251e811ebe3388a648f4b0bdc178825281cb039403e8775850222741c4c8910e2e2202140c31d07460b0c1f040e5850201f4371808d1e1610a420c801f001e1434070838901ca1b92371c77513f5167617b824c850319cc03e8281113a0ece192868687130c742148421011a) (ReplayFast.packedGroup 6 0x1f343ab809094bf1f2c3a6426f808609bc04c4a5b8de614ba52bc0b502a204da07cc2fd01eb03d407c802a94a73b440514a4f8efe1d9c0514a4b816a04da524c6ad0be1291e00c80789483115476f4a3d8d5a17b2492c3b1124928d6208809a946304ac03f4a2d853a2a4a514c0491dc1289e1ee81d8944b17b4510c40d0a0d275602289d49433138c3d64a1589c602d409c4a118b520fd2506c611105a1f42505c03f048a01da503c7bd0655280e05c813c937f0f244df49ff805e02424fdc2931de127de27284b293e7012405149ef84c622024f6c293133b11640574995809202924c5c0b901b5256e34f83a9066d23b614589e490bf05f43b9885d8012028a426c02501b1212e120824905f91dd60418774896700d4259484788762672422c43b1329020621d8080907f09844bc4773810e1dca41bc14d18ed20ae0448ef4904f3bbc7764139810e04e209bc087026d029e04280a68147021405140918106024204ac0830129025e0418096902b10ec4c547ef88ae256a3e4c45511d91ef63e487bc8f5720fc3d547c1907e1fba3dfc7c10f7d1dae3e0876a8fab211c3ea478d908e1e323fbc8150fed1fc640a87f08f0320543c0481b909a212a3dac84d0f69202e405885e900b20ac42e47cf906e1f3a3d6c8450f591f6e42288268fb3211440245d79036175a207c7db081d1f5e3ec840e8fab1f5c20747ad8faa103a177c7ad05dd1eae3d582ee8f531ea417749e98136105409e49e5888e021476a492b8afa24aa140c72b050127860468f0c827f023409f413b811a04ea0a0c08d0281050e04681428153022c05440b1811602c209ec08d027912061f58480813f022404f4099811202622c6c3ed0b1902ae04580aa93bf022c763409d8112027204dc089013502b622c80ac93b7114c45849d98e5e21024ebc0891df1202641588088967020c0a680b50966025a4eac2fd023e0b5c06c498f89d6263a4e1c11d129a092412087a113860742460c08b1181273e208841d0a19272e14782fc905b202c41649c78dd2184a4e1c7a101160f2415b82fd00ae02a24d2c11d134926fe1eb89b0937b011410349b7810a1d3c3b18063014604040b881d29363014c4d8499d810626724d8c05505f926964d280da935b022421b809a93530bbc3d5883f0f260a324d2c01900ed268604484370076026a4cec02f13391d4e3e08752933b02043f08757012126561fd846281030ff4231407f80fe003404042958d6a141a106c04b10f108161068013040902b60458059052a02b24c8c19305f9263e27486549317110c2228eb28f630bbc3e487b08ef7211c3bd4987892a19524adc08b09e6065c4ad498592fa33744c0cccf0296342a4bec97d028e05846e8497d9bfe05546d6497984c633ca4bbc74f0eaf211c3ab497587d610b24b8ce910d5a3a524b7c02f126125b64b6815702d234aa4b6cd33029e34ea450c08d114125a64f88a050e1627f24b2c4e70a19257e18e81da92b704f400c80aa92af255c68d815719a9255e0a9816b1bc923060c188c092ab1a7437e495197ee2f9c3858bfa929b014401e8076829325340af814902c6334a4a6c94d02d6055c663494d99c2054c6d84949896e14ba4a3cb1916221c2c58a49438a9a141a4a0c4990a15246632a891907da10b249ec12b03b124de09081d2903f003440f486d8ab621b2499c23900c124c611c8ee6925b006c103481f8036080a3cdc7fd0fc11db640f88470fc11d46423876c80d71e6c41b875100d301ac0008068924b04040ec41c78f16071a3fac83f0fe9247610c829a837f06fc3bcc779108a1e1a2b2c4e70ac924662f085df0ca902be04580ae922b0ed40e147ed84120b5c17e47c58f8a1fb2488c42f0aee11c2485c0270859241e34c833692070fb432a48fb8a76141a479c10100c11d2e29f850688170b5c06f44078816101c3a5475f8f821d7a478c0511de11e2e415878a8ffb211c3fe48858116221400680aa91db139c379855f0a69237633986de914b022445248d582c6141a467c08d118302e478648b18116229602880aa914302e4279813c910b10dc045809a910300bc049487d883210440554879805e01923bfc82b0efd1b0e36186cd0ca921d63ee809290d309b416248538d6a09ac0b585ed1d960252411c5ed100314dc4004811879a0f6c17e47dd9d9617b23cec80b0f391e9e041803502b202423d0c189031a0bf23bac035012e3b2c2f545379016208a299c537083a14ca3b0c41f084e14c230ec61d0c2e10b23a2c3a911811cde19282528de30c64171465b8ec221143a646058852106424c85128acb158428844218fba103a1dfc09308c206de3af87c10fd106c61d38334834b0e8c1f040e5906e1d4203ec1b101ca06ac1df81b700fa03940d58723034a1e9a1dfc74500fb01f445081b101ca06ac39b81b78c0a21a20d8c7a110ca06c4408855b1121039603e81ab08520234210808b036e1dd40d085650a5e0efc4ff8a5701ca29f438788791c9d0efe3ba81ab011a022c21481a1036e10842b2852f01f6067c1d3838705ee0efc28b842b002e393c44088750c12188439789b3112a229443e889d0cb61a3c378830d0d02191e323885290eb02340d5808b0eea068421481b70842159429780fb033e0bdc2d981ab0eea06dc1df88a510ea22643068e8c8e3f211c40f40178e06)) (q (ReplayFast.packedGroup 6 0x3faa80cc44f0951405e0a9885ea02b01242208f879f0e018a75ecebd09a1404e239848a87c70c7c1f15011954a403e55085c5151d242e48581409dab003476a500d889e11c2805ca1d05a1402602280df004a0822803c4a1200b111c7e3500382fa27ca800c45301553ffe21b809e9ffb19743404ffb8a1219cc36e4ff98a523b3e1d786fe9c9734fc2c98d4e843b087403d4d0d83ba108c214803f00aa00aa683c0491f0a0192678c25f1e3a392a677ccf11d9e33ba678cd071e3a33c2683cd0d1a0d3fde07781a89c47035c7114ca387f60ffc6514fef8da6143a767c2631a19217e7678ed10896217a741c7570fc2118a715c0f70055388e33d82e49a1b343474182651c45343612f825b1c5533be7f78d0d04b233ba629c68b18a61ae442bc81b10ad3fd628d8ec09fe71ecc4074ff18882118a7f7c26304ba09846744fed853e21227f5c43b08c53fa602480649fcf054c04a4fe5829e2da27f1c04501b13f860a78e529ac7358c3b9cecd0ee53d5e0228f5701b53f7e008800d01fd3f762e9843f0f59294e0248a530ea93f6e0b885309fb3217409b4fd782aa138c09b4515809e0fd2287c50f082a14527eac4330135101e0a284069fa701e403d82191e3d3f4601d8f3e9f9f114c2384fcd8dd214927e5c273013d3f26008809a905f1d7c41747dd8fba025a7e3c04f07e5295e2718a569f8b15fc1ea81da9f8706440ec4fc18dd22e827dfc18301553ef621c88189f77048c16ac2d501b13ee63ae8769012600040514fb7806a059c0484fb580960fca51ac03b146a23c279fc4391e7d3ece22c88f09f6303b410145b58c3616d27d7c21904993eb6279813e9f5700ac10f82fc8d2f1a5434b842c8bfb17f42cd46ed87321bb27d4c00d0036082a7d3c297031a02ba7d2c4370a193b2e01b85931d95315e347832c98ab198c28186b898a71a2c37648319c0a1ab470441098cba0424418868097bb186437f4bdb8c3a1bea5eccc5317ba2f6c2db8bd898a731542e285bf18a5315662b85bb18a91f1e389830d0d021f1c1e04fa38882118c3f480a49f431a4c37e474b89be1d2a7adc08502fa13947ad80a29f3f00dc13480929f3b10fc2314f9b8fd227927ccc53d08bd3e5e0258f971421172e2e587410fa13e5e7b880809ee715c47b9482b808620aa3b0c41f0ec214bc1d786fa9e873d0c5014f95831e07627c9c4ed0a193e46213850c9f1f010404e4d81806236027c6cf8b036e3de27c5c02f1f1305840484f878ea6118208cc12d02320bf252dc45514b53e16529874c9f07061c5014d2d89e634b27c0c2691cb13dfe22b818f01553df60c781d68fd31dac3f44f7b8fbe3b444f94f798a9611823ebca110ba61f5a7bbc0331b5a21143a9c7530fd13dd61ee81da9323012c01789909ee71b3c2854f718f9e1f8a7b7c1b701213b2e2f58ecb01253db60db80929ed7138c3ea4f698062012c42287e301ca36027b3c03501253d9601885bb1dcd3d8e15680a70f2f3b443cb4f61889605ec0534f5f9da23d3a7aec4f3034d3d6e3b584209eb3065c4504f57816e0bf2793cf27056603bc4a64f55866e1a842164f53824a25327a8c9cb0337066c0554f4f809e111c05147d78f9e1f5a4c3c49d130d21b6273886c9e9b0a2c0534f4b828236ec09e4ee1889a3b827a3c28b13ca1d943e78a109df33be44f04c77816a31da34fc69f07521bea7a1c3a702813cfe13b809c9e7b05ec2a08eb29e6f012c01883ff1e6d3ce63ff840e9e6f360479ac74d0f962842799c1291bd21dac4014f318c221d3e4168768880f00c40248d810e9e1d343bd8ed1080d3cbe0b989f28efb1f3c3be4f2780a2272c4258f269e57156c2854f2782462532790c5d30bd53c7e097811b05f93c6622487ac939702ac4e58ef09e1b014450549cb8756272a782c03f00a23b5a094c54102513c0e05c81409df3065477ac42d02821a8419b4eef89ce142a776c74f0eae27fa775c1f700553b7e17881a298ef05d427281369323056463b8d808817049c20547f980ae016417e47b1832a2642270c7b10ff2128c76084e10a091de62718173026e1de40e04a4f89c605cc52781369dab006c1044115824e045417e4ec78f2a0a32759cde903823a563c587669c4f00f47904de9889637a2203c173080e028a6f4c17b0145374e05c803d0932049406d44a5894a12026e6c04f088e05cc0a38dc781463b4c0484a418bb202345204dbb874e241a6d6c2371dcd363e02480629b03040c0314d7f87ea0d840514d7d8076026a6bcc43904ee027a3b7c76f0eb535be12d80929ac7112c0be80a69ab707cc0154d5781b219ec06d4d55831e115c4584d4588b202b43d088b09a7715e428849fb88b227ea69bc4450b520fc2699c5dd0bb61952696c187027934ae05a814d0ee5340610182070b320b8a666c5c316d931ae2258c6a937b009410340e3937a0b8a06ec0e300220372663c12d03b5320621a85990b2e320227ac4f50ca925d636a86c5131e25d432a4cbd8306280a640c98f0a22143436288d898df31bc4b74c79829a292a63bc977012131be4bb888098d705f405148a588b222925fdced313c92fde3b1875701291c061d4869f0e012f9e2c285ae942311145084a7d85120ab253cc0ab00ae0bf2514c44d145129ce09580768253137c28241178252045a537c75f012129a63e583f494cb) (ReplayFast.packedGroup 6 0x2f605e802aa257132c262850aa25309e404c5127800a40a2892c247047e0bf2891c0ef05f929a616b8fe282271f7c0008a6881ff044c05b80fe943b287480f5119807e091c88c50f785b203720a1c457032e43dc0a14a4b828a292a282c4e30a09448629c84b50a691efe3df88248a0b052c28250278ff6409a88fcfdd0fbd447613c9040a23713b4289511985ae080a411d0270d6a208a3d4c7b50f51445e05c8fe2a22b13b409f5103810e440a36cd1130a1a1b644c751138a22143c24b898ea0bb13b47814f3b8772070a775c41d082241726d8c8371dd605640b38db09dd720dc79d8d5e937b0804775497d802226f20a4c08f029225f20cdc057033544460af8d68a21f1014443510d80b2272a885c291015d40960c1813e9bff10d481286069ad337fc0b581671ad137fe6ff81651ad94426148818d0151253608e894ca20f3db4231412982c204a2882c43f08bd440e27287aca1df090c87751019e1a04bc7a850ff824a25341248f5188ae01447a850fd8156064c4e54907920e050287dc457032e02aa87cc18313c243de00c80aa9f9f15f47e750398172011416c80e089eb13dc27a45458a8a40e287ac41521e7109c30350f188ae063c05750ef85a6081220fc411083e181a876c67905c143ae324864f0b4129e63d08a78a1d303ec17e50e78fb61f7a4e3c449138d43961e882c4a0670b6410247dd84d61f727adc44b1eb5293e0a58a4e8ef3052c3bc4a19810e28627cbc44b206504261898108880310047cb4ecb84d23b2a429c08310a51bd62b686f49fcf09ac7f34cf1867e33c278ec2631e393eee01e8fbaa19f10e486750b3874242ca28ac4470a293bb61ca8eeca1c715e47f74fcb886e3f2a7d3c433013d315e1ca8c5689df11647d344a589de1292436c43710d928560a88a14a1c310dc8344f8186ee3e02711c3191c45437e5ab8b190e262d62071c0e30409437607781a6a1b713b4288460b8c16149249bc57d126d3f3629f8fcc85ab049c16a50d9879e076a86bc6790b35426601f9098830b06141e481d6a1ab15cc0959046a0830114820502388760ff481150d3885e15bc7e74f2b89ce3caa198c331030a04ea868c4f30279433e13f809ca19b04745054f47809e3d1a76bc03f1dad09560288254934b00f44d250cb827a107405549b7809226da7ccc0d1005510f621e8f98a17f10f485f50c9809237a2863c4df0a0d240e1f589029df3004400a8ef898ef051463b50c58ffa1c7c282840d0bd5430e017896f12ee3dca860c3ff0fad3e0e2798f82a0ab08dc200803320a93dee2208f7b1ef142fe2a284608a4705ec225854109be148a85ec4411ef142ee22580a29e33137c78c50b987f6284285bc3ff142142d602889fa9d6705ec7595067889e419a7e9c05113b63f4c82750b383920f8a858c439013942be05c813aa15b1a3435c50ab811a02244c2c149130942a628e82eaa14f19ec06b86f0a14b179c35b50a380ba0942850c83d0d01427e78b8848a13b131c06c479f853e1e7a84dc665059d3e0618a867505c133ce7098f8119e5407e32f901ea13309141035097875a1bfa84ac68b0ddd424e1d2833ca1230dec3724a5394a627fa847c81b1075184e2268612a11b083c3d547c78cb21f1a845c6c30e7d42261d68fa0a10f1b4c2884eed8d1e1bba032c02f00923bb40325085862e19e40fe82e493d30c6c1714891863619bc17047279126224401541a586421c9c0d2487d830627a404d801910f93f4e1d58fd28f330abc3cc8096a1071264269435b807a0d6a840c2b10f32025237ac6f5032214d283fc66b076520362e18b408a47203429140a7814e1e5e3cb82aea0fb058404a4f9b9f3621126b7c0371add414e22080490472414a83dc6d90ca941de273844f20ed41e60a38090a0ef157429a507584b240b2499c031020624ca839ca29051641c2801c44b200541c63cb82aca0df10cc40c506d8a961192834c04320d141ae2128620a0d309e404e475380960ff43a950678ad611c23a9c7530101221622b8884a0cb1cd40ed4885831e2212831c5b715a5418618c82de8c27184c052505f809e28423cdc79b0a0d417628984bd0a21013602681770145416e092807e9f0b3e14031505984ae0b12496c00d1259184e3b4882d0c2536b60198daca0af11148114a0d888a28348114a5f96821724566480d901a1dac051406794be019a82ac4410092118c3a9c75300c9414e20084630ea621e2828c4110139413e02889dea09b00ec7644f3580960ffc79a8ee6a097014412482410f4202a2824c7630eae3eda823c3d103b541161398098830302f40c0813ca0870c5c16f491582c62452820c2d9040540fe1ea83849dcb3b9404a503d8b32165c32a503b8a7a40e621e8464a06f0f541e8863c8fbb1ad42e987dca06b0de4372503382f6341a485c08d09ee0ccc4854fc7888e3f1a49ec57d127940c6103820503be0b6c32a502f887209fc04f502d876a0ac2815c433105540362b1900ca053138c0a58136a04f058c2a084df05293f1e3e58ed1009e3f1c05184a11fb5409621a84270bea144a811c04b07e940862ae84709ee7098c0494a6f82c2190e2838a6f1005123e21a8f728913123c321848885d703ac760410f89fa198c2474107821e0bac083501f860e1a0280ec4331af940560179014a03700d404881b7836e)))) (q (q (q (ReplayFast.packedGroup 6 0x42d62c98ceaa0f7057c0a38dce83831e1c0e0505781720ccc0a04f199e321d522c4c5890b5d412e0ae8d109fbb17b429b87e701013f4e01783fd088a441a7a8d12d0fbd3c9e7798a390b3e081a786c1471bad3c168c987d09df31074289484d805e0b64022804b041a018c1158101109a4102716c0412089208672f824908023252402c3b90d5e43bc38d8805104131e618c9142944f3cdc6604a11907a1e124e5c43520f5270e3aa87cb11e3012c85b436982b60b2c13386af06d1208e1fe8990902b138c0a589428f7f021c27185e38096111486045cd806608dc79a45cb886e022c4d684ed1df1161e2d483ff046e164c2e590568a8b09cc7d3406787fe019a259c2491929019e025823700ce28421b4c3690f7e17c21f8c5870bc50a3e26f8e3084930a3c1248f0d02560fc222fc27d1cc90fc61f882491e1a0144097811b139610444158cf487e30fc404782491e0a0fe41228f5308be3e743f087572202467a22fcdf1049209147a983f104923c141fc90bf0fc21d5c3d38d8487e30924028917b1cbd0ace3a085cc84930924147d0b51ccd092614790ff1cc60a3c15989d71fa201441ad8f271ea6397c12483f9007a41144e183f104ae027420882b911e10fc673284450ba6117c04384e522060fc43ef843d1c09117e6d78dd71046373a1f8d0bf22721f7a159c28f138633d41478fd3051e43fc7a982491be2398c70a8e5f1b7a00dc8af85448493090412480510f6243f420e8a02851f01441f89109051e00ec159919d00ed0a3e02883f12212117c827828f13b606244258e2c88bf36148cc8cf50b5242d41f88d55102a397c1fd80511aaa117c14480a9209605c40c18a270966398a513c25721ca466a259c9f71b79117e6aa8e630966117c5138e6888bf1ba422f90e70c2912ce0b881830966466c6de90d509ca31e4730877f0fca10f2259c4b31b7920be300851087e30fc401d8a3500a20a3c1488f1f057201da1f8c82f07e2343e3198e64905f33d472f8d850fb637c2259c4b3029a103441747db87f645f23bacfeb1ee228421f8c3f1087f10fc70a451987f6406a21fc26919e90fc621f82491ea20fc43ba82b9209d10fe8c6877507e2115c47882891a1e164c790881d0fb6453a1f8c43f23320fc4790859319d60fec88343f1887e207441285370f961d7c3f3919f0a8a337c04183fb1fba44142d4851907e1467e6cd8d130f4e381a8c6d04f051e0a44716c4032319343e8cc85d319d637b46bd8159088a16a4417c097105e18423bacd0f1c0638b46cb859302b21dd28cec117051e28d28cdce5104ca38528ccd051198200e46755051806e00d46bd4f27a09e276c229904d05223c9a159c241049200ec0289109209629e415990508337115c0cd4525881a1492573c5a915cd30866108bc10b7e308a8cbc14d1ba13f4e2018fd2a32b100c8694d5f83060742513c12b0afe289a370c64d0dc126e64dc815302d6357a8c9c82d0c1d123e24c848ea32303bc0d1507b8db6436a3bac2690ba61dd2364c6c920f5380636f864b0bc536ee24c8dba9bab1b6c8ae4db39c0237540af8db2a31f01246c04f5d9eba0502121c1870ad6075a11ec243047a0bf2814ca8f0b762a8a42ec17310ba40a27f7c4991fdd1fce21784ed09321fca8c6cf1f00fd462e7d5822305f93b661878049132a028c1088ed8a313109c2894ed981ce0e5c76c49658aba25928c3c3d11e2146160aa8daaa3071b6c21a8606a3031b6c6ff517f848a416a8bec159203545ee2018ed6a2f305c47a7505b8806416a8bbc40320191fb6022801b00ae1fb26ddc8cf20ba36ec88d5175808a0b648b49041004a077c33b80e086d31abc1dc8368a2e703bc09851718dce251c386870f1681453e2d4914ea1df1abc2f64f9584da43ba7bfd0f10522159c7bf805908ae046453c83d71f2921a61e8886888bf150c22f516f8ca21b72788c57d1e2145b62bb842f0a213e160248f84a23f447c7ce513b85b244ea8b5c5730a1d44ee89d9040920f004448342c587a209b44ca8289058945a61369032a2cf0fe41228a30a2cb131482347dd82d61f72093c1270936136a8b1c50b11b3125c46c516182c2250e35689429fa700f47e9511785b2445a4a0c42f0ade2502777c42f0aba3bba8afc1471edd261e05c905d20724554199898694fb08ac53e50c78a82431a700c153028e38028aec57322b71264287440b808a102a8acc2391e69455e028845911620624277812b007e449403b515587da077c01541c58a8e0ef40e24fdf844a16ca253c4a71fbd454e2b981d2a2a311d42544ff38dde3fcc2aa4ee99dd23dca8a7c43f229544ce0929132a29b049424c84da9edb3db47f5508b87aa422a865c31505f9386e12d8e1a84ab00fc12a487da19621f28a5c5d30c21200640085f0a2930a0c7ff50cb801a00440c190caa28f0b5c06e47238e463c528a2c18313c1450e85382e3228319d4287513f8eda17c289ec39f07c131de1cf829a837f05d40df8c76a27700947f151398ba611143d647d58ba611143ea511d85b2010c06e80e102020094034822b223944de39e83e4a26b0e8c37f40bb892602ea899c49921ed1296350833a817702ec2525129808644a2896c087225917b62e985ec944b098435a8163144944c6104802501c129a63e188388247048c534512f8932262a896c4e31fb9) (ReplayFast.packedGroup 6 0x2e6e5a785c517e61c145fa4b7996f216e42e385c317e12de65bc85bd0b822fb25bccbeb0b92318a0a4c2c320c203441d0813b06320b8432580d51f02224487690a70b6205224c0c98118462f042e48c0a93032b742e38abe82930f24160809918422e6c5bf8b791cb237fc0a4898123512dfe5c085b716fd2de62c98deb19d236d40a38a9096bf0c64170864b20c2034406a8f81112243b407190a705ee2f0c10b8221058202645eb8b5f16f230825afccf317562d7a5bcc2c116f22e6e5ef85b70b8a2e6a5efcc2717020d4c5ff4b7982420b041f1873d0c62143c72c85931bd638a4674816116f12f5e090863107c52f565d485bb16d92eae5d5835106ce2d942e28b8897572f541a78b6f0b8a2eaa5eacc430b762f425afcb5f06ce0d3c6204bc78b7e2b3a5c3cf5d02752d7e5d38b8706a22df2110c22116bd2f0e1618029003a2f0c15d822897870bdc2d6862b177b04841f140e386320e7407191b905c12d7e113821a81c70e7418c91b116be0f8c1ef83370c92193c11e80e2973b140c2808b2881c70c6416086310b36038a5cdcb6b17860d9c5f94399973a2ef42e085bf172e30bc62d8c4b18a2303462c8501073218343318b9a977b2c842e48b4e973b2b4c56885bd178e2f5c5b38bdf17c22ef45ea83990c1a13fc32c8b9b86ce314a5b0c2c10c5628e40714b5f839246ec1ce8b5f14060cd25afc41d08463d325aecb5d16be2e6c2908ba096bf147c28e8b9c96bb2d7c5ae851b16c1400602c9000a3770c641ce82e32373192419b51b7a36a2a7c27e8a9aa36b2a9c59784ff16852dee0b28e9096f32dec5c184fd16f146ce18c82e3026219e484c51b183ba0bf27ccc9bd21d9086e06a8f98842f086c10b51a98242337285cc0431fa940160b388469fb73f1c3a6485f87f621147b89004838305140b9885f03813e4630f829a8e971ab43a54f4d882a46a23d6c0851da21eb405184dd1fb53b3602783fb1d9a42e26f4ced31bd13b8e01d809c9db305ec7a64a319da2039476c8878937f01d419182b904a5085e10b802a894f1a6c37c41f181161164771418b946207c40c8818b109507c6518812b03b226fc1e48079094e212a0f6c4171f21001e0f8800703d946be8d78e21047232428d7c231046e32726f5c5931bd517be3fe871f0bdd3c263248f089a6b05d469a51ad9c12164c6f651ab95aa172459251a9866a0cdc05c84f71de9469e17b82f104953d562199176833313cc5018f03033241a47aa485d8882217485e517b846e0192532c02f14ca1452813c4df2272409a7f8c12121ca45742b98f1303a60ddc18a83a107c13b367b88ff09a5734ac76690029f0f012c7c3515387fe2642888d04315f142fe09591529f1f10cc8334f1d892e3caa60dc07f00f6015478f4c19887209fc7c746bf8a6214cc278917a8d6f1a3435b86bb9fda0cb215bc219056d190635d86410d7d2846075817f14221a025dbc31705f92ed61d081cd034d2ece5d98c19176a148460f4bb398362ecc28d8bb69837147428f8c1a8fa342fc3f48de885670acc3e84edd806608bc76e4c8d847208c46464d9582c205646ca43db8afe0f6a678ccf11e3934ee21a8d3a920f3f2c48341278d0a049a7d2c33f22213d0e2b08fa485a30c84168466781723d0a132c66704c94086217902081ff014c07f51a5801a26b210ec22704393bd60468ef48faf11143eb51a38d3610b2841c56f2105019e01980669f4b139c7d251a182e227828cfc44b010a1eb2663c459015a13bc53c43db87b6331a8cec17102fa14d472b4a19889a28643aa8f89000200145274f1d9e3a39628cccf831b9d21763f0885d0fbd464e01787529f0f10ec1fe8f86a31b0ef472e50ff84d2174c87f4f4d889a3d3287cc45321f1291e0088a469c37098c70d517d8b52174c2228610a2f7187c1d686fa9c77004400c807a9aab096c1318e3a989343f414d493d87560a8215bc3ab21d10a6615b831d2279095609584030afa01fc12a82f5064a136c26c8475053235542544299880604ac03f82b9043224f414c4c33986631241aa8c3498670d741b18c32a2c309a41318e1e84ab04ac201807f0572086449e8faf04aa0a6249ec39f075624f2838d07101493ebe15c8faea2bf10e46be514f82ba3cf2799c17d14ae3b347a748038a8e1ba455b8ecf168904a609481611e66200c000875f1f11415e27b90569a771b3c69d51439e2643947c0915c8de7115431086f30c7d21763bd8ed110b940862279020a25b061c4f0506d832e14d2512c54b20da1f843fe871f144928f6131907d0eba1d6c29b87ff147a10348b051098aba139c36d8510812f00bc04b458b8442162c2d8510582e63d3a510c0950eba1d6c29b87ff0bdf28842f742d18e761a1a132c30501920b42078c0f104be096c71240f19d02099470f40ef81de03c40554ccf9a1632fc0a88ccea2071c1458b5101a2e22d122c6c5db0b1943fe3568874a1fb3bc41d580aa817b00fc1038317224a26c405e50ef82aa024207bc47d01ee0302483c4ed086e15cc4d68511030a241a85dc0492175439e2ec8e66881300dc1348ecb0812441a872c12121c904de3bd8136a1cb126406e50d5876e2b127b4c3fd1ed13606018875384721d4a57ec3fd1b012bde57b8afd069a2c5a860c7e110893d7e7af8754828713cc0a1432b85d20caa85bc0b5149d)) (q (ReplayFast.packedGroup 6 0x13421c3c0e321960e8418c90af05c619e4337864b0cae4184446813305f222f400784b90e8e181c0fc838707ca188c2d7902915410e1e1d083870356073c5ae8aa5153e2a745468aa7151e1c441888a108e8f038c86583a1027612e409f8319215e0b8c33784ed0022223417c88bd001e429c3a389b902611d1e18c90af05c619e409d801100ea026c143874693730e840e783cd01362a6c54f8aa7050e26e217cc00f05f22d8e0e791369677010c04c4abd88223be22a1c54309fe140462f454398ba140c63042f9a14e2cec28780e321960e8417c90af0a862af259dc00f0a861cd41f24abd9ca239840b181571b5d0be62a190cb074222f4071888d20c20c64098803f18f20be47d68ab5013617f217cd061063204c401f8c7905f20b8c337864d214e2af404d8099082610540fa813f169a2d8c0378ebc957b429c4b6831905c6193463c84a907b2395c7d28d1a8a87432c1d08b6f117a038c85383cd0242223463c896d0a8604ec09f8011082a026c6c38b7b1a210d3e143834f1ca9150e63c90610bfa42e4021809b082202bc2a1496d973a46d22a1cd87157a150c4b68d48957b3f846f045439b822ad420a8411029e397472b919d0a862ada55ac411082a14d21ecc3d916762af428d8ab49677147428f8b3a96df0e7c8654b638632086c0159061007e04c25b0c1c90742068a111c39f0446432a5a6c31901a22e6a4dec64d05c505260e48148937314cc5ae8b8109fa2ea249ccc790bf91ebe0af81531b5d1d1e857813b12fa4182358c1dd040d1a3e09085fd971217f44dc8167232d17f65c48cce833f42bc0a081c9033e05222c7c5e7154d13ae0b38d9286cf105c8c4434f86ce2c2c1a78aea86cf0d9c1a98ad885d7148417543d9968a2ccc2908ab687970f2c4b88e5887971ac43578ea0879309ac7324399885a0fb41ee400f801e0d4639d80ec833f107488641498742067a007c2c30292038c85383190b1e0b04007867905c609bc1ec8399079242cc85783cb09d617f42fd812107c626141d184b906a21d1a2fed0a7001e19e41ec8399079213ac2c783cb21660524137831905c6038c16082c30d1e22f449c44eb8a1e1ebc32784eb0bfa143249cc6e5215e24e41a8d0af024212e44c283510b7e2a8a49cc121097226143a3c53316ba395a347c2f717790f2e33c831905c604842c289bd07c50f260078679073218d418c82e3024a10121ccc3d90292003c33c831905c6038c15d82c10b1e0b0c853868f0dce24e41e48bbd0e061cd41cc43c9904e09bc1d083c9079642bc4c2850f19021d1c3d74827904e16f42e48b6a9273003c2c28939137b0bdc2d849398292003c18c867905c607dc1618b4c8d1f0524007867906320b8c10081f701c60b042c782c30d1e16144de8939169b04845b083e292730bdc1d083a312722e5a4dec2270b611a3e34783a30e562ef2413cb670b7e2e522cfcc370b7e2f321ecc149001e19e418c82e301a2038c15d858f0586429c0e7873d07c642cc17b83a30b3e0f62347cb270b7a17245fa459f824a12d42cf85970b1611a431b845900b5167e2cd85f30bf60f7420e858b815e016a1eec4810d4a19521ecc73d039e0f8c1d182f7063219e417180d10292080407184cb07b245544de8423084a240c35285fb0b350f664d98826801f038c0a482bb0582163c161800f214e0f7406a820703ba22f45a683d90996162c5bc43d9967a2c1c385868f07b22da45c28b99062216fc32e8681174620e42cf87b30c121bb21ecc2c107b239741a78ae4917b0e8c86543dd85820524161897d125a038c2c7800f06320b8c446864917562d8c5bc8ed70262073c1e483dd04de04ec63c8aa1178622f47a48bc6917b39745b788bd19892f1e385871118d12f0e5f185c9189d2eae85981c907b207748d94b6386320b8c32582c102920b0c49682bb175604c41e4811916c63c3a5d5c2c102920b0c4be82bb001e038c01f909903ba432c1ec83a30792132c201858b178e04ec5d58c79130a2e8a5d4c7111d711e3e188823b0f1e1a025cbc0d122aa16c25b6c39f044a432a2c7c0e316120b042c78ae8833f2e1c0cf4b65972e2db42e08ba88b1f2a941a78e5083db0484171400f85860b045b28149001e004c02291b2801f2f0c26581490b1e081c0ee8bc316ca003c07183d921660f8c1d1839f03d92f1e7e8809d0c6e104420b862083db163c496897d22aa081c853826f02762f445e3914103d92f462cf84b90c4e2f4467a85331b662f5c5d9826b1ca12f5e72b815f1c0d2f462998b5d1cc507b65e389cf03da263c28684350c4210bc31b4bc7930a40a25e1cbc717852e265b788bd1972055c66148bd829e22f25b7c16513712d960a483c90b1e0c6416082bb125a0484171864b219607747879099178e2f0c5b1c4050c5a16b24abc70517d10d464ab8b6516de0d445b149578a66255c5d98367069e2f425c0c53316ba2e045c483511cad2f1e2e385c315a52f0e59185c5158d2f065b385c5172d2de65bc8bd897370b8c32680c096bf192c2d6402182ca3662007c58f0292003c01082c1040d224653984048293429c7c08149083241842148513024242ac432414986320b843258f81112243b40718b5f21960f641d18149058616c45cd8bab187e2e8c6318c6518ce0d3c3828e5c97572f1c5a44b9b975639745cd85bb20c5) (ReplayFast.packedGroup 6 0x38c86542e3801e038c1e190ca81c7003c1ba831905c60f4407182d903ba426409840e386320b8c15d862701c60e54006801301aa08a45af82e48d6f24e447b8dc0872b003c1ba831906ee0b8c1a8863307a2038c215858b072a04c4110840516f10e5607182f7063226c403d81250729119e7868e04872b0bdc18c89b105c6092400783751c4646041bb902f06a20aec31383d107a6038c1b582e5099612e4324864b0b5a1bec114802508cd0b8e071800f06ee0dd42c5841f06d60cfc18c8351072a0b8c8c0890d01aa034416c86b702920e1e02c83868d6f0bdc0f685e5127246bc5478ad515922b4c5668ac3155619743888393026a1ada486d181205e0bdc0f690f5026207241ea813f11ee243449cc96d236d24366428de71b9608e456a8ad30e222b3247bc89511c2239c80742e3872a003c1bb837506a240bc18c82f703da038c20f836b1c4619ec06b897d0262131425781c907aa0b8c1a7813b082a10c421a8531093e194437e83d91d3e23dc44a88e11c9e32cc75a8d2520a6354a47bcc8719aa35848028de2872b038c0078375072a388c0ee803f040d0e5618c82f7072a188c09583e691cf239c0aa81511989239e690814d1b4d238647088e5026a2a7c3888aa691cb2c2c3888b0491c32adc3888aba912b2a9458481351571223654f86418e222a921cac00f06ea0bdc18c89b106ee0d440f680e30b16107c2f2836b067e04ac1f388550e0604944468ef116da2254358838705ca193432b80c102660e544b688e10c822d445aa85bf15a923864278849107a0a7c4708c5716ae2b5c5c08b3091c32c245618b8116010e565538a9515520e5435b489580e62de2446c1250632003c1bb837501c60bdc0f6835102564604817836b111a00445c3901112da36c467c488d824a003c1bb837506320bdc07181ed06a204ac42a9181136240bc1b586b100f60b9425c864b0b5a119c012829d0451119e0a48b8703f60f64233896d111910ae20c842b0c0d0e1e17b8386911b383c68d81471bc91dbe66f815d1981162e20984250c0d0e1e0458fab1de10d3e02c80aa83f7107c55a90f30a69033e0b38fb70ede033a071c2c301c601c40fd824e81c7003c1bb837505ee0c6416181ed01c6388c33d80d7047e04c426282e3086a162c17cc479093d038e00783752302038c73042e3883e0b8a174c3d91d3d0b8e30384710bb240da071c00f06320ddc17b82c303da038c8db41ed839e1cf41f340e3801e0ddc16182f70632038c1f3873d12d9038e0078377039e25b2037cba7173213f45cf400f8632429c071800f00de0bdc1ef81cf039207b45cb812120c242140fc81fb01320b8c8db80e3001e0c6403782f707be073c0e481ed172e0484842906103f207ec04c82e3214e143c1748b4d069e0e1c2c5860705f1162e20c8413042d0e1e2158425042d0d3e47288e7042d0be667889791a0a098468a42e981c6003c18c806f05ee0f7c0e781c903da2e5c090908520c207e40fd809905c6429c28783e11f5a1cac1c38e7285c7429c287893912da04fc87a834e83db0c64007806f05ee0f7c0f68121111907b618c800f00de0bdc1ef81ed01c6162c1718b0b01c62c2417c80e305d22b0a438c68b0a3e0e6c7f942e98632003c03782f707be073c0718b0501c6003c18c806f05ee0f841ef81ab0392140c55887031702210c40985550a3e0c64007806f05ee0f84071872b16190b8e2c58319001e01bc17b83df05f20f8438181c905c6140c33183530d1a1a244278849107a0a7c3bb82e9001e0c6403782f707be072455c4777872621c2174cb811ffa0ba4196813515550b8e56a800f063201bc17b83df02420c641718679169617145aa458ba14e2cbc18c800f00de0bdc1ef81cf214e143c59482f90632003c03782f707c21c0c1ef81c901c6429c280858b177630f41c9813506a61a341968dd10f7a42bc42882e30cae1a222c5c2f90a020c64007806f05ee0f8438183df0392038c85386590b160c442e285bf0eee1a24850884e8eef429c18c89d313a230e461d867904420b8a35dc51f07364252344c3532159162e5d78bcf072604d41a9868d0d7642b21c3cb5d0a2e0c64254812113790be618c800f00de0bdc1ef82f903db19bc0f642f9a0220c64007806f05ee0f7c33c81ec80df0d4417c8387169a003c0378319049a3bfc038806d00ea07f40f9858b0d12170c487890d00551a2648488950055162e47b88f9005501be17c806f2021119e2338bd51749119e2338b690b6e2daa233c5bf0b8a2e8a037c387172e2d3417c90cb07422dbc45e80e30eee26cc34488e100de162c233840491c30c6433c90ed0402429c7cc91550846109425c83dc8d13243434488e0904f106c835405b933a016a3bbc3190cf20b8c00782f9104e1ddc5f3862317112e5e007888d0e6a2e225caca9b0cba2a92054c051015125e672189791cb12e4e1538a8e971304841f24b858f663bb25c0c3111ff92d963888707175926e65bd89b8904f209c5b24b7b96f6171c6664b7b974a17245b440438086026a1c3d0cb0742038c1c38427027d0e1e86583a101c60e1c20a813e96c72b7457485c315c92a765a58b550b862c92508c5b116f10e1e0078b63070d1d1e54f8a8d0a3e2aa21c3c38701c6432c1d0813b215e02fc7d684a90e8d26e65e08b928e8f0c64171866f214e))) (q (q (ReplayFast.packedGroup 6 0x71e5538aa10122179c3ad81c71c110cae5758a910a062b7a038c1cf024a003c12483c3017a0dac0cf801100e22e1c6d889b881530e841cf80a8833f0f0c4258c1a822f0a7c0e7810f011e01cc05e800f06ea0dac1bb833f16c6067c5508b4916562c1c5a586590d1a0e641348117096a20dc59a832f0f6e1f04809824b82b237ca08bc0bd00b6003c16c8117024a092a0cfc00f06ee0dd4039810f16c602f402d832b033e2d52195c00f06ea01cc0878b630b86003c1bb8b250bce0e6214fc10f00e6003c1ba8b63001e0ddc49c829e822f045c710429f821e01cc05e805b001e0dac1bb833f1d420cac14f8aa08657179c54e429f967a2d245958b0716961c4432c868d0d12213c424883d053e0cac7fe4399817a016c73a419f8bce39d2087c00f0632067c087813107aa03b2174cad915222ab409a8dd6821f003c1bb819f099a24e425d80bd00b60dd41b580c305b20ba45708ae515d62b6456f8ae308e61984346810f1c5e3a843f585910f850ba600782d9011e02f402d82211cea09a4125419f80e6038e18c866f024a0b9400783750d6e03b41e3912480e7133c0078377099624e400780e307a201cc1ba80990972132c05e819f024a100c6888d991c0a1f6c74c419f8496003c1e88319026203441ba83c3017a016c1b58377067e432c04c819f05c6107c1cc8cf885c705240d184572219092e00783d1063204c416c80bd1c2d038e00782e905c6003c19f837706d60dd426584b912720ba445e80e3083202f402d831900e6026408b82d9026201d44be90cb07420f1c29983d9027623dc6f240e395c22bac56c8ae30496038c57688490a362e12174c00f06ee132c49c8419097202f402d837506d60cfc18c82f705d201cc1f380990e0610ac08b8ae515c22bac56f80e308e6198442787c1090d10ae039800f06ea0c6416c86b100ea04c2174c2f7001e0ddc2658939083212e405e805b06ea0dac19f831903920f5409082e9083e3444214c2631ce9107e5708aeb15b22ba45488adf15c62ab4346871118aa427c85442e9a252027c1728411082a192429886fd05d1106626580bd001e0ddc49c8e4680e70c6406a807302610f7670b839984d239d21cac377127101be2a1806e84971c443838c28822f355468e825d19d9038e5758ad915d2196485640bd801e0dd408b80bd039e016c1b5831901c6009406885710ade156c1258351027e030432682e5213218fa1a8c3a1176a09241f3424b89da13a406040e3817a12d400780bd039e038c1d1811706321cb41f3835110960dd418c8125099610aa071c00f022e02f402d80e30cde0b6c1254351801e0b6c02d80bd022e19bc125c4cb0ae215bc1ba863f0786212c7e58981038310fc73240e3801e0ddc05e84c1022e0d9c1ba836b06320704071812505c9088670d8e1083f7085c86583c30499038e32783ed0ca600fc81880e3016610a42894117817a016c2b8856f022e18fa0e0c98f07b9045e0078377017a073c2608abd0632132c098836b099a156c06882d9096a15c4302811707860b741b390cb16f208845ee841308460e6208bc2c3234e0f9a05ec05b001e0ddc18c850f01ae02f409884c507aa0f441bb811722da18fa08bc41d122218fa05ec00f06ee143c7118375007e02f407bc23f0d6102f600783770a1e388c01f80d706ea124426384c5017a10a421184ed018202cc07b40bd801e0ddc28780d7098a131c2488e2306ea0dac28884190826045c0a0813f004a0e8405e4117883200fc00783750182038c07bc92d22aa2842071c413083202ce01f806d1ab5016e007837506ee43d402d9181086a1304288405b801e0dd402d81170166038c07b4117807642c2071c319001e0ddc1b5837501c622f402d811721ea107c0a0813f00320e84874852f034e09241f38ef10c460a6a07bc0b30632003c1bb836b06ea038c45e805b022e43d420f833f038203dc5468747154e2a545508a9115522a7c34683930cc21c1c85288570ddd03de007837706ea038c45e80b30632107c87a805b022e03dc0e0c3a121d214bc0d140f7801e0ddc1b5837501c622f402d811701660d440fd90cb078e0f0c0928db101ee01d425c88f707b23352059c00f06ee0dd439e84cd06320dac07188bd00b6045c260853b21ea107c0808125099612d41ca83a1078604fc12589db0a72413431284310c0e16242ed85dd0166093450840b385b6195424080b3038236c45528aa10b6e2a8a0e0ccd119be11e468d8cc3038232da23cc779196910ae35b82e481ef003c1bb837506a2016c1b580e321ea04fc817842b0b16160401f86b700da07cc01580f7018211e426846b7807e24b403d45818632388c12686b6878b10c44904117878a045a02dc0e3001e016c171c3c521950786470889480b7003c1bb8375063204c406b80d105ba460402d893901c622f4007837706ea43d425a848121961cf487a841f03c1016e02d800f063204c406b837523020b7406880e3117a0ddc87a841f0e7a12d4240839503c30e84699824b0862181a02dc05b001e0ddc1ba83190262035c8c082d901c622f486583a103f6078432984a905d1092e444858080b7038c007831902620b64171824b06ee0dd4215858b0436035c16e80d106a20e541d083c7121a0e7c02d490da1ea189421886070b1234cc5bc84b90901016e02d863c872b) (ReplayFast.packedGroup 6 0x2a420fbc319041e003c0f681e3058e01740a580f706ea0ddc0fb40a9849202a41f341f795262a3c5538b95154a2a7c54882a704221c443c741ed80b60c640928c74833f0bdc12083e68297073c18c805b0e7a052c0fe82c30b3a0f9a0a5c00f06d60c6411180d501a2132c08b8319001e0ddc260873d0446067c60c82d906d6016c16881f7045a052c33c821d0b42073c1f383a110aa17cc107858503da2af4310856f0c7907b60f985c90b7e07b42cf8bb9026a332a10ec22301aa016c0cf800f05b20b440fb867905f216843198585194616fc590419f845a1cf40e7800f06ea0dac18c821d033e04c414f84cb043d067e06a800f06ea0c640e7809905b2034410e822d02960dac08b819e843b016c007821d05b20fa210ec00f0632073c39e820f09820ddc1b38abd00b631d4098821d0402132c2b7807b00aa22f417c86210c750d461a88147029a35921a8cdab02b23562168c05b0cf2003c11182d9099612d42d08585158e2b2c1f78ad0833f0b440cf432b8e0a2b5a168c1ed1065088e18c81cf0e7a083c11684c100b6003c1ba836b06ee31d4098821d04020a7c265821f06ce2af42b7807b00aa22f431082f90c79087e05982d109e638ec0a041f783ee03dc56941f780b619e400781f70b0a087416c85a0843b016c2c281cf063231d40988201099608742d841f78996087c116814b0e7a130407b805b001e0dac1bb833f03ee0b641118b2d15e62d3c5aa8b090cc60844281868d07223c6c3dc87bd0f2a214414686bd0c1218342f28b5707463c2437d41f7843e07da17cc3c31835088e1538af283ef08b439e81cf0982016c007837506d60ddc18c8c75026207dc100829f044602cc16884f31f5a05041d080190452432a168c3511c7604ea111c367157a15bc60d83a30786188431e421f81ee227444f83190e7a073c1cf83e700b6432c111821f04360c6463a813109963b5a116c0f7151e2a942e484cb1531052e007837502962a42107c39f05760f9a0a5c0f7001e0dd41bb814b178a309c2e484cb181d052e0a580f7001e0dd4574414b801e0dd41b58ad90296003c1ba8abf0d1a198c281800f06ea0cfc188822d07261ddc3db87bd10a21a2438285c905a222f425a820f0f5603ac2658c0885a3003c1ba84cb182108b6260800f06ea0ddc19f82d1045a2bb2168c73d001e0dd418c82d1155908b6346870505f231520a5c73d039e130407b800f06ea0dac1bb833f06322efc60a8bfd06221a341c38c170e0a0cac116877718ae2ec40a5815502a20e846728d731c5a0f9a116c22d0f6d0e1e260800f06d60dd45fe873d067e0c6445e84b505a2083c6098bb107261ddc07587a886571304007836b06ea2ff407b8c150cb20ddc34482f9909e08b641e822c85a30e8c0e7852906a21bf45b0905702610b1e02d8125210908b618884cb0d02197432c85c9189907ce67c8e4704b6385a0f6c1612309071e2338d10833f0f7467c40f780b619e416840cf821e337c8258cc0816736c420c8cd319860514670406f84c6391a036ccd11a220544660405b80de131c03780d71c46003c1ba831900b60f441e1813101ee432a02dc06f1c46035c241805b001e0dd41b58377067e0c640808b3b033e01b409884c1098a12bc0d581c907aa02ca05ec0eb0a3a033a059c2c7016602f45a18b0b15762ce40bfc51d026a0e4c07580cf82fe1e143c187f50f6a128c3228776817b140459e880d163902ce5508a91154e2a9454f85e70e2236a40678d2680db067c007837500de388c06b867b017a0ddc09584c1098a1adc37182f900da07cc01f80b30e4e219c28088a281ef00fc07b419f817a016c0cf81c70852391a0e3c00f06ea01bc2628b62833f003c1ba806f1c462cec05e8cf881c71c44571407180e208b46b54071829605746ae406f81c601bc06a800f01a201c402d837506d60ddc18c8099033e071c08b8cd11a2a052c2c7832a838f003c071837715422cac2818b4a833f067c03780d5001e0dd404c807119bd067e00780e306ee073c49c4117a15e3c0c0a487b1083a108c1c340e380de03540078071017a0dd404c8d1080e7045c750406f80e202f400783750632071c098829f1a22003c1ba837706560c640e38131073201cc007837701c60e840cf83950bce07b403743958632071c098800f06ea0a7c03883770855067e007836b033e0924008814881c70c640e38131001e0dd414f839900e20ddc1ca80e3054a107c215c76f154d107e2f386ad03da0f1c6728cc502ba2a82071c319001e01cc03881c70262038c1ba829f1a060f0c1ba829f06d6067c4258011027626e420cc419124e32ea20cc15d029632e20e3c00f06ee073c49c81c685d3384412e8ce6838f003c1e8839900e202f41748cf92252071a174c00f039201c405e837506d60ba46884399817a016c0078399039e1062174c099013e004420a814105d110661bb89391ce90e66038805b001e0dd418c81311a2a0a7e01d809884971cf431f41c79c8e097470b41178b2638ba087c10f04963662087c16102ce35aa067c035019d01c602d800f06ea0ddc1d8831902020a7c29d81cf022e0cac038813105b2043c0b08df704d237b2087caa71542071c2f380371c6501c6007837706ea045c195829f039e043c039805b00e204941cc8a991542170c552439982c2059c6b382631ae1)) (q (ReplayFast.packedGroup 6 0x196438886808b131cc417242bd863a0af41f0458589ce14422c0ce83012915e633682e482df468c5ed416d82da121c0b745538ff202c224ecedb213512562a98487092a337a038c0711b3238140a28dd6892b05146684225844a0bf2232c15d02c632fa1adc27320990d3624a849d12310ba6514828b089a3cc212ac3b502be4202110c25b19e906460c88e44836303ec6f841918516399a07dc12b0afa03ec0e9418b8b26385207dc57d080604ac03f80fb09b215e42a140fb82e215f42018ec3025601fc12a80fb06b619343259019122211c41e284330322062c11082850952232c0c3852d0c4218e434184db0cf619cc24d873f07aa33bc72c85fd03622e0c1a68b708317100c0c584a8844315f4201812b00fe0d6c32680fb20320f143258ec304aa088425488cb0a5a188431c8683211508862be80fb06b6193480c83c5080604ac03f819107d211c421982551d860a1411089110c9612a446581870a5a188431c868309b6126c2fe8b7f16f9064607d9125032212a2110c22105d10d6e2be812b08ca0d6c2bcc73b03b511d68378cf487b7087c732435b880611942be80fb0a7204ac26d84752032244424f84a906b61bd41ed89b088cb03ec2be8403025601fc523892b0766136c23a9019122211c4254849f0826064401e8217176e0362220c4650881150e269886109b114e620e841508e102a62a480a91491148636882d904f640fa168c21905a113a62bc9086844f16cc7a2822713bd134653c811921b112d62e984498dd21124257c5a91e0a23c2245d1130db2124436444898db61b4c31c414d82ce05346e04487829a36f2240c2f505e2069a23cc323064a1362233c5f70c0610b2232c465180a1c1460144658e1a1c2461344419856301c3898c288857107c13f858a885319242cd44219e963c2a20fc6c70dae240a20cc40d0bd10f7621d83fd1ef10f4e34b88dc83632d6c0d88b7281e703cc254438b87161f1a1e3c44101461fa485e439b89be467a1ccc00d072b0ad477843918d5a20043a5418b8ace062a1c3c5d31d950dae1318f21103a2094768875f1dc200047b9436787f61dd2117c25d045e41ca1a8cf4f0fd221121a0c773200504de801817d09ca02d409b8762865f08e4560432d847241ca0d1d0fd03450be60248fe90cb63b82175c36111e106d627e81b50e0e21c20fbc50106ca032c0fb41098372031c38987c705da0422172c3210d0d0b8e16c8045226103e61d580f885a30eac89142c78cca0d64166424181d20432116c52107360bac84a87f710b5088e33789e883f719bc18d82e481fb03f4715410b81d2042a0fbc663059e1e8c3a487f110a2122c32286b883e7137c2f141ed8ba6113421041e1853643c20bfc02f22b1052e219906882930a2c2269070827f2f245e5834d17a5045e2c98ace81ab10bc06a40f7912e16dc44f40d795a62b442db8ace81ab100c2b7847081a316f453140bd95f60d0458540a98eda1192037c52d075e03ec37e86510951016e2a4854d1c05003e0f680a9029603dc007837506d60ddc18c805b0262035406b80d1013201bc1e983c31272045c86580bd05c6334c0f08d2081c72d045a18705168902f618c800f06ee0dac07b814b03da016c054813101aa034406b893905b2045c233836b06ee0cfc0a4886510ce07ea037c00f06ea02a418c805b0262035404c82d901ae030c0f6814b01ee0dac1bb893903e62b7c5488aeb15b22ba4071865d0d12213c3e0848880b7016c0078375063201bc894809901aa31d2037c00f039207b40a580f700b60c640908c75017a12bc25c83d506d60ddc0bf81e106ee0dd41b583d107aa42140bf80e3127233e449c833f03ee372c09d813f017e01bc27b903d1d1d07de13181f723562d520fbc1f70e222b342e48b1c83ef2c24596868d065e198c7f686bc81c72bac0718ae882ff24e473c40bd80b60484842800f07aa07240d581ed029603dc1b58377067e02f449c81491cf205fc5a18b5516722c2c55d88e103ed05fe0bf8b41159a2c1455b8b3306221c1447083930d1a03ac5a2832d117a42343db417f8e222c2459b889503ee2ae20a4c149111a2a9a05ec05b0242421400783d5039206ac0f6814b01ee0dac1bb833f098a05fc05e8aa50b922a3a05ec0bd160a2c245858b0315622394280851d11ce379c7d68eb8817b02f455585c9157102f609a8393044602f452f42239596172459b41ed8152052c02d800f06d60ddc19f83190a1e388c06b8131098a12bc1e881c907aa06ac0f6916d194605fe57f8b1b163a2acc0bf8a9883ef0e4c05e41ed883a2444640863e815304ac05441499272088a054c00f06ee052c0f682d900b607dc054833f06d603dc0a481fd098a143c3818939019e088e54d8a8f154e2e545528a95215a423c5c041f780b607b40fb820103fa01ea10fce4504c633d20fbc319001e02a41e389b08293003c1ba829e8153052400781ed05b20b1c0a5805b06ea0dac1bb8b3b01520e841d181f7003204ec059850f095e0d4429983d919f507de59d8201043e01ea054c3190152003c1ba81ed1676052416c805b04020b1c0a5836b06ee07dc5c38e3b043f131428780ce83ef02cc28784c51835052618c800f03da016c10082c702960dd41b581f7095e1314054807b1c76052402a88bd0a662d7417c83e7073e392410eca931726) (ReplayFast.packedGroup 6 0x28044a589f5140a171c38389e7099227c207bc0ed002a00a41048e6901ee079453389a30552387c0f489c483cb39a438a870914ba29ac26485c7164d03de4b3870912d5034644d805b9cd200a400a821303ca016c068858b0416210433a80f7033e09942db870d14d60ae6349890284cb084c0f280d10b16210444f419f93fa16dc4fa40f7842603440f2858b00b600a400a820b0b4a0ddc14082b881a3016c0f282130b4a0434734860104f6067c33e85b701ee0344533846f0e2618f414089f4833f227c132819f03ca016c0fc827b0c02084c73482c714ce26ec38a8359149a394c26483fb14250b1e0f283b30cae099402d81f90c02078c10985e51cd200a400a801d004e16e42c18595102e1d2416384c911461c5439342c7859a26bc14cc301058d09962d281e500b609ec086819f0c7a0a040fc81e3042627f44fa85b90b060992140c2990502209a132c10d0bca109420d83b30cae19b42ca88170e9209940d282990c4109964d589e713d6099426788ba833f016c13d81e50426043473486250a9e0c241db819f06060f9407d8efc859b299c2dc8a1e833f100c77e888281ef16dc526871114cd016e109805b01ed03460cf80d11425067e2dc82d280b704340f2824f042639a4192824d00b6189407d84030a9e067c16683bd060727d42dc89e6859b16a4705405b864a093417b8faf076619b4324865713b203b4127805d0b4a39a42098015003a106c013863d104e1bf4795830506aa17044dd805b01b62334166830300de02c202dc12b099a016c52645c18b7226bc2d188bf0256133402d8a0e8b47017400a80270202036c7d9830286ab28242dc8a2a860b0ecc336865701da093c02e8015003a106c01380751de2036c431887b11160c0e18280c91b2e34c4085885e859b26ec51588cd147e0c142f341e584260434014801503ca180416685bb0b7e17045338a63142603b42618209137628ac181866506aa101425b84cf00ba28fc2f388cc86ab16ec51585c11426299c21184130c4a11bc2a78a4d0a1608c42d142cd92ba16e42db894f12c6130c076894512a6259c2118413002a009c26484cf0a16256406d88af09fa03246cc41e58426043401480150b16081c16681e512ba16dc4b180ed1e82107c4a2832103d6252c1aa8e2483cb16ec2df8a6301da3d044dd832103ca27d41558e1e859b25ec2dd893e842717fc16682130961179e064810a86c70a9c72242cd8bce07f42cc81e3057241fc2fd85ff0b4a39a41f683eb0d72209c79488731146227c43d887710fe196433f83631e361e7c16646b99cd2187c45388a30e0a227a2f3c10d057241fc2fd85ff0b4a39a42128413002a106c2f386b90c420a6422080f1813a03c46848d0304b233aa35cc2811146227c38988828bcf0fb42d0867921d60ae483f85fb0bfe169435c8e690052005400e80271146227c389871111061c9c2f385671e011ae6212841b0c423ebc18e83848d13286c50f870514451236246898c8a9f16a4746410d821a189c15c44b18d1221ba1cac5a91a2d0c262d48e92857316a4733410d821a17ec2ff863307da189c2d682b91cd241fc161820e857329c47348015003a25841098a6d0b921c4450b8a5104771014265807684270fb401480151f6219ac2d0410d87da189c2d68e690426298408682c1057e18044fc8961041e29c42e38715142e1324528410d802a04341f686270b5a084c79f8a610c66162c4bf823b108229b42e18a1719ea1014122919a847725fc5308029002a258410381e7233633aa109c6330c4e1094209823b0c0e0e54109423b857218cc313810d0c020c2411d43c3899e01da184c029002a426410384051946210450982d38b6e286a15cc0151e7d08ee11d897b04eb466c67a423b8b7216dc2dd82130492101450d89d9129d043600e841b0c66189c086823b05723bc4109420f841e29c211dc6270c6609d411d8ca284eb09d42128413083e181c1f685a10cd6189c2d686330d72101411dc249042508a64c1897f0b7e24fa109cd411cce3b3472f410d84ea1094209841f0c0e189c3198029002a153c7d8820305a60fb42d6801d0d7a04341fc8ed6841f29b438989f8821b0fb42d6810d14e229dc2df8966821b01740f183ed0b5a0a947348229143629b44b18213041e27f438a83090e12295411d8a7b1ff212c42658791126a29144698f2d01d606cc08642299cd21c4c10789f90b7e252a107c029003a0f4410783c304523c7c50546bd880a328c35cc94f143616fc50b454f9cd2091483f82c3080a328c4f38a1b0e26287a02dc05b1d32153c70246b782f6371a346c2611cb91a262df889e8d07108c20d91208843232c4a54395803a106c1ca43658846009c47a83650842280233dc17306a119be209801501351976651910e8ca708e417c459d9da622021a9c8f5139a0d4c500414d829a1d0c6cc44658b3a11940af816302b6330a31dc5a914c9181672e825f1c9d180e13181490516000477445f79bd21e9a168c32305a10bb628d87b31e2e42541768ff48bcf0c7416188548b671c143458c548b3f0ddc39a8315057644f22cecd6908ca32ec0b48ce08b2319ac2cd448d93461c4c4cf4473a2320094091446588e636542328d0a88e735a466e439f89e6115c836438d87420e7c05742ff81ce0e3417f410b88e6042c3e2848c8b1f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c451789c101960d5c10582c31b2507ae73481a501a205b44338023002a009c4fe8a050e0a280434c83711ff626ac07089eb0672032c37288b906e609944fa81eb12e505b61a1896881a3069473483ed07d63ca43a2816d0632016c4fe80d114010c6643380230846104c00a802706e219cc070850d0dca0dcc04e806d1a5a033a184c09d00d905b61848ebe826b27342118413026a1ddc6eb87bb0a261e040b681ad098222ea184c423004e0504184813c83230644389870d14fd0c0e0d28e690cea0ae4502870b13e2009c433842300460dc40a0830285c3008c1b88867034a39a4209801505c21b941bd82d906ca02740e0870d12e50b8644186750572009c211814108260054386834313c614241a280db06320d946e7843f05c2108449d43658cea0ae4209801506f60b6404e81c113110d2e07084990553005401380e10ce606940118e690dba0b6c3498343055227c219cce69034a219c19c8a050e1627c428489eb01960b0c6c9834b06ca273219cc6930846104c1f683eb004e1b24481867313d6143406587211b2604f41a58339139901c673483ed07d61c340388673093e14241a1869311b101c643380230846104c00a802708561b946c283c90a9e033c04e8373028201c22a7c8670846009c24681411a5a1d12246ce6102a236f2215c8671cd2108c209850d058610ac6c983b906ae0d146b589c9134e15843a2442b8846009c1e48721027a0ce4215843f134e032c4e9443f868a266a215c91f019624a21e4ca3701962722063ce6910ce06944fe83c90a1228bc01183ed07d60dc44ee8345085610fc46980c70d92364a21fc67507da0fac36486f088570054013842b01b50dc633a869906e21b7a215c3190cea0f242118413004e05044ee834506aa0b846e78135126a10860e580f11bfa20ac0a38d0886ab104c00a837b05b202741aa441f802a009c070841e841728bc01186e510ce00a400a80270dba22e433a8a6313820384065841f06e6082c4c181eb83d635ea20fc423082600540138141013601b21e4c42308260054013834314aa1a4c48186730cea14340708a2f138213fc1cec0cb1b310e3e1f690d686c70fb42c843558382260a1a1c34314ba1c3452a43438e2e1c3c53d42c387da0fac36442a98e162812140c1a5110509964fa83ed0052005410488cb0b6e27e2103c6690d261b720e7cdfb1b9205146c841a5804639a42118015004e06943378265040e0f4431f82a906ea0db41bc814122da0b0c0e780d905010b0e211916d002a009c161834300d90b0e489890f0e222412154c023034a081c1e88e650cde0d8a103c0231cca09940d2866f005200541aa82c105860aa4103843f130624fc2e2897a86ab008c7328265034a19bc734835506c7087c43943558cde108c013837506da0de40a08015004e227c45188670e0a125445380d9063e2152184c5290e890c1616d830380da15cc24a42db802a009c06c84c101c109961908f41034a0994172866d0826108c289866f004e0db40a0801501da0384140c06d10cd0996172866b01da19bc0118029002a082c0e08872834b069420980150582027401182c710e508a61f68264834b008c0d2913d064219bc14083ed047616c414382c7045106961f6823b0b62008c31c8281084a106c31081a505a712c444d42cd8bfa219a140c3ed11960a041618638858f33d41e48e5085530fb4014801507d2166c16d820284270e0c1ce83e680db053403641e78ce6127a0f2c1e514fe1c3c52c41e58e2a1c2452e405b80b629dc38b8a58832329ec3848a76821b0ebc78a40f783223502078c0f11d020ef46fe40f1876e0ee46fd40d18e2227c202dc7130e2a2952011c10d07da016c06880f70c0217ec07881e5004617142e18a171196253a078c3ed005200545368a63130616b4465861b12c6081c4cf81e7054e387a011c0f70bf6180402d810d084a104c1f68029002a008c20d81e50b8a084c3498975083e265c10580f104cb18642d640f188260054078897e842717ec3008e6904261c3438581e904ca258452882a908de209c31e42a9863a00a400a859f04163eba132c3ed0b62107c11dc2f31df5084e1f68a75119625aa0f4c3ed084227e20f2c5fb1cd20fb453085ad0b62186420f82f305ee29ac1f0870d13e903de068805b021a39a41f680f7045607942d685b10c321894109823b0d1210140f485c514ce1c1453541e985ee0bcc7348015003a29dc53d870903d227f211dc5c70b92298a109c3ed021a016c06880f703ca16b431286190c3616c41158e690bfe08ec53b899f14f6260c15387091d0a27f41fd8213143508ee1f6810d00b6034407b81e50b5a186c2ff85b10c4a18641158e690b921a24109848d06c61102109c40505ee0bcc00a801d03d329cc1f341e5845639a400a801d14da29c42e48711142e2944237823a81ef034402d8e6911360fb42d683ed119618644b189670e0a25aa068c10d1cd21094211841307da00a400a802701da03442d688cb0b6216d430c838f0c4a082417982f71e821a1c30386570cda03dc0f283e707c245ac215836d0282038413281e9128a254c10988e283d30fb42d685c703d2287c4e28a33099e10142d188d684cb005401380e1145626ec4848213829a032c66041e9802a0fb4465801d0b8e22444d78a0911f207a42818e2e83cb) (ReplayFast.packedGroup 6 0x3bfc0f182fb0262030c09a84c500461c0c0148015003a009c393888b037e227c1868ffc837f20e441d8f170a4e07a209ac0230e06227c09a887b001e220a09ac3072016407a074c41301e6106c23880230c5e117421180e9099e04d40d0912b0972131409081bf1106227c0d580230e060c3434088431026082c1c5835f10cd082e01187031332264c47585030ab106fe01187030846009c39583d5039219bc09e85fd122e23f446f822d120103a60ed802307aa03a40df872b084a108c352841307da00541f580270136144432a8d57059906fe2118027028103a601181db07aa0f340748336830f191c10740e983d603cc01181db063a03a4395873b0826106c238862f07da232c1f586490b3609040c3820b037d061e211841b030e14d2120c02303b60f341ea8334841712a417d88e8837f290c52285b7147d03a601180f30c5e076c39d81a1079a18a40f5891d01d106861f686570cb219842cd8a6281d3008c07981db0e560fb4465845d03561cec07481a111b6146c46441a18342008c38181bf1072210c3d988130416294452e89990d16083a105c0230e06146c2ac8501122d068653d851b14a903a620d801d1de2008c0ed872b0e760c740d580f308ba1c0c1f688cb03d6227c07488d111b6082c46440e981d206840dfc3130d01068641c88430f663c5c40984a30aae19145288a5d041e2662084c681113d041e3328659138103ce01187030052005400e8027020e1b9c0d080f3021206ac2bf873f098612dc393888b111e146c27e81a5101e1552084c0f3037e068408386e70046108c2098029002a007420d802702121cfc39381bd098612dc285888b111e14bc27e851b1c1d04260d0888301e606fc43180230e7212f444f888b0212219a079c10707da232c3738425002a007420d889b110e197403c80f305a2188443b860d07f63a6a079c89b0dce0fac34180f307de223a0d0c02307da232c39d826500461cf439d831d020e1a2c38183ed119600a400a801d004e10140df805d1136227c39388630626163c41c88430f663cb40d0820f10d621dc15b888f048206ec433420b80461c0c1f6820b10b220f480f85b7116e23340fe86790b41082e34580230e060684455820f1166082c15b8609118a146c375420f8c1a1bb2083c023041e008c1f688cb020e229c3928729037a06fc13241bd8052005400e8027037906fe03a8404820f06fc45380230e4a1ca41518281080a01d402e8029002a0074013889f11061c9c43b8863061a0e2c2c7833f06ba0d64421887310f63cb40fc831705be030c083428180461c941f688cb04cb226c44385bd113d06fe0f5841b003a3bc410c81bf114d06f64418727037a218a107c72b114d082e10c893c83d707ac0118413002a18c431a82bf0cba21cc04e8245038107ae011820b113e07ac31a865c83d7005400e81ea8417008c33e83ed0c5616b416941eb878601ea0f4c4c50972222c44784fd2152404c43580c322e507962138760837f0eb47c841a58e0e0bb2084c35f0211068638386ba833f114c7df4135843226fa068c42f12c9032e3348588818f0e8c39140c580b21fb2038c145037d016e0a080b2804739a401181a510ce016c06380710196034409a819f1cca031453f86ad1b3212fc1e440c59cd203441408867019601c438489c50342031446b41a180b639a406380d1034a13340cfc1e5140a280438389f081a303441f683eb0d92016c33480cb10ce008c2118413002a009c36f86990282026c0c8c191090e34240a78cd08323364c6ae81531981034602d86690196219c01184250826106c37286dd121612346c240cb80e2016c00a80270195031e02d80ed00b6005401380c70197427407040c7834a032c06389ab1402016c43380231cd20fb41f5813507960dfc794866d13d6140c1ce40cb80b619a415c40c780b6008c2118413002a009c03880c7098e144c07080d110ce0054038802700b6031c26380e1138a28cc0658d84818f031c02d8071002a009c06c8135004603460688e64826b108c2098511097e144a068ce690d5a219c1af8071034a008c6cc89710a9e0e140678e0504e60ef479240c790ce01c400a802701b2235c4e280c5818a3612038c0ed00b7227c09a80c700b6064403886750571016e09a8e690e26031c0138867084603440a081a50046016c114866f041e16dc533838f060904d6063802710ce108c0688141034a008c73483ed13fa068450083531cca08a435486ad0e22083c4f8813512460ebc29486fd0c92166c0cf41a1834a27f406382b90ce227d42e285b703d1064600a802705c20d2a063c02710ce108c0688141034a39a406389fd140a1c14500866f03220684154806c834306940638191135627f47348a050e0a28040b68015004e14240708338832339a40d280c70cde27f4502870514020b8418140c79cd206940b6802710ce108c0688141004600740c880c70e1a278c0f582c3087e24ec2ad856f0ae618fc31b89fb034107ae0f582a900e107ae0138867084603440a0866f05c201b2063ce69032206940b6802710ce108c06881410046104c00a89dd068a031c16181eb06f60d5418441eb87d6107c33982db093d031e4338023002a009c37280c70a1227040708a2f0196364a068c867034a008c7348015004e03440b681eb03221a641b88ffb01c2)) (q (ReplayFast.packedGroup 6 0x9f442287e301ca1f843fe843b08ba1014125854b1cca28947288c9504724474034848302021414167d1171b79092e6f88d4110fa44a454c8e5102ae36f204cc0ff013107a62c98231205a001c2e782b10cbe0c1c16783bd143902660f48e45108a1f9c3ce8d41008228d404c828904ae0ab41158f52842b01044a68a3506a602620f4c1e906be387a0f4c45d020f10141278ac70472041a0eace1502471f9c3ce823120ea3942089cd3f1a8607a463940ff9cc23ef4089821504de013c1b3835110be3e6c01181710942169407f8289009e11740ea8df10fa221746de90af0172434450181231a1a3aa420e842705fa0ea4310421582263ef41a288450fc21c7c3fe835102e2092c716804f01860d846f8854b0fa2217410a859305d239421b0c11d053e0b040e843459f7a3992125c04f06ce030c22e8e65108a0d4442f8f9b00461f843f3817101d60e5c14485a50b561ff438f878d0f3a1d040ea8df10a961f4442e82150b260ba4125830d84ba3912125c5930be217ac2e8824b1d1a1bcc744424b84620ac400385cf061a12720eac11d03a6092c0e841b38b2638d2089c36104de0d847de804f0876044c6f8854b1ef20f1c42e87df0fc61f2c072851502e21174894804f1be21f442028363068a2c741258739161e2c8c0d985bf00d1044e7de8e45108a1f8c07287e70f3a013c01185ab0b4a3e6c144885f06a203ac0b8836708ba399c64a823900d204040898411082e188431f872b0e520752089c1ab0082030c04e825702250d8670a8fbd06c10d8e65388a119050d8622e840507d22c7c2c98e6486bf3ddc64d411382260ac21aed1471ead0d5e1fe8ca48633115418c435589e20a021a9c25714f90d2e1e58ea4868b0f941848b0e868709ec819433b993e2bf46c9433992b6188218cc4f10bc20a02189c04f195637741fe83dd1ef61f443f181711d5203942798afd1406367a174c6b508320ba2188d1a513f50c261708e4f0772390a182c82119550c0e273845705010bfe36a8f1c85db10344a1416384ce1ad40b185ee846709cc14f42159af636dc4508e30835b0f743ef8ed113ca1f2c811821507fa10ec7da87e301ca1f843fe8f7b02ee05e402787d10a9600cc7f48d8f046606b427042e98d6a2352170c3b523190b6e0818f8685a700a46a842cd84fe3b8a161c0871ed50ae615084f8802b0054233416f802a05ba15bc01507a503d600a80f481f3005407c42a9802a462a07ec01501f9066600a8198842f005410b421b802a086a0f8c01503e10a8e00a8a408543005434b4299802a3bd214ac0150c390a0600a842c80570054015421388e6084c1c242658eae4302120c77318d508b635a820e84533d447ce420f908a164c89f420b940e175a0fec5a50de507de1d58389054106f62c98231037907ae351833a8147012c27387c90abe296c0b884a101460d847da4137829e04da0f4c0330ea506fe0b58294837b17c40038359056106d6384870d16a9069e28b817b100506862e982e8830f013c2238a4f000a37320b6c64f085104d61bc8286823700544aa91a30df9044e18582ff0ee104261fe8edc804710ec0118844820f08c464740e98462324a064c14717ee4412026c447009a3d3c4f281791351026e7f581131ed901de07084c501b101d60af826b012900a607b89e4804f058435b40239ee20fd200ac015004500761bd891a802b00543998074802b01dc4418029002a00740138727013601d408d871701d1026e734807501361b04365890281370054209809b019103ce1308df6819301dc03a8015004e041c0de81db021203cc33986cd0cea355c23288a911fa23bc0648d6a81e7042403b810703b601d443383ed07d61b0c0794109912639a403b810703b606f403a8015004e05b438b818701b603a4387807502120ae40d08917146e0f2409a41a1884a104c1f683eb0836088c15c8655121602cc48b41879cd201d4339811a82db01dc441413589fe35b2084c07700ea0ae40b64107820e00a40138015003a1c9c084811b1cd201d41f683eb0d85046e03b888300ea1c3c15c88a6821301dc44180750d9a19a47348717113d041e03a8423004e3d2c083868f10cd041e4c2886681e7195421180270d321b040a0898481d319a444f407780ea1cd4011407580ea21bc03a80e9002a007403b807b0996133c01180f30e7e08a416940f380ea005400e80e900ee01ec25c811b025e04ac26784cb1146008c38181eb0e56003c083810901e60c4434088391076206c0c38135136a06944e4418794762974116892f07420f7c19f85b3120904d60fb8901034a245a084c075002a0074074807700f6131444540f380ea005400e80e900ee01ec267889e81d30fb4011865d0c5e18a42d6889b00ea21bc2dd84b106c6225a03ac8a3004603cc2bd841301e6106c238840301d201d407980230c5e07ac011870307da232c44d888310c60c7439d872b04a6068444f88a704320c4c340868b030e21da074c07501d2104c079841b08e2008c0f584230052005400e802708061e9408484c30e4a12dc39b852f05f6086477881a7114e218c393888b036a21aa084c02301e618bc0d083ed119607ac12781e30212226c43d889f03fa16dc44b410980461c0c1808299118620ec084407581d2104c079841b08e2008c31781eb0646133c03a81a1049e) (ReplayFast.packedGroup 6 0xfec21d815509c60b0c8778001000a008c7eb81390b4e1a441c9820a81d715fc7ba40a99c2a03ac0548e670c4e0fec2048e6481ff14f41df40eb81d6096c72240eb87f600dc7b640e99b92364464d8dd31d0d02a670a83fb1f3a1f843ab84011d9a02a46b78e44819b00447a540a989663502051cfd702e214ca04ec1551d0d026607b80a4808310ec1fe802f0073098c8834007800e00e40a780410072001c21b8d7d08ba0264188882119563ddc71a4041800e0fec020403987f600e2040c2611ca101368828dbc8073001c4d08081000e10dc64d80391be2010c07f4039809a020401c887d1a85020600384370086001c4d0845d020d01a611c80e8809b001c020c03909da0d440b8800b827a00444d640079cc20274034804d000e002c6f88e45087628947288279053d002e1fd8007009a44a4020808110fa35f420b8d410bca11740278d851f460a2407b80231ca2169435a81690de6002c731404d809a0276137800680d3117c003404d808236147228d811929001e1fd80068017137c29e879b2075001e73080070876002c02680691be2152c7bc87e10fc603946d684b318e63f441198e4b1a9e058c6a34069800e027401c404d8016001c01c804100d237c469f8249009901a643e8d3e8017001c01c843b1c2a01a404e8df11ef2002c722803b1cca433c091400b8016391204ec87d1a8101a670a8039008210ec22e8405049e044c43e8df11ef21f8c0728dad18fa326c0ae823116cd01366bd812b191d002e2c9854b108a1f9c3a0879d0fc21c7c0f4825d046229240ae820f1d8a0ac42e790c50d661aac2ea83bb090a29a43404007807201040038df1001602747508439014602a47e8804d00d23a8c79b8ca481533a1c7a38ea28147001c0058df1013a3a8421c804f00720a8c3e88e9e813b013c01c813306ce028c04e83131fa23ab204ec0a3009e1f4401c809d035a399421c82a31fa2329a051c43b1ef21f7c768804f06ce0284169804f0fa200e473284390546398a04ec04f0fa200e47198439054638c2034cda50b9a01a2026c04f0fa20d9c71c82a31c79002e0038df1009e010442283510fa20d9c3f087df1f46217c011817902ee1c7c3a8878d051216942d5804d014638bc7518e9f1b320274152800a8147013c01185ab108a1f843c687510e3e1ff41a8817702f2217c7d187df06ce1f44020854b01460a9470a859300160ba463e82331b25028e02780230b4a3e8c14488450fc21c7c1b387d11c2a398c733809d8bca117437985d1061a3b12026c007108a1f8c0728df100823ddc8c78d7a800f013c003804d1af23992026cd7907d20104011809d1af20fa473080411c2a164c5508d85192a05a4026409d908a1f8c072845d00ba3ddc2028d7b1eca2c7a026c2331ca1001e722804d1cc2013c01185ab10be21143f3879d0fc21e3438f8fa306a20e5c07581ab0876385412e82310b2606f4158800701520c0478383c0809b0134020809d20aa387a04ecd8120aa35ea026ce6522be325201cc09d1b79002e76880390b260a340268793020a0b2411a87f503de002c76080cc813b062c051809d059a04240a7c4371055042602e80411ed2042207fc0411eee3da46bb409d859a03fc051822d031610dc4158437042a21143f0877b0e3e010422e8c7b18e20c144f689fb02e20034525809d1916103412b8ec481ff19ec051c22d031637c416680a301fe053c6a088851cc5053e04384e5223e399a07fc9ad001a27ec6a040a3859a37c40c58437013e095c7e58241134208b411480a301fe15943538fdd1ccd03fe07f845d029d028e114822d031637c44d08241059a3f2c07f85e508761174051814f860e395a07fc0b501fe053c72842678ae61342125c5df0915028e21b80891e86115405182b70ac908b60c589a108ba1014125822d05b6099a116c22d068a390c8178e8a868b092c22e818b13420c1e20282db829e2a62166c22d1c89092e11680410495099e7e58d791cb1092e6c18d791b1507a621d84630fce1d043ce87e10f1a09740f44107854a041a116c041045236046c24229831607f64d08c9483b3366465280310ea63a1a0c5c0811cc104266ba8f7718f50206084808104de062c01d90451cca076470a82671ca1076670a822d1ca1075664785931951020608480811fa2010422e8d5d190609f48178db71b9e0b2c2028af9046e410c5634081821210e4415810908ba3f442028277008240bc56e824108ba101464a8081142a385411b8e51158e0d2488841099c8a36f40848241108a1f843bd8a5702e236040ea81d91929042613e8108825700c42a582da81031dfc3f2808082133914120812b021236f442287e10ef6295c0b881d503b339946a08229114a399a0eac43b108a1f8416185d10fbe1f2c22e8f471e663e6c28a8e67051207f4731412b848236f40848e15108a1f843bd8a5702e2054450a84e308721f9c3ce87fd046204ac6f882cd03a904ae01d8439219e027412b82b107623944095834711f60762084cd81191e21143f180e502123252120c0411b0903fe027824080d3368c7e88c7e8083275c1fd80ff00d2010410ac2491a81010613780410317117420283e9163e062c732409998e63ddc69f404180823cfa034ce6101fe0264722843b108a1f9c3ce827d00d2350410a91291be239945128e5080d3))) (q (q (ReplayFast.packedGroup 6 0x220204dc07507fa10ec02a8075020e220400383db00ea041c440825713fe0ff4054884d00ea01040838d8500a7208c24382131be1010673080a901fe0104136810700ea0ff421d8053109a015607287e308c5014e083807500a6059c6c24041808201d402983fd0876041c7c68df101520154829809a80ab01d402a805281ff041c020807500a6059c1fe843b1f1a37c4027812b0a7a10f480a87df14621f8a020ce61020e01d41fe80a908763e346f8805302d605540b380411a8e34e408e8d308083041c020807500a604441fe843b1f1a37c4017804b0152001c08f87e301fe03947e9887900c6095c1158101058e0f4489d8d5f0299047e0aa8461087a14ec09583d11efa075c0c18dd881ff010403a83fd0876041c7c68df100a605ac088804b0152001c3f087e30eae0394440887904ae08ac07f829310d20b1a088c04100ea0ff421d81071f1a37c4313805302d6055420081bd023e3a4a07fc07507fa041c05481bd109a3a4a03ac0231929010601181070876010403a8e871d2232941ab825f005e441a03ac107008201d4011816b193e464c7214075820e211c0208023020e326c64f825f04ca0252020c023020e02a403a814f01fe059c0b081551be205a408880410137048404d416998fa01046c840ff820e01d442380fe829f3a1c0208ca481ff008c083843b08ba326c65181ae80eb01d402a8e610046041c0548007087605840aa8df102220ff4017811f029e3a9c1ed80fe823f0ff408380a9087609ec290884d01ca1f8c2308549023a377a088c04518e6320c0458183197a02e488b841d0662044408f82a90aa5015601181d9020e059c02a91931b210476090911680eb008c22e840519462a6202ac023020e31f41328fb680a7211c083403997f61e9a011c039020e008c05482450bca05a403a809d1ca2057c0b581531be2047486681ad134a01fc00c805500a6375c4ea84bd03090276136917480eb05a40838023007202a4122843b013a01d46f8811d02ee01fc72883f904d6160203ac09d020e008c03a8169004600e405482450bca09b48b4904103be0d4433b8173207236f20b4c107007202a4122803f000e02740b4818b02ee29cc7288191003205940b58d9923420d420c5c1ef02d105de01c804f01520914434828922ce3e8a03ac0751ca105a608385191b09027610a8038813705ac0aa8168807300e40bb810700ba030c04d809d1c8605ac0a980e8813b00e40c5809b0152041c0bb811d222e3724899809c831737c404d8023020e062c721807584ca01d20c5c20f009e026c1fd835103161f440b8817300323a248688dc8841f026c0118107108a1f846a1875700a2062c03a8e428317026c083807d007202a401f817702c2051c74389871b9105de011843b020e0fec003821f0b01041616c8fe2813700e404d8023020e0d440b888450fc21d5c0c58e61119e04147288fe71b79026e10781070046098c1fd809b0b5205da107c0390316083c00380a9020e37c40af8147045308a47488dd31b9d08a60929133222e071a0c5c039041e041c27d818b0151026e083843b0135083e011843b020e0fec0d740398046041c01c8d91006a041c003843b07f6087c88340398046041c21d8d85006a0fec01c41ef820e07a66f881591b0906be1318580804739940d7820f03de04140548245035a37c41248023020e07a40af8ecd1a8d083e72283fb0876041c011820f1ca20d9c12f8001220d083e05481af226607be0f481af0152041c0c5ce6102c205540b58df11b7a062c72841af804607bc1078229015218241388249048a10d401f810708ba06bc0ac84871be202342768a73003224b4896845b0be60a02114c023041e09247668d2e841f07bc08381e91b0a05642438df109da34ec1078022842715cc4e5420f8c12117431e420b9a660a020f7c1e91b0a041c0b38e6083d3008c0d7c10707f60d9c7ce80011edd008e01181af1cc906f675181671b3d06be3138e66835b12644d2417998923bc20b1c1531bb9053e0b0816702aa37c46ce8f831bb504ae0b5816702aa395c8cc8d92809b097c72840239cca008c72283fb108a1f843ef87571da21f2c0958f4f02e2013485f8df0809b3d3c0b881070f4e01344678d848257041c054843b029e37c40bc81ad02c604ac6a8894d048e08fc3d090be8257047408380a9087606bc883800107e6128409541af84ae097c2398d451a8d06b6083901b02ca39420bcc0a902f237540b14179886a041c80d848721ce023427682811cce11646a041639b3e455c698414f8f4e053c728825f02be16020a7c1ab029e44cc6cf414f84f61b6c2ec8623029e16642cb816305b2084a0b1c4351a62263c0f84105a26602a2011ce6502c637c40bc8e4507f6013c08380a9108a439c7cd80230fc21f7c14485a50eae3b447a78e671cc205c40828fb71b7a361450190af023a107488b83388317047488b417982c637c40bbce670152455c6a041699b92445c721416387f6041c7f587e10eae1e9c6c281251c8a0fec7f587e10eae398408380a920fa097c7288105059d053e13d91828273147458e412b8ae6457487284990d9e1b5416b868709a9048e7e3874d1261044e2ee835482131ab438c871b0b6e06bc17685e8815302a4083c00719e904161fd843b02aa041412f8580820b21143f0877b0eae) (ReplayFast.packedGroup 6 0x39941df83bb0782010414a83b9021e18a47308a3d1cd1043e2b1804f088e06ac08784511b223a1c7db8035030e1d743aa875b1b8e372429b880b0f961ffc0b884f30c5214c429a8e4f09421b9c08483f68773013c0d58295021e0f0c13182c902f6398a14ac42f011e0ee427383db1b0a03240ac82c902e241dc14a808d1b790f0e6c885f71d110f06020901d19e90efe3168040877706c402043b9809e36141d5c5f71cc50ea607d8df28497092c1b841d5854a093c1f481d5190631f41188fe4874312940f58280873b19348b741559b8639f40aa84e30d5a190a1cbc59307210d4e1a981da871f00bc4f7823912ee3fa21b8c08d09da0a021a6c431221109de13b8fa685730ae414042dd854a0b7218cc985152d0a6618c829885bb0a1c16e8ada866732ac6cf84071bb90a662178451011a13b405c88cf20ba199c14c833321ba0d341c780dd223615d41b843198aba10bc228808d06310e4e2a28ca086330c641c7c4ed011a0d347c9438b805e373217cc44f05f10e260478161038d0d9e145832e812f097c04b426184c20cb21b2c7dd1cad0d8e271804f0fad04262a68108834f1c0c0d34361806e43fa16ec2a505b906a617981a881fb007c07e43518c6601020f8c35103e10d7e3128040836f1cfc0db41a78c12069a1aec5d319fd04360f684dd02190d6615086dc86af121c04842b38b520aca1aac29d15e1024e64d809319510d4e0808171005e3e121a8c43100810d262288040868f1b9c0b89076868b0a2c476874f22f90cee2ae858481e70a2c6448e0d1bfa28a407880f30f2d0cc61988530821b174c145804f11da184c3b286e70f9e401c29740c78aee45b408680c703ad001e00385508673001c6df4337800e39c219acd191a060edc6844331821a14ba195c539105d0c4e2c38e2e8623159c7e1430f9f76047a186c3ad15690c1e2718cd0860b017c54042f989e60a0206dc23901b503d67c18dbc81b700c417c400b89da002a012c5731e2612640909143008a231c06d81d3131600941d080f4837306e454340a58e9e0292180c12105b5033621b84ed135a033428842ff806600c46bd40a3828e27fa004c4e30106174c207877f0faa20a43e685a90fae34dc307800909421b9c05142ef8eae1dec8938f8885d31a84174418b866e1a840c542ed88ca2a9a166c26b059906fe13581be85d31a8c14042cd90a610340df409384c60b3404942dd907e33c467e42db8e664192169c6e520ae1b720f3c1e70ce645ba167c28b1ced0b36161875c837b0b740de4021859a008474842cd82d613aa164cf5f01290b1e1ff8fb4858720b413d42b784c63d9a158ccdf0f5e37f2154d0170eaa3f9a153c3db11010a8e0a28d6283db07b44764163889600bc0b14071820601c20dfc16b1dca06fa14fc5d31e310a4e0178a6e81fb009407e428d8ae23fba13dc5d3051611341b586030b7618420f6c76b03d909e62268f2e84e3129c37c869d050109be0038e6c84db054c4ff40998092026210dc669043509960038e9c8317062c19a808d0501096622284ae81fb004407e4255886a0bfa123c43512e9091602280da8483097c12a423f8e060f2a0f6c08503d906a617d910c833302340cc40f581ea06a211acc1f18021c2460e40fd88fa03f20ecc1d9164903f607e84a8822304446a68e0702e63762088c1111a6a34f2119c9510e0e1c445fc422d928e45c4880871716ad087e5538a9f0e2a2a5a10dc0ed0766081210bc641154d085654b8aa50e1a2aa2109c47b08ee1352108cb91171e1c145c641b5a1be06d48818b14841f2b541958ad283df25444ab8be483bf0ebc08d41b7817a06da0eccb230e0a2c9a0e8caa716ca2a7a0dec49b01b906de72e81afa2e2437a05ecaf7017a0d1c1ac8af4835b39440a9816b1bad068e024844b1fd2196c052419184b239420c5c6a3066d06160818049229d05de1d78fa082d305ec0af811c82c70124013414f834602aa0a6c7890f0e1dec7688fd8823f085c126411d8a8e3cea088c17b11fd041e1de854d038503fe0038e6a81cf1944324849e81a7001c73740c1991a390a054c1df008a022c06291550412086c069835c813711fc0604075803204ea02ac00719ed014e0038d4a8083001c72f402384d63952003c07504ca014c03a83fd08760154083802300ea22042f28007058e010400380a9020e01d401189ff11020ff4025802f00c6040410f8257109a35041e88d5f090e3612020c0a9020e01d401189ff11020ff4025802f00c604041358257008237c40a381e9008a21348978dce804701d401183fd036d008e011807500a70ff421d8463020e2204017804b07fa1f7c3f18ed101ca27947a7887900c60a9c10880e7072e0c3c17784011d8d008e03a83fd08763a0c03a8107000e27fc440809b00a60b1c03a83fd0876118c12b8041020e1f8c072802301fe37c46a080750082041c31388c10802058c74940ff886a057c0a38dbb1b9d008e03a83fd0096041c0178063020221e411580410152001c0c880231be203fc6a381651a6103fe8a28183002200940e883d71a01008e03a804b0046041c0af833a80a7026c732807507fa10ec313805500ea041c440825713fe0ff402080a9109a014c03a84011b3d026e03a810713fe010404d80ff1a86390c0af815302ca37c46e488c11b2103fe03a8107009a)) (q (ReplayFast.packedGroup 6 0x44d429f80e2856f294c0b88936852b068c73242799b923644136c7f31c8d068e04c8dbd192a00bc04b844d0c1202840d180910eaa3b444ca835101ed068e0d18181008205943f98163230e39120b1cc951cc639840b18df0834701040108d850fe6068c0b58e60834701040c086331c85060604c8041192a025c51487630eae398c6de81650fe622046b78e6102c637c4090804d0172041470a416580423612099cdd90fe63a7a04ccc950132400c3b287cf014723c404b40998132325404b89c304da395a04ccc95004202643aa8ed1200636240518c95012e02643aa8ed104f2400c02091871be9028e64a809701321d5476890031452392204cc1330082325404b844d004202840b281810ade068c05183d1208e0a540eb812d07f23fdc31a8539075e02641168da08147068c051825580423592051c0a31929068e02081810ade059464a802f22b6461c36d9079192a012404b8e071c12174c7ad416582ca060664a802f21de39820b2c041012e18240b2856f0912456a0b2cc95012e00840bf8d9082b300846c14139885e182432983f90a721224288410b89be3f32084c6db22b5031e7c480290ea902667a084c7004d00e603e8df8806b16a45a386332359009e217850a8043009c0108df080531f64768844d0051009e01c804100fa013c04c8027085e00d46559177021100d603e80351b9a377401384ed009e010406381098bee3aa2063c56f089e0d4a013c07d006a37346ee804f088e05640208ea31f12009c6e3875d0eaa1d6c75481710a6e202c3e587ff089e158c27985310a6a128437383f70c6618d473281091d61026601a804f088e031c0858099077217dc74f40998082031c0278447089e158c1e28e650f4e174c3aa87ad0f960262085c04f008210bc8bb83aa818f3cdc64a4099894216a41fb403980fa3914733828b0071019612a8d328053150426f817b0736182c7b0402180820b5403280c7004200a404c8fb70eb2039401a8930813301f401a8eb7059e08e41ff81a28043031c03e80991cf615f401081810132019403e82d5006a112c09c83ff163a042c0b2829507a23a5a085c44b14a6024428e810b0ea904e616a8021089615f40b38fb714a61d543e582c707fe04e20c0c07d1c9a02660c080988487164c70e418183020b5204cc065013218cc73a82d500ca18d406385d31cf21124739402980520b52063c0c705aa0194730818193863eda087c07d1ced031e032807d1d4600847db87551da2113c2be80c7094214e48bc8530818f0b547db87550f96043a014c029209228a204cc0651c8d025e03e8e6680cb019401090211cc50196217857d00fa008416a844b012e13b47c981810922019431a8911018e40641ec817113e61d943e783ff058e2c9c28d8b1c80cb391404b84fb0052019204bc2d51a5601f404b8ddd1b9218d43198ddf096a376a04bc4fb00520262032c517085e15f403e82d521b6090c03289cb0d9e1b1437c8e9302ca025c3aa8ed1217605c44f080fd16b9090e217857d21b6145c03e82d5056e098c3aa8ed1217605c488a89e10e0203f45ae8bb302ca0dcc72d409980fa3772014c2d500923b843b187571cc200a444082a5011e0f6a014c02905aa012477087630eae15f401a89cb06ad00a616a804d00921674770402180520fe416a857d00420e3c06d806580fa3ab2010c3f905aa0264010807d06163a32010c02100fa090c01483f905aa0b147518e931d5a1ad47db826b00ca1d7429b8a650b7617c2162c3f90c75090e03e802107f20b5431d83f905aa3a8c7db917b00ca1d5471a822b1da2111c162402187f20b540618167090e00841e8829504861134225807d1d6d02661fc842f0132121c0b28f93061e18b48b284c51d26074c2d4817107990c3e21790db1c8601f4244409987f20b5401a80910eae111c4db402980520fe4319844d00fa0b54050905f0fa61dac04c409782ca025a185c0db1d0e16a40b38a64805318cc03e82d5006a028474689310e9a3b4401442d5808203ec64a42cd80fa0cda14cc07d1931047e11d8c76821f111c163410b8f960b1a064d0c70616198c085408d8172023401e830e80fb0f0c020807d01f60d7c73283d70c5a391203ec0410c5218b41af8e65078601f4064810f023e430c6568a3d1911047e8618ca4821f37ec64d8e4f1d0e0ffc7c581610a9a00bc356875d14ca019432185370b761062064c10f00820d7c0508299078618b403e8e65023e03248618c8881930f0c1af8e65008218b403e810f01420a6408f82630192430c641411f9bf6326c1c58dc880fb01043148e69021e0f0c1af8e65008218b431483dd07be100c03e8a3d1be101f6092803d011e37ec727807d079605842a680b9059a390c88b81bd05aa0fa48b08687023e0a145bd8b7687bf0104314810f1cc20f761e48403024a00f424c856f229a420c07680fd01bd0f5e8618c94861f445c18743d587fe32221e9c6ad0a9a28821e6c447009e35fa0e3c08f038e0e248c243cb9bf637240c38e868793126406843c7888e0ffc68343c3821e0f0623a8040821f0d7c08743b9804e398a087c10f1cc9048e1ff812286a70ffc08bcfdb231d043e0878041022e18b41ff838f1c890a561a981d6822f010408783bf19ea017485c824f07d2391470a8239022d0716081817b21923a540e2410f992a) (ReplayFast.packedGroup 6 0x23b43b287cf0ed220b4027828b089a01f40d58041004a10cc04480a10ac63d5406388f10b520fdc30a84a10dce02ec29981f7106a22d40498cac818f01043178e651c8a0d1400240c38ba6096205fc01b02f6150428b800500fa01040128433014239141458097017e15ec1aa40bf90320a740d58aaf090222d4516917303722bba04bc025203a0102002c07d000a39340208025003601f405f8097018e32640ae902b209a18d47e882571d5a39ec0d983911cfd02fe06480c3008202fc00d805d00fa0094219900d07f203ac19940c9808201f40638024817f0094020906f017d031e8378d8c812f3d5465540338b260da2002c0970472025c1ff80050082025c00d807d004a10cc754854102f643247cb876700661e2c71a891520d23a4a002c041018e025c03e80250866113c2b18239000a37742798199024600cc71a40c78036025c0638049088e42dc03e8dc5012e0ffc06380c900fa39ec075c01b0082113c2b184f3022d00162238049003605cc5278005078d032600d8097030a031e03e8d8c817f01f400d8d9f030a3aa205dc44f05f213cc052c1e5010214ba04bc0250082407414c408189e21a6c140401b877637c405d8e65012e325400d807d014a00940208085018e40ac05f80810659031e0428587051e178a05fc1f31d1102960128041014215140a5824f053a029205dcc95004a010403e80a104fa18cc127829d014a028414e80f7065e3a32052c3671c89028e0798dfa8133138c79c8814812715341de8c2c811b0bac514406587fe0f3201bc27d004d00b6027844d014a45f2014c07d000233fa013c00100a9006e020801b0866009200dc01b004b000467a401b808203ec00d856700fa3e3c1fc8025004e00a427d8e65005a00d427180371b3e3a342a2902b0c6a3a4c1f48e350dca0b2c35a8593046e30d48218bee806f02142f140359bba372481585871b6d009e7c783f9089e009c7328035021a377201ace6509c607b4733402d810a32ac1b18c82804f0a94050827d049e0a7407b832f192900967e48d2c803700041e04017a0de0102000c01b004a025c013802f02ca00b451487630eae00047c490ef01ea37c2000c04102ca000400d80250862113c73084e7091e250401a80171cd100d627380bb00ca0a02016c041000200a63198e4480030004020816500360f24012402185423802000c097004200040148a290ec61d5c04782a6805300847224001812e006c014802d00023b8465482c30ed100b601080970036024a014c01b193600867308021004f006c64a40219cca00846c280270036009404b802f010a3e0c014802d0eaa0ce42719138805b43bc19c4029804e461c017801b004a145c013812b01221d543e580a2804f025c2e98027005237c450c8dbc8053006c0128097089a22840b88a5302c237c2013c097004235944e18f8a8037010403e801b0042100c07d8635005215bc01390211b3e00846cd8d6b034e3682014c02900fa00846c6801b22fe00b4014863501f601f401a8e0b1d5a38d4758816104d2164c1e940358c66006a016c10f005300a400d80211b3245fc71783870c663a82014c01b00fa00a48bb843102ca45fc82d8ef3057e023c0e08ae6805300840148d9b003600a431a917f1d5638c41b086331d4d00a600d86351cd216a400d863500fa14fc01a803702c2031c0bd8029059200b482882571e4d00de07d8254806b00dc29f85a9003618d407d807d22fe416c7798029006900de29f85a9003618d407d807d004228e40148d6b22fe18cc1f440298dd2069c2368b3f16a622642348270803f007c05f84f50415006e0108d851c8a010420180371c4e011c00d8f2301f6025c7708769105a00a422780bb04f63994218862f0226023412b825b04be39448208e14811b3b843b4879d0ec61d5c1458149055e08c40468ded1c1a40f41a180f0811b41f41de8309069a3a92014c0291cc500de02080290132010407d8403012e00a401b8e65011a374c24c8109229a08ac22680a113b23bbc74481111cae0a2c12f8f62811b010401b8e6501f6025c03e80a10c5e02346fd8e871c9e153477985a9053a03dc618408d845604940208e61036209047288187011a36f201bc22b006e025a04cc5631cc500de3018e44804f416c201856f0932453429c89d9004d00a6020807d00ba008407d80991bf605ec0ac8e8d006e05840948541018e00a400087870ff6148c79e80c9038500de28b80371d1600846fd817b089609e474384e5028e0534074862f1c8605a47274099836203ec0b280971db202643b140e98ade042204cc7571ade02643ab8d6f009a04940bd8e152266445c73082ef1b790266047809520fa051c0af82291c2900de2258025006e098c6f8817b1f7220b404b828b0c060dac2dd914a806f37ec03e805d02b200dc74684e50552174c8cf8e4314321d547438f9f2266387a01bc07d004203a46e48e8d09be031c0948541006e120c0df8e1f2072390a012c09902ca010401287f31b7900960b18097052a174c02081650346325401780a1024205ac0c09187004a3a44075826b069621d20c0c181013236e4020818102ca09b40b5c16b030239240b5816500820a5464a802f012e461c1b2416b89f6059409080410afa068c0c08c95012e11343048e45230e03ac37282b702d625b40ed8e5d0af2)))) (q (q (q (ReplayFast.packedGroup 6 0x18a05ac6690db9001e27e851b034a203c00340b18b263aba053c427033e060c00c813c814b114c48840a384c6020c14f907c812f0bec02b81788127050c34f839e811b0674885404f8df60674027408980820216229800080fb020c2f1402188ae113c0104069846a30143878c2a80cf42e48a44049885e012431c406585e605e2030c3ad02350156849833d074e02c2029d02f1ca1013e1d680ae808708e406b4039800210e443e800509f100de7468c9b1b22040c0338e1e806b1df447840338206019a016c67306b1009e0458302800300046a0402595a60aac57440218002014a00dc12d03a5002e00c800d01b10016229818f0ad6419c878834f0d7e0a6c63b84b90621000604b8001003600dc03e800500160d14657400b800201f40028ea3011a006a000c0010042002c6898055089e006c01b807d1a2e0354636839503410086012801b011a00840208f551929009601084e70ab621b400d807d059a113c7aa8d9f195600c40914021804a002c010901d194d009600d800b006e009472b8261001601f47544025801601f473d90e10036002c01b822f1c310086005826e8037006c0058e62803700940138437011200dc03e85e50ab6139c020844f0502006c7e586350042408200dc0250ab6139c020844f004e01f400d8f5510da36446fd83531935008601484ab00423bba014c0a50501009e013800b000233ec012842f22ee0094014803700fa0004636839501860d1c0324029805201f4746800b00fa39ec166802510da01f40278f55003640841fc80f2804b01f40028ea30176002c0028e73005a02140028f55004a3272016c08500ba02fc012d02b018e00dc00283128017009400b802500820184019804f1c8a00b402080610066009402789a11b0a01f47468cab006242e4005806902e20f1a019c02500824074012804100c200dc03e80331ffe095c641803500fa08e48398ddc8067024c01c8c9b1b0a009402080610066024c01c804301460a2c0648c88814700e414c4043886600dc2f290b90092326c64781d5193d00e66c28031016a05f4012804100c2024c01990bb068204dc3b2814501ca00e42ba8433013e010c12b80a3027201240e740a39c86030483940498aea13a47e290e3098a14e201cc07d007242e4746804900fa3a4c03488f31f89024e02086350065013e2b780cc806703d4019809300c2010401280370bca15bc06d80f721c20f94027901d0145013e28b803700fa0c240278e4f1c861ba43578547188e22b4622404f82f6112c01b80a7009e1a3207bce371bda013c70f40f58066024c0308041004a01f4815856f1c6e37b40d38e3481e701f41998e0a8067024c03080251b0a00dc03e85e50c723f2c079803700fa382c75880331d2503ce0208061012615bc73481a71be103367e580cc814f0b8405340db8082009480e80931b0a01f47058e8d19560714758409380c200940208d850126036c85c803700fa38d47ff85e50c720fa41528fcb120e0afc2c98237006a3f9474940db804a010485c8e1501ee024e03081fd0049018607a80610082361400280fb01b6024c07b80f281f7009485c804081b701f40028e211c7a37bc07d8c9107fe036a07ac0250082001481580f51c5e01f40028ea301ef161c01b40f58082018400280f38752031a030c0f3008218d4020802501e640ac6c2800501ea0124018810321921d94072806101ee3acc2a382371c7d03de002815b1f4e09cc72a40f59b0a009402080f301ea40ac01b807d000a38f475d8caf06b600cc74b40f581ee41341ad8257000a39e401b85470dd2201407a40f7804a0104079902b1b0a00dc0028cb11922164c1b4839281e7001474380931b0a3b643b280e501e6012449940f5800a3a42049c07d012503ce04b80c6805b0a2c0168036819302d415140a78516029a050c4270bb617742fa9162806f0324020856f008200942198e65013e18040208e65004a10cc064809f065640bc066827700fa275c05081ab011200dc0f1833b0a1e14447758497098607ac173862f07ca09c40db40eb8bfe3ffa069d1130d8a17e412388d9139d02860128e65014200dc0f180d30c12025c6bc829d049e39141b38c9481a7025c0648e650082009403e856f205e275c6fc8c991cb603346c6801b1b8a04dc73d40c9800a3982063c005192d02fe0028e86817700140008cf8809f3b64145804e810b001407f4037810a385401b80d2810b021470a4093800a39da042d0b90049013e3b388090ed220b422686e90a8e05ec29289c68037139c2b18433089e419c7a1833b0956131416d8330800b001404980250082013c81586331c65001604980250082013c81580851eaa323c0028041004a013c837902b012635ec79b801a810b024c0128041009e40ac8378d7b0176006c0c28093004a0104027902b000a021405f90271c2502fe04980250082013c815835b191d02ee0128041009e40ac70c80938126399405f80bb00820094027801b0b26031c8378eab1b360da42a28e56818f0094020906f1eaa03240638c7c81930104012804f1eaa164c05f801b018e32b41b48545193d031e2e68004817f010431a804e81770104012906f1b0a010402786351cd2006c0ae817b09be024c002844d0216201c3fe89431cc9024e020802504ee013e02780bf1cc5013e72280050036) (ReplayFast.packedGroup 6 0x22c016408f844e000203ec001001201f2046c2b311e1021e0048cee8107000400482091daa07740bc407d8d6224b40bc40698002002404b40638002016410c89de80c3002417982f707cd012e045800103be0184057402980120a12011c00104c627dc0b888b1015602bc64a8047051202ea004c001008200243168005010e020c0118249192a00a46de8e6301be399a014cd0f0081002602080090c6618b40148e0b1c0e00041248c95004636ac043808309ca178c6fb40298c663994000802921a60fe4043862d0c6a13ec31980090046023c1248c95009612540a38ddd026612d46ef404b8002021c1248c95005e008c04887550eb21d6c3e580e50f1608344c888f11b5a08ac6cf8ea91d62377471a809d02ea047474940298c6a18cc6f88029001218b4732800104923254043802f01221d6c3ff808f004601a403e854d0e960552014c08700460e22004c001077e01043198457011a066c0d482fd0c6a158c04380230492012c6d58e0b00520022025c0010492325404386331cca089c22b808d033618d42b1802f0106008c1ff804b1bba377c2e685e31e6a030c2d48db709ba08ac3738b21018e2524116404b8002021c3198e65049232548a983ff0096115c046819b0c6a158c017814701221d543ac875b0f9603943ff88f11dce36b40318d9f1d6208ac71a810105ae205406383291d4602fc86940878082024c13b80871cc9024e04380410c6633f2043c0010082114c04f80010492325402080870c6a18b400280a8810f000404980410492325431a862d0152010404386350c5a00a604580010aba10bc22984e70052408425580d0810f024c6888001012602c4356804108a60264046819b0c5a008c1248c95010e335c2c383ff11e216a42e98cc90f9a283411e871f0512031c82c85ec810f345c27180870bc63252058c001008218b431a80230492325466c8d290f7e348204cc001008218b431a80930046092464a835d0162026466c8d29010e037e27285e28133000422180930046092464a84b519ae338c04c8d1e81630004020862d0046092464a8cd51a461efc68d409380020444020407385ea3b7a011c0410c6a000401190d301ea043c687862d00d1008e0008d0f021e045c05880730c5a024c235802308a603ec31981a90492325403483710fe6436c2e8869507e21a9c17e8f9505fe02a40e0887480d300041248069192901ce0008249192a158c2b7862d00d1008e011846f0116000401184530c6618b423580730dca0a84700837080e7008c23580728153344c0858d1880e700043168093021e343c1248c9521b601a67528e9f096a3a8a011c001022e043c68784530c6602c486980f50dca01cc3168ea51d221bfc0348183015e0aec01140698002343c087811721a602c422980fb01ea18cc37280731d4a3a44357862d0dfe06a405482ed05fa049c06f80ed05ca008c00589de80471abc15a8069004633e206fc00108a603ec07a84d922a2136a054c2fd022a0c9c07f4073800201cc2be80b108a603ec687810f022e434c07a86330dca18b475283e90dfe02a474886af05da02e4000845303520bf411e82d70816031c25f8328818f0b040814073800215f4058810f21a603d431986e50c5a3a9403986ff01530f8c26681b480e70004058863308a603ec087811721a615f408d862d035201cc11e8001015216bc5bc84bf01da4022039c0011a1e043c08b90d30162114c07d80f50c661b94752857d023602e431686ff0352092464a80730252048c25f80ed05fa037c190800d018e3bc461986af056a3092094c001049232541288317064a0c7415f84411866031a091c001044e2de208dc6e506960bb208bc001021e151422985cb2056343c1248c950c5a0c4c751411387d22de2087c001021e0446229809e821f18d407a8d0f0c5a00041248c9500fa398c25a8e66821b2a641828a8e821712d468b41038002114c0d482bb2196207c4ef407d8002092464a8e7d09be346403e8eb0812700042b1809281ff11940e840fb8002015c0c980aa81ef1ec400040d5800210c427b80d4817b0dbc09d40b18002114c1488195015d0196002803701660fa455080b1000a00dc05986290c6a00040328c95209e100c7ef8a990b722a8a032c05d017a093c5474037800a42e40328e61006e18a42b18f550c5a325412783e9017a2b3c07b80b1848602c472040f787d22b34567854d235900de000803708ae027a05ec239046e387a01bc00100ca42e40cd8457000a3f5480e800d192a3bc487e8179123a0bcc09880bd0ad20fa407b803704722a0c54781bb159903de8d68dfb04722b3a05ec63900cb022c00090b90866115c002862f00a603dc19f8d7907ca0e847ea80bd001a019204fc00108663f541cc809e801300147048e0507aa0022032c35f00ca0b7a07bc4310c02027a07ac7ef000103ce00091951929022e045800081b7022423840d98306075a06bc2f522a211e204cc087013103562ee80cd8116114c14040c9831606541d280ae8183434c0004009888a0022002c005000102fe217844f09ce130c25b83310a1500167bf804121e215ac06080bf031e03241868004819302fc0c78457069e0782063ce970b0e38a2060c18f0ada0104800819b1022075a05fc18f008215ac00d8cc6817700bc440875d0eb21e7407282af124a)) (q (ReplayFast.packedGroup 6 0xc6c3898024804f1b9c024857d0081008e04e8075024e027420e80aa802700bc3cc400980260024011870301210026020801300d6004c0d1856f085e009c1a480230e06010c0a980990092011c0048028808f010c86d915b00e10026011856f0026068c021802706921c0c21781530092011c04c80c1001208b426184cf017243dc038c495019101265718aed0e161c3c3838ae915b6032c57540478026037c0118703004e040c0d1856f085e0d24063815315c62bb438782dc804f004c02440238082008c06881431be1008e0688027004601040388043018e004c31480c11cca0fe4023803180623302011c0d1018e004c7068eaf04ca06042b98085014a0fe4035802281a3034402040318062065a068c04300e2031c06d80e91a3206241468629072a342404783b515a2034458940e98026010c73280c107f2011c06340db8026010c73280c107f2031c06d804793de098c02340db808601c468c8629034d015602a8382814305440c48a8280e3004c0354023800a39f46ef8d1900463682021c0f30081004e0ae8012804f06046f84013886a010406d80eb002603346f8401381d601c421a804101b6004c05084ed004e03a46cd84950296010a074c013030203a415840eb814213b40098cf5035603ac83d8109092903ae0d58071008218bc0098cf501d636840748499020605a40ad850f0c022dd2075c1ab00e2010406380270c5e0ef40758d9b01d20612075c0c7077a06ac038835f004e10d4050841d008218bc0b5854717162e8408186e90db6456c6cf4071886a010406d835f002633d401380a109da18bc20e816b090e0334075817f00e239a20bfc35f002633d40138041086a036c0bf8ea880e3031c1de80710a8e3f046ee40eb82fe382a066c14b0193062454740a1814210d40668040804f10d4013855b0141004e020835f0ade023c0758fff135a004c0644073a32201cc03c807f007e3eba0cbc1971a2d069e5138d16834b08e4107418582062a5a0aec56f008102fe02c80511f5224b418b80be82a7012c30b802682030554080415182aa061204cc08b063a0c9411640478eba1d643ce80e50312011a021c2d5031215f4566808508620014317804b15ae0d7c04781450a36147c5658aab096e026402184a90be611ec066414b81160c8c4af4047855a21e414480470161034618e808b80c602fa024c0410092010403581a301be33d40a18dbd1ca2054c548406b808200ce019806780763f52019d0b9018e00cc03381a3047202ec7ea800d01620a242b780c107f237c45478acd055a06ec0354033806642e4068403380ce39940d1814b002e00dc01986291cc2361470a8df11cc639a40ae83968067052c00b8067086602442bd80db1b0a38546f880331ccd019e85c815100ce0126045804882a3048c21982d50176031c11c83e9103239947308d851c2a36f40a8859316d103460d180d11d9200ec063823901762afa03dc12f00f5068e020816504ae3bdc0638e6504ba38520d0c08500a205f4097803f026202aa0bac08500a205f4097803f02f2086403d40db825e036a045c085023602b40ba4055811601520cfc31703f2428a0cec0fb015a0bf2054c0a91f59043e17982f1021d05f60428051022d058e0b1807c826301ec168807880bb017409840bf80ba02fa05dc05d017501e603c8c9480f701ec64a407f80fe3252097c403192904960928c9481a704bc64a403b8076325201ec03d192900fe01f8c9480a3014464a40c9886a034a05cc3490495010e02180c68143105c05040b7817202da040c08102d5013e064817c80430084027404d809a031a0c8c191018d066e63780c683330884063419783123cd20cac71d040d03a6074804082ff05fc0634193a186031a0c7c96f018d0636010852e80f3014403c407b80a201ea0c5c0210a61062611c80c6830f0e8c0c2c31d0201060e08181b4816f006405b814e81030204027418183020c048ae41359d9e425c05740d38b1a034a01bc0f5006d03661c0837f05b200a2046c2390119000606c80008117022c17440c981920002027c04f00010026004813482f300240bc8000819b0334000404980120122052c0a50001015602a8000814f029c0004039801200e2013c0270001019e00480668103022c04040d38116034a0c0c0091fe1047e004811e82fb022c1d0417b81160ae20bac267000105ce004833482df002463b416b811609c20a7c14f000105a6004830882cb00241ed40f1801203c20b1c0091239057e004823a82b700243024015811600520acc08b02dd05561c6800081f3022c07c414d869e00020a4c19f0001051e0f88000828b3f3c0004143a1f2000209dccc7000103be0778000827343f4000413783360002099cf59000104ae87d8000818b0314000412994f20002093d0250001048e43e8000823b022c150411b89de0002056c0ad0001045e778800080b30164000405780ae0002088c08b0501043e004829a82170a5c000410380120f92080c00907cd03fe00483e081bf002414340d180120a0a063c0091c89030e004824c817f0024129405180a2000205dc009049d00ae045802a815f02bc00040ab81560002058c9df000102a60cb8000813f0674000409d8306000204cc1890001025e0c6800081272a24587805f158902460048638810f095c1c28086805b) (ReplayFast.packedGroup 6 0xdc0208703004211ac00e40218312083a00dc01b0082002c0088025010a1c0c0358027004200ec03b80b70ac608b4261802c804f002c00880270986006c016c4cf01b9007604280468037002c012870301da007400d805b004f01040428703036a11ac023401b8e06009400d801d86ea040a00dc041003610c438180ed004a021400e837b004e06d200ec0410862021402780c90012010421880850e0602a406a804b132e06d200dc0410022004c06380250e06026485c8053020602ec11c90d480170044020906f001201040088025010a1c0c0058037003600b405b804301de133426380b90cd2007430082d301c200340a7405b80124242021c0110082021400980c700161c0c01b801b004a012404983bd19b6010c05c84bf01da03740084043801219a430082d3038e0432016c0090022009402087030ac602e429c801d031a12b425d80dc80371c0c0208085001600dc0088013004a008400d8563008614e4016804900b6017c25d809f0315017e0248085022a02b437d802902da0b64022808280b700240638093077a20c45928a8b00be2b5200dc085016e012c09a8431015a030408a86fd0052091425f84ad0a8605b430f80c5022d002e0208011004a0214381801b001602dc0258135086202b4060811501be0414014400b803600440128041010a1c0c2b18043005a016c0aa806106ea045400584d90a5a02aa02dc0110e06010400d8043005a04cc01280211d7e0362016c0df0049008604280bd0042032a00dc0090082004401280850e06006c011822d0ac60074300846d016e00b4070803b808a00a2011c3790205006e02080110026021438181d9036a05540308151022a00ec1074013825e01e2008c00900460104042870300360044025813501821bf432880e708d611b475e4011803600440098041010a1c0c0da810102a20c7c107818900af04bc03f403b80be028200dc011002601040428703006e01bc052806f00b61c0c0208085002600dc0118011004a006c04c804b026a10c405680c100520bf402b803b016202ac0ff81f501f101be004805b0046009400d8099002601040428703016601bc09a80c1033901be02080850026016c3818037002202e426684c900de068403f8063018501be0048041010a009400d8099002602cc07d805b0e0600dc008806f00c6067c07b82fd06fe0e94057406f818e01043818085002600dc00880b909921334012801b0132024c1de8cdb001235940b38df280b70024009802500360264067831b0e0601040428013006e008c008801b00771c0c1bf8745014900de1908100804700240088025003602640098041010a1c0c2b180f5016600ec54f81010642085a008c009004a006c04c801300821c0c1bc80110ac603d40598a97153e1c3c38b8aa9154a010c0ca4011803600941b983790132004c01180090e06010404280bd082a10c400881e708da11ac1168049006e03bc193805c806f043426980fd00b50046020808500a205f409780ab027204c4008805b028208548c8804900fd008e0048041010a047438180250026006c04c8379017a180405a822d042a008c0d08028804700240428099016603ec237811d0c021b74325802d016a0e7445c8037015a16c45bc84a9004500de30080908047008c26b401b804a1c0c065800900820214381801b00de10cc01b804a80df002400d87030026040c0128041010a119401d804b0862037a01dc0410ac6087a00dc0090e06004c081801b08ca029200dc7030026040c020803b0446012403580410036031c219808500a60edc0278239027d00ee38180130305008e077832300b9006e01d807a8027009402087030afa008c00980cb01d202e2009c009004601042be8005004a02143818099000201b400d80bd00262aa43878a9e802701042be81db03ae025c08c805901620a2409680c705aa2e4400980808037008c020857d000a021438180e3035e012c06d846b025a006c03784d881c70104011857d004a026400280850e0602e4025813501b610c408d83250d0a0c6c01486fd0c9e166c76a861f0161008e004804105aa15f401280e306da026401180cd80da033206dc00501b5038e0128703008202140aa857d01fe0af4065832101d2038c16a857d031208ca074c005010a012c218843301bd036e09d813481a30ef404940cb8012246a064c00901e20c62010c00906f604dc021869300421b7405686f70ce619c417e802901ba0c8c17140c1875e042c05740bda11205dc05740b981722c6458b8707162102e605c8b590e2a2d1205cc7090e1e2d0a052caa9152e1c24553409984fe01aa02dc00900b501e6092803d00f102060028d1302761ba468b4075801206b46888cd102ae3422038c0ab003202f2024c063064a022c0d080c2804b01040388aed004a2b6c384870f0e1a2bac5718ae913b213342378048804b01c4576802500820214381810102a20c7c190804915d21c2c2378ae280e30104042870300e2011e023804a80e3009402080850e0611ac0388adb030e040418f804880e30024020846d15c610c438b871515d206545754049950a2afc56e805f00fd011e04280810dee056430f852b015d010e0428431004f0d7c0404025801201040428703000a031c0138aed0e8a04d4025811b027610c47d08aeb047e0f3c1be8adb062e))) (q (q (ReplayFast.packedGroup 5 0x95c02080850e063bdc007800d034610c41af8607003a029c05f801b016202ac09c806302c6081401f804501da01b40088014801b010400c801f001a02c4000800b0082021438181a308620d7c00e810f020206d200fc00f0016095c020808503460d7c03e806300350066007800b04ae0104381804901da081200ac001008206bc23781cb021900460048041010a02ac0008149039a01b40e8400f8016095c0208001010a1c0c0d1843106be166400e8011001e003410080b102f2043c00a806102be052402a40158e061a1c00a40118e06010400581a308620074000835f010a018c1d9817900a2022c18e81b4801f002402080850016095c0d1835f00d210c477b8703002205e400c881f018e03b400f8155062a05bc00780ff020202bc082809d00da087200fc7030082007400ac0010369004602080850016095c0d1835f00d21c0c21885970b32016417981dd016200ac3438203003e004404d85f30221004638180410016068c218801d0002095c1af8ef705b201d408f804d02e60842000c00b04ae01040428011034600840568063000217ec03e40018e0600841798f4100020184020806305f6002c0d18431003a005412b80111dee00fc02280c700ba08b423780d119b5008600480410016068c2188085023a1c0c12b80111172006e1af80bf02f100560048e61002a031c0008df100821a9c042854d02c23e2c149875b09ba138c3c5810702e202ac00c813d1b790056005804100220004353808500a202ac0b880c71be2006c2a68161020e1e243fe850709ba02140288139007e05f412b81a3002a051c0b1401b80123982008c00b000a010400582571f4d00160cc8e148003002c12b80411f4e0104381800b003604b40b28009010a15f4008800105aa031c002825708620d7c0a283f90bf617d4088817b042619f410d802104b6023468b4021818e023471a401b8e060104005801b0afa021400280bd1e8208b200dc0850afa0044000815506ee0f3c00d81c9004206f406e84930012001404281a3086234cc0bd4021801215f406682d4803705340944001813a01c400040118012001412b80850dc21b94218835f023a17ec2fa8997022205ec01c81491f5209d2005c0410e060094005801b004200441bc80ca8043021407483cf01b5004600d87030082002c00881210026008c0de82e50afa052c0104023803600943818041010a0554005857d0022004c07f82bd064200860c4823303dd006e008800b1e220102005c0250016180401387030082002c218801d0022004c0638025010a054401b80230349002e0048041001600440098025010a1c0c00d8151206a) (ReplayFast.packedGroup 4 0x26002800880370144002c01b19ea031c8618004803700142f2806a800b001400cc0190029004e0098040803318bc020401780360102008c1a1008100260be804080030004020800900c9000e00182ae801f0224055400b8af60102002c00b008200cc68a4003808200540088005002618a431780c70af6005c0478e6500060064731801d0146003a00ec003072a398c2a08b3e800700240c98d171a22065c0998003060e178a007cd17005e00740078f88803b00247514007801233e2002c011002a001c00280090356033c00e86290061007600789fe8033002468881931d41001600880c7076a0012003c067002a18bc00081a1003200541d8857b0036007425d84c703f61cbc392808700522b8c5708aed15be001c575401d82fa02140978015002206ac0288139015600642bd807301f6068400d80d3044a3ebc089401b825e05f402b8faf064a035c26d4019802a00240008051025618bc032862902e900560008e68802300047348df105aa01043178e65018e430c6f88041076233d42be81d70002005c091801100ce05c400c8ddf0012000400a8ea4803318bc035401580023684758803514ad00461af806a801f1d64072818e801b04bc020400b8346066a002c05300d5000600580010346001481781911c29000600480010016)) (q (ReplayFast.packedGroup 2 0xa003c0950001001600c81a28003006c0028019000e04ac004803f007a0002004c005001a00240028131001d001e005800719f5002e00c806a800f00540028019001e002400380c71a2a002c16a8011002e42d466f8ceb07d20b44118854117c5004e0028012803f001416a401d85120022007c01b001d) (ReplayFast.packedGroup 0 0x5018e0004003875d0f3a000a000c0130002007c0f44003803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28750 : (runProg 6 (evenMask 217) (s28750,get4 s28750 0) p28750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h38 h52 h72 h78 h85 h98 h99 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have u35 := (R (R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s28750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z4548,Z929,Z929⟩,⟨(R u52 Z1837 52),Z5457,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 Z2794 120),Z7441,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4006 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1142 u85 85),(R (R (R Z4733 u8 8) u72 72) u78 78),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2112,Z6759,Z2112,Z2112⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7633 u34 34) u98 98),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z565,(R Z4160 u78 78),Z565,Z565⟩,⟨(R u27 Z1395 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z6971,Z2345,Z2345⟩,(R Z3263 u123 123)⟩,⟨⟨Z751,Z4358,Z751,Z751⟩,⟨(R Z1550 u78 78),(R Z5099 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2485,Z7210,Z2485,Z2485⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4586,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1897 101),Z5494,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z7506,Z2858,Z2858⟩⟩,⟨⟨Z300,(R (R Z4042 u8 8) u72 72),Z300,Z300⟩,⟨Z1199,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1199,Z1199⟩,⟨Z2170,Z6833,Z2170,Z2170⟩,⟨(R u121 Z3149 121),(R (R Z7756 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4210,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1427 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z7026,Z2401,Z2401⟩,Z3293⟩,⟨⟨Z772,Z4414,Z772,Z772⟩,⟨(R u91 Z1585 91),(R Z5177 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7256 u34 34) u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,Z4630,Z1021,Z1021⟩,⟨(R u37 Z1962 37),Z5696,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2915 57),Z7565,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z455 u89 89),Z4086,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u120 Z1242 120),(R (R Z4785 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2262 108),(R (R Z6907 u34 34) u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3187⟩,⟨⟨(R Z669 u78 78),Z4258,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1501,(R (R Z4886 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2439,(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),Z2439,Z2439⟩,Z3326⟩,⟨⟨(R Z799 u8 8),Z4460,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,Z5321,Z1629,Z1629⟩,⟨(R u52 Z2657 52),(R (R Z7326 u21 21) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3974 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1110,Z4676,Z1110,Z1110⟩,⟨(R (R Z2033 u8 8) u38 38),Z5841,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4126 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u89 89),(R (R Z4805 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u37 Z2281 37),Z6940,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3207⟩,⟨⟨Z686,Z4296,Z686,Z686⟩,⟨Z1517,(R Z5072 u78 78),Z1517,Z1517⟩,⟨Z2465,Z7183,Z2465,Z2465⟩,Z3382⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4510,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1654,Z5381,Z1654,Z1654⟩,⟨(R u101 Z2740 101),Z7371,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z4556,Z933,Z933⟩,⟨(R u37 Z1880 37),Z5465,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,(R (R Z7450 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4014 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,(R (R Z4740 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R Z6783 u34 34) u98 98),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨Z3105,(R (R Z7647 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z588 u44 44),(R Z4168 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R (R Z6982 u34 34) u98 98),Z2367,Z2367⟩,Z3268⟩,⟨⟨Z755,Z4368,Z755,Z755⟩,⟨(R u27 Z1554 27),(R Z5135 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R (R Z7222 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4598,Z985,Z985⟩,⟨(R u101 Z1902 101),Z5507,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2893 120),Z7516,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4052 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1206,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1206,Z1206⟩,⟨(R (R Z2222 u99 99) u123 123),(R (R Z6845 u34 34) u98 98),(R (R Z2222 u99 99) u123 123),(R (R Z2222 u99 99) u123 123)⟩,⟨Z3160,(R (R Z7761 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z608,Z4220,Z608,Z608⟩,⟨Z1446,(R (R Z4869 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2418,Z7036,Z2418,Z2418⟩,(R u120 Z3298 120)⟩,⟨⟨Z776,Z4426,Z776,Z776⟩,⟨(R u91 Z1592 91),(R Z5184 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 (R u35 Z2600 35) 52),Z7291,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,Z4646,Z1032,Z1032⟩,⟨(R u37 Z1972 37),Z5741,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,⟨Z1321,(R (R Z4790 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u108 Z2266 108),Z6918,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3194⟩,⟨⟨Z674,Z4270,Z674,Z674⟩,⟨Z1505,(R (R Z4891 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2449,Z7122,Z2449,Z2449⟩,Z3339⟩,⟨⟨Z809,Z4468,Z809,Z809⟩,⟨Z1640,Z5341,Z1640,Z1640⟩,⟨(R u52 Z2667 52),(R (R Z7333 u34 34) u98 98),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3620⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3982 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1114,Z4690,Z1114,Z1114⟩,⟨(R u120 Z2045 120),Z5862,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4134 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z6948,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3219⟩,⟨⟨Z690,Z4310,Z690,Z690⟩,⟨Z1526,(R Z5082 u78 78),Z1526,Z1526⟩,⟨Z2469,Z7191,Z2469,Z2469⟩,Z3388⟩,⟨⟨Z898,Z4518,Z898,Z898⟩,⟨Z1658,Z5402,Z1658,Z1658⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7398 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4566,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z5472,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u56 56),(R (R Z7489 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4022 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1182,(R (R (R Z4753 u8 8) u72 72) u78 78),Z1182,Z1182⟩,⟨(R u108 Z2144 108),Z6800,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3123 57),(R (R Z7691 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z592,(R Z4182 u78 78),Z592,Z592⟩,⟨(R u27 Z1403 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u78 78),(R (R Z6995 u34 34) u98 98),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3276⟩,⟨⟨Z760,Z4386,Z760,Z760⟩,⟨(R u27 Z1564 27),(R Z5147 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2548,(R (R Z7228 u34 34) u98 98),Z2548,Z2548⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z1002 52),Z4614,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1934 101),Z5567,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2900 120),(R (R Z7526 u34 34) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z352,Z4062,Z352,Z352⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4772 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),Z6873,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3174,(R (R Z7768 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z612,Z4234,Z612,Z612⟩,⟨Z1476,(R (R Z4875 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2430,(R (R Z7043 u34 34) u98 98),Z2430,Z2430⟩,Z3303⟩,⟨⟨Z781,Z4434,Z781,Z781⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R (R (R Z2644 u99 99) u116 116) u123 123),Z7301,(R (R (R Z2644 u99 99) u116 116) u123 123),(R (R (R Z2644 u99 99) u116 116) u123 123)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u116 116),Z4656,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1987 101),Z5771,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,⟨(R Z1331 u25 25),(R (R Z4794 u8 8) u72 72),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2270 108),(R (R Z6922 u34 34) u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3199⟩,⟨⟨Z678,Z4278,Z678,Z678⟩,⟨Z1509,(R (R Z4896 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2456 u44 44),(R (R Z7135 u34 34) u98 98),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3353⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4478,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1646,Z5361,Z1646,Z1646⟩,⟨Z2700,Z7347,Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨Z181,(R (R Z3990 u8 8) u72 72),Z181,Z181⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨(R Z2059 u72 72),(R (R Z6735 u21 21) u85 85),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2977 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4142 u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3237 u59 59)⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨Z1533,(R Z5089 u78 78),Z1533,Z1533⟩,⟨(R u108 Z2473 108),Z7199,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3432⟩,⟨⟨Z909,Z4528,Z909,Z909⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5409,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4578,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1893 101),Z5481,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2837 120),(R (R Z7496 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4030 u8 8) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1195 u85 85),(R (R (R Z4758 u8 8) u72 72) u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2156 108),(R (R Z6816 u21 21) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3138 121),(R (R Z7742 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4190,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1423 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,(R (R Z7000 u34 34) u98 98),Z2383,Z2383⟩,(R Z3285 u56 56)⟩,⟨⟨Z766,Z4396,Z766,Z766⟩,⟨(R u27 Z1571 27),(R Z5159 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,(R (R Z7251 u34 34) u98 98),Z2585,Z2585⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z1008 52),Z4622,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1941 101),Z5674,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z7552,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1234 120),(R (R Z4781 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2258 108),Z6901,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3181,Z7836,Z3181,Z3181⟩⟩,⟨⟨Z643,Z4250,Z643,Z643⟩,⟨(R Z1496 u89 89),(R (R Z4881 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2434,(R (R Z7058 u34 34) u98 98),Z2434,Z2434⟩,(R u120 Z3307 120)⟩,⟨⟨Z789,Z4446,Z789,Z789⟩,⟨Z1622,Z5272,Z1622,Z1622⟩,⟨(R u52 Z2650 52),(R (R Z7320 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,Z4668,Z1106,Z1106⟩,⟨(R u101 Z2000 101),Z5786,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4118,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1350,(R (R Z4801 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u108 Z2274 108),Z6931,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3203⟩,⟨⟨Z682,Z4288,Z682,Z682⟩,⟨Z1513,(R (R Z4903 u8 8) u72 72),Z1513,Z1513⟩,⟨(R Z2461 u44 44),(R (R Z7175 u21 21) u85 85),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3375⟩,⟨⟨(R Z828 u72 72),Z4494,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,Z5376,Z1650,Z1650⟩,⟨(R u101 Z2729 101),(R (R Z7357 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3665⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3998 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1138,Z4726,Z1138,Z1138⟩,⟨(R u121 Z2100 121),Z6750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4152 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z6965 u21 21) u85 85),Z2325,Z2325⟩,(R Z3258 u123 123)⟩,⟨⟨Z732,Z4346,Z732,Z732⟩,⟨Z1541,(R Z5093 u78 78),Z1541,Z1541⟩,⟨Z2477,Z7204,Z2477,Z2477⟩,Z3441⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨Z2788,(R (R Z7421 u21 21) u85 85),Z2788,Z2788⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z930,Z4550,Z930,Z930⟩,⟨(R u108 Z1862 108),Z5461,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2796,(R (R Z7445 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4008 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1143 u85 85),(R (R Z4735 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2117,(R (R Z6769 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u108 Z3090 108),Z7640,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z576,(R Z4162 u78 78),Z576,Z576⟩,⟨(R u27 Z1396 27),(R (R Z4841 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R (R Z6972 u34 34) u98 98),Z2348,Z2348⟩,Z3264⟩,⟨⟨Z752,Z4360,Z752,Z752⟩,⟨(R Z1551 u78 78),(R Z5100 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 Z2490 57),(R (R Z7215 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4588,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z5496,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2887 120),Z7509,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4044 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1200 u85 85),(R (R (R Z4763 u8 8) u72 72) u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6840 u34 34) u98 98),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z3150 121),(R (R Z7757 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z605,Z4212,Z605,Z605⟩,⟨(R u91 Z1428 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,Z7029,Z2404,Z2404⟩,Z3294⟩,⟨⟨Z773,Z4416,Z773,Z773⟩,⟨(R u91 Z1586 91),(R Z5178 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7280,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z4632,Z1026,Z1026⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5700,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2917 57),(R (R Z7567 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,⟨(R u120 Z1245 120),(R (R Z4787 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2263 108),Z6911,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3188⟩,⟨⟨Z670,Z4262,Z670,Z670⟩,⟨Z1502,(R (R Z4887 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2443,(R (R Z7108 u34 34) u98 98),Z2443,Z2443⟩,Z3331⟩,⟨⟨(R Z801 u8 8),Z4462,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1634,Z5322,Z1634,Z1634⟩,⟨(R u52 Z2661 52),(R (R Z7327 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3614⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3976 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1111,Z4684,Z1111,Z1111⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5854,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4128 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u89 89),(R (R Z4806 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2285 37),Z6944,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3208⟩,⟨⟨Z687,Z4304,Z687,Z687⟩,⟨Z1518,(R Z5073 u78 78),Z1518,Z1518⟩,⟨(R u108 Z2466 108),Z7188,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3384⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1655,Z5397,Z1655,Z1655⟩,⟨(R Z2748 u85 85),Z7372,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z4558,Z934,Z934⟩,⟨(R u37 Z1881 37),Z5467,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2821,(R (R Z7451 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4016 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,(R (R Z4749 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z2140 u44 44),(R (R Z6793 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3106 57),(R (R Z7649 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4170 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z6986,Z2376,Z2376⟩,Z3270⟩,⟨⟨Z757,Z4370,Z757,Z757⟩,⟨(R u27 Z1558 27),(R Z5141 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R (R Z7224 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4600,Z989,Z989⟩,⟨(R u101 Z1903 101),Z5508,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2894 120),Z7519,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4056,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1212,(R (R Z4768 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2251 108),(R (R Z6846 u34 34) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3166,(R (R Z7762 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R u108 Z609 108),Z4222,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4870 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2424,Z7037,Z2424,Z2424⟩,(R u120 Z3299 120)⟩,⟨⟨Z777,Z4428,Z777,Z777⟩,⟨(R u91 Z1596 91),(R Z5190 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u35 Z2604 35) 52),(R (R Z7294 u21 21) u85 85),(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3874,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1036,Z4650,Z1036,Z1036⟩,⟨(R u37 Z1973 37),Z5758,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,⟨Z1324,(R (R Z4791 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u108 Z2267 108),(R (R Z6919 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3196⟩,⟨⟨Z675,Z4272,Z675,Z675⟩,⟨Z1506,(R (R Z4892 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2450,(R (R Z7129 u34 34) u98 98),Z2450,Z2450⟩,Z3341⟩,⟨⟨Z810,Z4470,Z810,Z810⟩,⟨Z1641,Z5352,Z1641,Z1641⟩,⟨(R (R u52 Z2670 52) u56 56),Z7337,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3984 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1115,Z4692,Z1115,Z1115⟩,⟨(R u120 Z2049 120),Z6714,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2974 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4136 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2310 101),(R (R Z6949 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3232 u59 59)⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨Z1527,(R Z5083 u78 78),Z1527,Z1527⟩,⟨Z2470,(R (R Z7192 u34 34) u98 98),Z2470,Z2470⟩,Z3390⟩,⟨⟨Z901,Z4520,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7400,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4568,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),Z5473,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2830 u56 56),(R (R Z7490 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4024 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1184,Z1184⟩,⟨(R u108 Z2147 108),Z6804,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3132 121),(R (R Z7695 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z593,(R Z4184 u78 78),Z593,Z593⟩,⟨(R u27 Z1404 27),(R (R Z4854 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u78 78),(R (R Z6996 u34 34) u98 98),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3277⟩,⟨⟨Z761,Z4388,Z761,Z761⟩,⟨(R u27 Z1565 27),(R Z5151 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2554 52),(R (R Z7238 u34 34) u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨(R u101 Z1935 101),Z5602,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 Z2901 120),(R (R Z7528 u34 34) u98 98),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,⟨Z1228,(R (R Z4774 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u108 Z2255 108),Z6877,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3175,Z7810,Z3175,Z3175⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨Z1483,(R (R Z4876 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2431,Z7047,Z2431,Z2431⟩,(R u120 Z3304 120)⟩,⟨⟨Z783,Z4438,Z783,Z783⟩,⟨Z1616,Z5214,Z1616,Z1616⟩,⟨(R (R (R Z2645 u99 99) u116 116) u123 123),Z7304,(R (R (R Z2645 u99 99) u116 116) u123 123),(R (R (R Z2645 u99 99) u116 116) u123 123)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z4662,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1988 101),Z5774,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2942 121),(R (R Z7580 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z495,Z4112,Z495,Z495⟩,⟨Z1344,(R (R Z4796 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2271 108),Z6926,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3200⟩,⟨⟨Z679,Z4280,Z679,Z679⟩,⟨Z1510,(R (R Z4897 u8 8) u72 72),Z1510,Z1510⟩,⟨(R Z2457 u44 44),Z7166,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3359⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4480,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1647,Z5371,Z1647,Z1647⟩,⟨(R u37 Z2703 37),Z7348,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3651⟩⟩,⟨⟨⟨Z182,(R (R Z3992 u8 8) u72 72),Z182,Z182⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨(R u57 Z2067 57),(R (R Z6738 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2978 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4146 u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R (R Z6960 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨Z726,Z4328,Z726,Z726⟩,⟨Z1535,(R Z5090 u78 78),Z1535,Z1535⟩,⟨(R u108 Z2474 108),Z7201,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3433⟩,⟨⟨Z911,Z4530,Z911,Z911⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5410,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u120 Z2780 120),(R (R Z7417 u21 21) u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4580,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1894 101),Z5487,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2839 120),(R (R Z7498 u21 21) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4032 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1196 u85 85),(R (R (R Z4759 u8 8) u72 72) u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2159 108),(R (R Z6819 u34 34) u98 98),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3142 121),(R (R Z7746 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4194,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1424 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z7022,Z2388,Z2388⟩,(R Z3288 u56 56)⟩,⟨⟨Z768,Z4398,Z768,Z768⟩,⟨(R u27 Z1572 27),(R Z5165 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7252 u34 34) u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1010,Z4624,Z1010,Z1010⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5675,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u120 Z2909 120),Z7554,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1236 120),(R (R Z4782 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2259 108),Z6902,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3182,Z7842,Z3182,Z3182⟩⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4882 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2435,Z7062,Z2435,Z2435⟩,(R u120 Z3308 120)⟩,⟨⟨Z790,Z4448,Z790,Z790⟩,⟨Z1623,Z5282,Z1623,Z1623⟩,⟨(R u52 Z2651 52),(R (R Z7321 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3595⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3885,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1107,Z4670,Z1107,Z1107⟩,⟨(R Z2009 u99 99),Z5787,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u57 Z2948 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z507 u78 78),Z4120,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1351,(R (R Z4802 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2275 108),(R (R Z6933 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3204⟩,⟨⟨Z683,Z4290,Z683,Z683⟩,⟨Z1514,(R Z5058 u78 78),Z1514,Z1514⟩,⟨(R u108 Z2462 108),Z7177,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3376⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4502,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1651,Z5377,Z1651,Z1651⟩,⟨(R u101 Z2732 101),(R (R Z7359 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3666⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4000 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1139,Z4728,Z1139,Z1139⟩,⟨(R u121 Z2102 121),(R (R Z6751 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4154 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R (R Z6966 u21 21) u85 85),Z2329,Z2329⟩,(R Z3259 u123 123)⟩,⟨⟨Z733,Z4348,Z733,Z733⟩,⟨Z1544,(R Z5095 u78 78),Z1544,Z1544⟩,⟨(R u108 Z2478 108),(R (R Z7205 u34 34) u98 98),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3443⟩,⟨⟨Z923,Z4542,Z923,Z923⟩,⟨(R u52 (R u35 Z1824 35) 52),Z5417,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R u120 Z2790 120),(R (R Z7424 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,Z4552,Z931,Z931⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),Z5462,(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨Z2797,(R (R Z7447 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4010 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1144 u85 85),(R (R Z4736 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2124,Z6773,Z2124,Z2124⟩,⟨(R u108 Z3094 108),(R (R Z7644 u34 34) u98 98),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z577,(R Z4164 u78 78),Z577,Z577⟩,⟨(R u27 Z1397 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),Z6976,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3265⟩,⟨⟨Z753,Z4362,Z753,Z753⟩,⟨(R Z1552 u78 78),(R Z5109 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7217 u21 21) u34 34) u85 85) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4590,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z5497,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2888 120),(R (R Z7512 u34 34) u98 98),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4046 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1201,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1201,Z1201⟩,⟨(R u108 Z2197 108),(R (R Z6842 u34 34) u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3155,(R (R Z7758 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z606 108),Z4214,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z7030,Z2406,Z2406⟩,(R u120 Z3295 120)⟩,⟨⟨Z774,Z4422,Z774,Z774⟩,⟨(R u91 Z1590 91),(R Z5180 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z7281,Z2594,Z2594⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z4640,Z1027,Z1027⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5736,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2924 57),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,⟨(R Z1248 u72 72),(R (R Z4788 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2264 108),Z6916,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3192⟩,⟨⟨Z672,Z4264,Z672,Z672⟩,⟨Z1503,(R (R Z4888 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2444,Z7113,Z2444,Z2444⟩,Z3333⟩,⟨⟨(R Z802 u8 8),Z4464,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1635,Z5325,Z1635,Z1635⟩,⟨(R u52 Z2662 52),(R (R Z7330 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z3978 u8 8) u72 72) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1112,Z4686,Z1112,Z1112⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5855,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z512,(R Z4130 u78 78),Z512,Z512⟩,⟨(R Z1357 u89 89),(R (R Z4807 u8 8) u72 72),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u37 Z2291 37),Z6945,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3210⟩,⟨⟨Z688,Z4306,Z688,Z688⟩,⟨Z1519,(R Z5076 u78 78),Z1519,Z1519⟩,⟨(R u108 Z2467 108),(R (R Z7189 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3385⟩,⟨⟨Z894,Z4514,Z894,Z894⟩,⟨Z1656,Z5400,Z1656,Z1656⟩,⟨Z2753,Z7383,Z2753,Z2753⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z4562,Z935,Z935⟩,⟨(R u37 Z1885 37),Z5470,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,(R (R Z7452 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4018 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1170 u21 21),(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2141 u34 34) u44 44),Z6795,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u57 Z3112 57),(R (R Z7650 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4178 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1401 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u78 78),Z6989,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3271⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u27 Z1559 27),(R Z5145 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,(R (R Z7225 u21 21) u85 85),Z2537,Z2537⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u52 Z999 52),Z4602,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1904 101),Z5535,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2895 120),(R (R Z7523 u34 34) u98 98),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4058,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4769 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),(R (R Z6847 u34 34) u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3172,(R (R Z7766 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u108 Z610 108),Z4226,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1470 u25 25),(R (R Z4873 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2427,Z7038,Z2427,Z2427⟩,Z3300⟩,⟨⟨Z778,Z4430,Z778,Z778⟩,⟨(R u91 Z1597 91),(R Z5191 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u123 123),Z7296,(R (R (R Z2641 u99 99) u116 116) u123 123),(R (R (R Z2641 u99 99) u116 116) u123 123)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1037 u116 116),Z4652,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1974 37),Z5759,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,⟨(R Z1329 u25 25),(R (R Z4792 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2268 108),Z6920,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3197⟩,⟨⟨Z676,Z4274,Z676,Z676⟩,⟨Z1507,(R (R Z4893 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2451,(R (R Z7132 u34 34) u98 98),Z2451,Z2451⟩,Z3351⟩,⟨⟨Z813,Z4472,Z813,Z813⟩,⟨Z1642,Z5353,Z1642,Z1642⟩,⟨(R (R u52 Z2672 52) u56 56),Z7338,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨Z175,(R (R Z3986 u8 8) u72 72),Z175,Z175⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨(R u120 Z2051 120),(R (R Z6721 u34 34) u98 98),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u121 Z2975 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4138 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1372 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2311 101),Z6953,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3233 u59 59)⟩,⟨⟨Z694,Z4318,Z694,Z694⟩,⟨Z1528,(R Z5085 u78 78),Z1528,Z1528⟩,⟨Z2471,Z7196,Z2471,Z2471⟩,Z3413⟩,⟨⟨Z905,Z4522,Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7401 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4570,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),Z5478,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4026 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1193,Z1193⟩,⟨Z2150,(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),Z2150,Z2150⟩,⟨(R u121 Z3136 121),(R (R Z7696 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4186 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u78 78),(R (R Z6998 u34 34) u98 98),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3280⟩,⟨⟨Z764,Z4390,Z764,Z764⟩,⟨(R u27 Z1566 27),(R Z5152 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2566 u34 34),Z7242,(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z1004 52),Z4618,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1939 101),Z5641,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2905 120),(R (R Z7529 u34 34) u98 98),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4070,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1231 120),(R (R Z4776 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u108 Z2256 108),(R (R Z6891 u34 34) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3178,Z7811,Z3178,Z3178⟩⟩,⟨⟨Z621,Z4244,Z621,Z621⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4877 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2432,(R (R Z7055 u21 21) u85 85),Z2432,Z2432⟩,(R u120 Z3305 120)⟩,⟨⟨Z784,Z4440,Z784,Z784⟩,⟨Z1620,Z5215,Z1620,Z1620⟩,⟨(R (R Z2646 u99 99) u123 123),Z7309,(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z4664,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1998 101),Z5776,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7582 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,⟨Z1345,(R (R Z4797 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2272 108),Z6927,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3201⟩,⟨⟨Z680,Z4282,Z680,Z680⟩,⟨Z1511,(R (R Z4901 u8 8) u72 72),Z1511,Z1511⟩,⟨(R Z2458 u44 44),Z7173,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3372⟩,⟨⟨(R Z826 u78 78),Z4482,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1648,Z5373,Z1648,Z1648⟩,⟨(R u37 Z2706 37),Z7350,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3661⟩⟩,⟨⟨⟨Z187,(R (R Z3994 u8 8) u72 72),Z187,Z187⟩,⟨Z1136,Z4708,Z1136,Z1136⟩,⟨(R u121 Z2093 121),Z6748,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4148 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩,⟨⟨Z728,Z4334,Z728,Z728⟩,⟨Z1537,(R Z5091 u78 78),Z1537,Z1537⟩,⟨Z2475,(R (R Z7202 u21 21) u85 85),Z2475,Z2475⟩,Z3434⟩,⟨⟨Z914,Z4532,Z914,Z914⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5411,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u120 Z2781 120),(R (R Z7418 u21 21) u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4582,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z5492,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2840 120),(R (R Z7500 u21 21) u85 85),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4038 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1197 u85 85),(R (R (R Z4760 u8 8) u72 72) u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2162,Z6823,Z2162,Z2162⟩,⟨(R u121 Z3143 121),(R (R Z7747 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z602,Z4202,Z602,Z602⟩,⟨(R u91 Z1425 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z7024,Z2389,Z2389⟩,Z3291⟩,⟨⟨Z770,Z4402,Z770,Z770⟩,⟨(R u91 Z1580 91),(R Z5171 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2589 u116 116),(R (R Z7254 u34 34) u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z4626,Z1016,Z1016⟩,⟨(R u37 Z1960 37),Z5677,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7555,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,(R (R Z4783 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u108 Z2260 108),Z6903,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3183⟩,⟨⟨(R Z666 u78 78),Z4254,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4883 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2437,(R (R Z7072 u34 34) u98 98),Z2437,Z2437⟩,(R u120 Z3310 120)⟩,⟨⟨Z796,Z4450,Z796,Z796⟩,⟨Z1626,Z5317,Z1626,Z1626⟩,⟨(R u52 Z2655 52),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3890,Z141,Z141⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨Z2011,Z5796,Z2011,Z2011⟩,⟨(R u57 Z2949 57),(R (R Z7587 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4122 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1352,(R (R Z4803 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2276,Z6935,Z2276,Z2276⟩,Z3205⟩,⟨⟨Z684,Z4292,Z684,Z684⟩,⟨Z1515,(R Z5065 u78 78),Z1515,Z1515⟩,⟨Z2463,(R (R Z7178 u34 34) u98 98),Z2463,Z2463⟩,Z3378⟩,⟨⟨(R u65 Z859 65),Z4504,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,Z5379,Z1652,Z1652⟩,⟨(R u101 Z2734 101),(R (R Z7360 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩⟩,⟨⟨⟨Z191,(R (R Z4002 u8 8) u72 72),Z191,Z191⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R Z6754 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,(R (R Z7626 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z558 91),(R Z4156 u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4838 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2341,(R (R Z6968 u21 21) u85 85),Z2341,Z2341⟩,(R Z3260 u123 123)⟩,⟨⟨Z739,Z4350,Z739,Z739⟩,⟨Z1548,(R Z5096 u78 78),Z1548,Z1548⟩,⟨(R u108 Z2479 108),Z7207,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3445⟩,⟨⟨Z924,Z4544,Z924,Z924⟩,⟨(R u35 Z1825 35),Z5445,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u120 Z2791 120),(R (R Z7434 u34 34) u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z4554,Z932,Z932⟩,⟨(R u37 Z1879 37),Z5463,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,(R (R Z7448 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4012 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1145 u85 85),(R (R Z4737 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2138 u34 34) u44 44),Z6774,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7646 u34 34) u98 98),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4166 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1398 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),Z6979,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3267⟩,⟨⟨Z754,Z4366,Z754,Z754⟩,⟨Z1553,(R Z5132 u78 78),Z1553,Z1553⟩,⟨(R u121 Z2519 121),(R (R Z7221 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4594,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z5506,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2889 120),Z7514,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4048 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1202,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1202,Z1202⟩,⟨(R u108 Z2203 108),(R (R Z6843 u34 34) u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3158,(R (R Z7760 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z607 108),Z4218,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z7035,Z2414,Z2414⟩,Z3297⟩,⟨⟨Z775,Z4424,Z775,Z775⟩,⟨(R u91 Z1591 91),(R Z5181 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 (R u35 Z2597 35) 52),Z7282,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1029,Z4642,Z1029,Z1029⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5737,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7572 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,⟨Z1307,(R (R Z4789 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2265 108),Z6917,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3193⟩,⟨⟨Z673,Z4266,Z673,Z673⟩,⟨Z1504,(R (R Z4889 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2445,(R (R Z7118 u34 34) u98 98),Z2445,Z2445⟩,Z3337⟩,⟨⟨(R Z803 u8 8),Z4466,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1636,Z5330,Z1636,Z1636⟩,⟨(R u52 Z2663 52),Z7332,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3616⟩⟩,⟨⟨⟨Z165,(R (R (R Z3980 u8 8) u72 72) u78 78),Z165,Z165⟩,⟨Z1113,Z4688,Z1113,Z1113⟩,⟨(R u120 Z2043 120),Z5856,(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨(R u57 Z2956 57),(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4132 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1358 u89 89),(R (R Z4808 u8 8) u72 72),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2304 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3211⟩,⟨⟨Z689,Z4308,Z689,Z689⟩,⟨Z1520,(R Z5078 u78 78),Z1520,Z1520⟩,⟨(R u108 Z2468 108),Z7190,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3386⟩,⟨⟨Z896,Z4516,Z896,Z896⟩,⟨Z1657,Z5401,Z1657,Z1657⟩,⟨Z2771,Z7387,Z2771,Z2771⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4564,Z936,Z936⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5471,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R Z2827 u56 56),Z7474,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4020 u8 8) u72 72),Z247,Z247⟩,⟨Z1180,(R (R (R Z4752 u8 8) u72 72) u78 78),Z1180,Z1180⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z6796 u34 34) u98 98),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨(R u57 Z3118 57),Z7675,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4180 u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1402 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2378 u78 78),(R (R Z6993 u34 34) u98 98),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3274⟩,⟨⟨Z759,Z4382,Z759,Z759⟩,⟨(R u27 Z1560 27),(R Z5146 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z7227,Z2541,Z2541⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4612,Z1001,Z1001⟩,⟨(R u101 Z1933 101),Z5548,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2899 120),(R (R Z7525 u34 34) u98 98),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z350 u72 72),Z4060,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4770 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),Z6872,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3173,(R (R Z7767 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u108 Z611 108),Z4228,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z4874 u8 8) u72 72),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2429,(R (R Z7040 u21 21) u85 85),Z2429,Z2429⟩,(R u120 Z3301 120)⟩,⟨⟨Z780,Z4432,Z780,Z780⟩,⟨(R u91 Z1598 91),Z5199,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7297 u34 34) u98 98),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3578⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3876,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z1038 u116 116),Z4654,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1986 101),Z5768,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2939 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z4102,Z485,Z485⟩,⟨(R Z1330 u25 25),(R (R Z4793 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2269 108),Z6921,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3198⟩,⟨⟨Z677,Z4276,Z677,Z677⟩,⟨Z1508,(R (R Z4895 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2455,(R (R Z7134 u34 34) u98 98),Z2455,Z2455⟩,Z3352⟩,⟨⟨Z822,Z4474,Z822,Z822⟩,⟨Z1644,Z5354,Z1644,Z1644⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7343 u34 34) u98 98),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3645⟩⟩,⟨⟨⟨Z176,(R (R Z3988 u8 8) u72 72),Z176,Z176⟩,⟨Z1133,Z4702,Z1133,Z1133⟩,⟨(R u120 Z2054 120),Z6731,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2976 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4140 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4815 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2313 101),Z6956,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3234 u59 59)⟩,⟨⟨Z695,Z4322,Z695,Z695⟩,⟨Z1530,(R Z5086 u78 78),Z1530,Z1530⟩,⟨(R u108 Z2472 108),Z7197,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3417⟩,⟨⟨Z907,Z4526,Z907,Z907⟩,⟨(R u35 Z1773 35),Z5406,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2778 u38 38),Z7405,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4572,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),Z5480,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2834 120),(R (R Z7495 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4028 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1194,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1194,Z1194⟩,⟨(R u108 Z2155 108),(R (R Z6812 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3137 121),Z7721,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z596,(R Z4188 u78 78),Z596,Z596⟩,⟨(R u91 Z1422 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R (R Z6999 u34 34) u98 98),Z2382,Z2382⟩,Z3283⟩,⟨⟨Z765,Z4394,Z765,Z765⟩,⟨(R u27 Z1570 27),(R Z5154 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,(R (R Z7249 u34 34) u98 98),Z2574,Z2574⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1005 52),Z4620,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1940 101),Z5667,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7530 u34 34) u98 98),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,(R (R Z4777 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2257 108),Z6895,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3180,Z7835,Z3180,Z3180⟩⟩,⟨⟨Z640,Z4246,Z640,Z640⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4880 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2433,Z7056,Z2433,Z2433⟩,Z3306⟩,⟨⟨Z787,Z4442,Z787,Z787⟩,⟨Z1621,Z5221,Z1621,Z1621⟩,⟨(R u52 Z2649 52),(R (R Z7310 u34 34) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z5780,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,(R (R Z7583 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1347,(R (R Z4798 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2273 108),Z6930,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3202⟩,⟨⟨Z681,Z4286,Z681,Z681⟩,⟨Z1512,(R (R Z4902 u8 8) u72 72),Z1512,Z1512⟩,⟨(R Z2460 u44 44),Z7174,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3373⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4486,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1649,Z5375,Z1649,Z1649⟩,⟨(R Z2722 u21 21),(R (R Z7356 u34 34) u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3663⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3996 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1137,Z4724,Z1137,Z1137⟩,⟨(R u121 Z2096 121),Z6749,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4150 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R (R Z6963 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨Z729,Z4342,Z729,Z729⟩,⟨Z1539,(R Z5092 u78 78),Z1539,Z1539⟩,⟨Z2476,Z7203,Z2476,Z2476⟩,Z3437⟩,⟨⟨Z918,Z4534,Z918,Z918⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5415,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2784,(R (R Z7420 u21 21) u85 85),Z2784,Z2784⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4584,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z5493,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2841 120),(R (R Z7502 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4040 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1198 u85 85),(R (R (R Z4761 u8 8) u72 72) u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2168 u98 98),(R (R Z6829 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3144 121),(R (R Z7754 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z603,Z4204,Z603,Z603⟩,⟨(R u91 Z1426 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z7025,Z2392,Z2392⟩,(R u120 Z3292 120)⟩,⟨⟨Z771,Z4412,Z771,Z771⟩,⟨(R u91 Z1584 91),(R Z5172 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7255 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4628,Z1018,Z1018⟩,⟨(R u37 Z1961 37),Z5693,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R Z2911 u116 116) 120),Z7556,(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 Z1240 120),(R (R Z4784 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2261 108),Z6906,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3184⟩,⟨⟨(R Z668 u78 78),Z4256,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1500,(R (R Z4884 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2438,(R (R Z7085 u34 34) u98 98),Z2438,Z2438⟩,Z3313⟩,⟨⟨(R Z798 u8 8),Z4458,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1627,Z5318,Z1627,Z1627⟩,⟨(R u52 Z2656 52),(R (R Z7324 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3604⟩⟩,⟨⟨⟨Z161,Z3891,Z161,Z161⟩,⟨Z1109,Z4674,Z1109,Z1109⟩,⟨(R (R Z2032 u38 38) u56 56),Z5805,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z509,(R Z4124 u78 78),Z509,Z509⟩,⟨(R Z1354 u89 89),(R (R Z4804 u8 8) u72 72),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z6936 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3206⟩,⟨⟨Z685,Z4294,Z685,Z685⟩,⟨Z1516,(R Z5066 u78 78),Z1516,Z1516⟩,⟨Z2464,Z7182,Z2464,Z2464⟩,Z3380⟩,⟨⟨(R u65 Z866 65),Z4506,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1653,Z5380,Z1653,Z1653⟩,⟨(R u101 Z2738 101),(R (R Z7361 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3689⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4004 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R u121 Z2109 121),Z6758,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z3070 52),(R (R Z7632 u21 21) u85 85),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z560,(R Z4158 u78 78),Z560,Z560⟩,⟨Z1394,(R (R Z4839 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2342,(R (R Z6969 u21 21) u85 85),Z2342,Z2342⟩,(R Z3262 u123 123)⟩,⟨⟨Z747,Z4352,Z747,Z747⟩,⟨(R Z1549 u78 78),(R Z5097 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u108 Z2480 108),Z7209,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3446⟩,⟨⟨Z926,Z4546,Z926,Z926⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5451,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u120 Z2792 120),Z7438,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28750 ok28750)
